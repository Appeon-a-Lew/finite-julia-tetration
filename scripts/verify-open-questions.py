#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.10"
# dependencies = ["python-flint==0.9.0", "numpy"]
# ///
"""Reproducible numerical verification for the 12 Lean 4 OpenQuestions modules.

Usage:
    uv run scripts/verify-open-questions.py          # Full reproducible run
    uv run scripts/verify-open-questions.py --quick  # Faster smoke run

Produces high-precision numerical evidence accompanying the theorems proved in
`lean/FiniteJulia/OpenQuestions/`:
  1. Exact fixed-point constants, Lean exponents, and Kneser reference values.
  2. Kneser-Koenigs expansion P(z)/P_Koenigs(z) = 1 + sum rho_k w(z)^k,
     empirical certification of m_0 = 1 (rho_1 != 0), and p_n'(L) -> A'(1) L.
  3. Exact shifted (k+1) harmonic oscillation law for `harmonicError k n`,
     empirical certification of k_0 = 1 (C_1 != 0), multiplicative ratios,
     tip evaluation p_n(L), and consecutive-degree sign changes on n = 10..160.
  4. Canonical welding charts (X, Y), exact `exteriorRadius s r` (including
     `exteriorRadius s R ~ 1.000000016722`), and comparison with M_n(r)^(1/n)
     and |a_n|^(1/n).
  5. Direct verification of `scalar_rh_formula` at interior/exterior points
     and Miracle 2 (G_L-cancellation) n^{-(3/2 + beta - 1)} scaling.
  6. Direct verification of the `AngularRate` endpoint dichotomy:
     positive measure of {|P(r e^{i theta})| > 1} for r in {0.25, 0.5, 0.8, 1.0}
     and decay of M_n(r) / exteriorRadius(s, r)^n for r in {1.5, 2.0, 3.0}.
"""

import argparse
import cmath
import math
import time

import numpy as np
from flint import (
    acb,
    acb_poly,
    acb_series,
    arb,
    arb_mat,
    arb_poly,
    arb_series,
    ctx,
)


def fmt_arb(x, digits=28):
    return x.str(digits, radius=False)


# =============================================================================
# Core high-precision solvers (python-flint)
# =============================================================================


def linearizer():
    """Return L, G, and phi = G^{-1} where exp(L + G(t)) = L + G(L*t)."""
    L = -acb(-1).lambertw(-1)
    order = ctx.prec // 8 + 5
    powers = [L**i for i in range(order)]
    c = [acb(0), acb(1)]
    for j in range(2, order):
        s = sum(k * c[k] * powers[j - k - 1] * c[j - k] for k in range(1, j))
        c.append((s / (j * (powers[j - 1] - 1))).mid())
    old_cap = ctx.cap
    try:
        ctx.cap = order
        phi = acb_poly([x.mid() for x in acb_series(c).reversion().coeffs()])
    finally:
        ctx.cap = old_cap
    return L, acb_poly(c), phi


def kneser_primitive(m, sides, segments, height, bits):
    """Build Kneser Abel polynomial B(z) = B_poly(2z-1) = A(z) + 1 and nome tail."""
    with ctx.workprec(bits):
        L, _, phi = linearizer()
        turn = acb(0, 2 * arb.pi())
        end = acb(1, arb(height))
        start = end.log()
        top = []
        for i in range(segments + 1):
            z = start + (end - start) * i / segments
            w, steps = z, 0
            while abs(w - L) > arb("0.001"):
                w = w.log().mid()
                steps += 1
            u = (phi(w - L).log() / L + steps).mid()
            if top:
                shift = round(float(((top[-1][1] - u) * L / turn).real))
                u += shift * turn / L
            top.append((z, u))

        degree = 3 + 2 * (sides + segments - m)
        rows, rhs = [], []

        def powers(z, length):
            terms = [acb(1)]
            for _ in range(length - 1):
                terms.append((terms[-1] * z).mid())
            return terms

        def poly(z):
            return powers(2 * z - 1, degree + 1)

        def add(row, target):
            rows.extend(([x.real for x in row], [x.imag for x in row]))
            rhs.extend((target.real, target.imag))

        for j in (0, 1):
            rows.append([x.real for x in poly(j)] + [arb(0)] * (2 * m))
            rhs.append(arb(j))
        for i in range(1, sides + 1):
            z = acb(1, end.imag * arb.sin(arb.pi() * i / (2 * sides + 2)))
            side = [x - y for x, y in zip(poly(z), poly(z.log()))]
            add(side + [acb(0)] * (2 * m), acb(1))
        anchor = top[0][1]
        for z, u in top:
            v = powers(((u - anchor) * turn).exp(), m)
            add(poly(z) + v + [acb(0, 1) * x for x in v], u - anchor)
        a = arb_mat(rows).solve(arb_mat(len(rows), 1, rhs), algorithm="approx")
        entries = a.entries()
        return arb_poly(entries[: degree + 1]), anchor, entries[degree + 1 :]


def solve_julia(n, bits=None):
    """Exact midpoint coefficients of finite Julia polynomial p_n (base e)."""
    if bits is None:
        bits = max(320, 6 * n + 128)
    with ctx.workprec(bits):
        old_cap = ctx.cap
        try:
            ctx.cap = n
            cols = [[arb(1)] + [arb(0)] * (n - 1)]
            for j in range(1, n):
                cols.append([x.mid() for x in arb_series([0, j]).exp().coeffs()])
            for i in range(1, n):
                cols[i - 1][i] = (cols[i - 1][i] - 1).mid()
            A = arb_mat(list(map(list, zip(*cols))))
            rhs = [arb(0)] + [
                (-x).mid() for x in arb_series([0, -1]).exp().coeffs()[1:]
            ]
            return [arb(1)] + A.solve(
                arb_mat(n, 1, rhs), algorithm="approx"
            ).entries()
        finally:
            ctx.cap = old_cap


def max_on_circle_exact(coeffs, r_str, R_arb, n, bits=None):
    """High-precision M_n(r) = max_{|z|=r} |p_n(z)| and maximizing angle in [0, pi]."""
    if bits is None:
        bits = max(320, 4 * n + 128)
    with ctx.workprec(bits):
        r_arb = R_arb if r_str == "R" else arb(r_str)
        pn = acb_poly(coeffs)
        M = max(256, 4 * n)
        pi = arb.pi()
        thetas = [pi * j / M for j in range(M + 1)]
        vals = [float(abs(pn(r_arb * acb(0, th).exp()))) for th in thetas]
        cand_idxs = [0, M]
        for j in range(1, M):
            if vals[j] >= vals[j - 1] and vals[j] >= vals[j + 1]:
                cand_idxs.append(j)
        cand_idxs = sorted(set(cand_idxs), key=lambda j: vals[j], reverse=True)[:4]
        best_val = arb(-1)
        best_th = arb(0)
        invphi = (arb(5).sqrt() - 1) / 2
        for j in cand_idxs:
            if j == 0 or j == M:
                th = thetas[j]
                v = abs(pn(r_arb * acb(0, th).exp()))
            else:
                a_b, b_b = thetas[j - 1], thetas[j + 1]
                c_b = b_b - (b_b - a_b) * invphi
                d_b = a_b + (b_b - a_b) * invphi
                fc = abs(pn(r_arb * acb(0, c_b).exp()))
                fd = abs(pn(r_arb * acb(0, d_b).exp()))
                for _ in range(32):
                    if fc < fd:
                        a_b, c_b, fc = c_b, d_b, fd
                        d_b = a_b + (b_b - a_b) * invphi
                        fd = abs(pn(r_arb * acb(0, d_b).exp()))
                    else:
                        b_b, d_b, fd = d_b, c_b, fc
                        c_b = b_b - (b_b - a_b) * invphi
                        fc = abs(pn(r_arb * acb(0, c_b).exp()))
                th = (a_b + b_b) / 2
                v = abs(pn(r_arb * acb(0, th).exp()))
            if v > best_val:
                best_val = v
                best_th = th
        return (
            best_val,
            float(best_val.log()),
            float(best_val ** (arb(1) / n)),
            math.degrees(float(best_th)),
        )


# =============================================================================
# Canonical strip map F(z) and welding charts (X, Y)
# =============================================================================


class WeldingCharts:
    """High-accuracy numerical construction of F(z), Z(q), X(w), Y(w)."""

    def __init__(self, L_c):
        self.L = L_c
        self.a = L_c.real
        self.b = L_c.imag
        self.R = abs(L_c)
        self.h = 2.0 * math.pi - self.b
        self.p = math.pi - self.b
        self.J0 = 2j * math.pi
        self.gamma = self.J0 / (self.J0 - self.L)
        self.lam = 1.0 - self.L / self.J0
        self._solve_F()
        self._compute_derived_constants()

    def T_seam(self, x):
        if x < -30.0:
            return x + self.a
        ex = math.exp(x)
        p1 = self.b * ex / (1.0 + ex)
        p2 = self.b / (1.0 + ex)
        return math.log(math.sin(p1) / math.sin(p2))

    def M_map(self, z):
        s = cmath.exp(z - 1j * self.p)
        return (self.L - self.L.conjugate() * s) / (1.0 - s)

    def M_deriv(self, z):
        s = cmath.exp(z - 1j * self.p)
        return (self.L - self.L.conjugate()) * s / ((1.0 - s) ** 2)

    def _basis_setup(self):
        self.sigma = 0.45
        self.K_gam = 10
        self.K_exp = 10
        poles = []
        for y in np.linspace(-1.5, self.h + 1.5, 22):
            poles.append(complex(1.35, y))
        xs_bot = -np.expm1(np.linspace(0.0, math.log(18.0), 34)) + 0.5
        for x in xs_bot:
            poles.append(complex(x, -1.45))
            poles.append(complex(x, self.h + 1.45))
        for y in np.linspace(-0.5, self.h + 0.5, 10):
            poles.append(complex(2.8, y))
        self.poles = np.array(poles, dtype=np.complex128)

    def _eval_basis(self, z_flat):
        z = np.asarray(z_flat, dtype=np.complex128)
        cols = [np.ones_like(z)]
        for k in range(1, self.K_gam + 1):
            cols.append(np.exp(k * self.gamma * z))
        for k in range(1, self.K_exp + 1):
            cols.append(np.exp(k * z))
        E = np.exp(self.sigma * (z[:, None] - self.poles[None, :]))
        cols.append(E / (1.0 - E))
        return np.column_stack(cols)

    def _eval_basis_deriv(self, z_flat):
        z = np.asarray(z_flat, dtype=np.complex128)
        cols = [np.zeros_like(z)]
        for k in range(1, self.K_gam + 1):
            cols.append((k * self.gamma) * np.exp(k * self.gamma * z))
        for k in range(1, self.K_exp + 1):
            cols.append(k * np.exp(k * z))
        E = np.exp(self.sigma * (z[:, None] - self.poles[None, :]))
        cols.append(self.sigma * E / ((1.0 - E) ** 2))
        return np.column_stack(cols)

    def _solve_F(self):
        self._basis_setup()
        N_y = 140
        t_y = 0.5 * (1.0 - np.cos(np.pi * np.arange(N_y) / (N_y - 1)))
        ys = t_y * self.h
        z_right = 1j * ys

        N_x = 240
        s_x = np.linspace(0.0, 1.0, N_x)
        xs = -24.0 * (s_x**2.2)
        z_top = xs + 1j * self.h
        z_bot = np.array([self.T_seam(float(x)) for x in xs], dtype=np.complex128)
        rhs_seam = np.array(
            [self.gamma * (self.T_seam(float(x)) - x - self.a) for x in xs],
            dtype=np.complex128,
        )

        B_right = self._eval_basis(z_right)
        B_seam = self._eval_basis(z_top) - self._eval_basis(z_bot)
        B_zero = self._eval_basis(np.array([0.0 + 0.0j]))

        w_zero = 100.0
        A_mat = np.vstack(
            [
                np.hstack([B_right.real, -B_right.imag]),
                np.hstack([B_seam.real, -B_seam.imag]),
                np.hstack([B_seam.imag, B_seam.real]),
                w_zero * np.hstack([B_zero.imag, B_zero.real]),
            ]
        )
        b_vec = np.concatenate(
            [ys * self.gamma.imag, rhs_seam.real, rhs_seam.imag, np.array([0.0])]
        )
        col_norms = np.linalg.norm(A_mat, axis=0)
        col_norms[col_norms == 0] = 1.0
        sol_scaled, _, _, _ = np.linalg.lstsq(
            A_mat / col_norms[None, :], b_vec, rcond=1e-14
        )
        sol = sol_scaled / col_norms
        nb = B_right.shape[1]
        self.coeffs = sol[:nb] + 1j * sol[nb:]
        self.C_F = complex(self.coeffs[0])

        ys_chk = np.linspace(0.0, self.h, 500)
        self.res_right = float(np.max(np.abs(self.F(1j * ys_chk).real)))
        xs_chk = -np.linspace(0.0, 26.0, 500)
        z_bot_chk = np.array(
            [self.T_seam(float(x)) for x in xs_chk], dtype=np.complex128
        )
        self.res_seam = float(
            np.max(np.abs(self.F(xs_chk + 1j * self.h) - self.F(z_bot_chk) - self.J0))
        )
        self.res_zero = float(abs(self.F(0.0 + 0.0j)))

    def F(self, z):
        if np.isscalar(z):
            z_arr = np.array([z], dtype=np.complex128)
            return complex((self.gamma * z_arr + self._eval_basis(z_arr) @ self.coeffs)[0])
        z_arr = np.asarray(z, dtype=np.complex128)
        z_flat = z_arr.ravel()
        val = self.gamma * z_flat + self._eval_basis(z_flat) @ self.coeffs
        return val.reshape(z_arr.shape)

    def F_prime(self, z):
        if np.isscalar(z):
            z_arr = np.array([z], dtype=np.complex128)
            return complex((self.gamma + self._eval_basis_deriv(z_arr) @ self.coeffs)[0])
        z_arr = np.asarray(z, dtype=np.complex128)
        z_flat = z_arr.ravel()
        val = self.gamma + self._eval_basis_deriv(z_flat) @ self.coeffs
        return val.reshape(z_arr.shape)

    def _compute_derived_constants(self):
        self.g0_p = self.F(1j * self.p).imag
        self.g0_pi_b = self.F(1j * (math.pi + self.b)).imag
        self.m = 0.5 * (self.g0_p + self.g0_pi_b)
        self.delta = 0.5 * (self.g0_pi_b - self.g0_p)
        self.u = cmath.exp(1j * self.delta)
        self.g0_prime_p = self.F_prime(1j * self.p).real
        self.c_inf = self.b * self.g0_prime_p / math.sin(self.delta)

    def W_mob(self, w):
        ub = self.u.conjugate()
        return (ub * w - 1.0) / (w - ub)

    def W_mob_deriv(self, w):
        ub = self.u.conjugate()
        return (1.0 - ub * ub) / ((w - ub) ** 2)

    def invert_F(self, target):
        z_est = (target - self.C_F) / self.gamma
        k0 = int(math.floor(-z_est.imag / self.h))
        for dk in [0, 1, -1, 2, -2, 3, -3]:
            k = k0 + dk
            if k < -1:
                continue
            tgt = target + 2j * math.pi * k
            z = (tgt - self.C_F) / self.gamma
            if z.real > 0:
                z = complex(-0.05, min(max(z.imag, 0.05), self.h - 0.05))
            for _ in range(30):
                err = self.F(z) - tgt
                if abs(err) < 1e-13:
                    break
                step = err / self.F_prime(z)
                if abs(step) > 1.5:
                    step *= 1.5 / abs(step)
                z -= step
            if (
                abs(self.F(z) - tgt) < 1e-11
                and z.real <= 1e-9
                and -1e-9 <= z.imag < self.h + 1e-9
            ):
                if z.imag >= self.h - 1e-10 and abs(z.imag - self.h) < 1e-9:
                    continue
                return z, k
        for k in range(-1, 25):
            tgt = target + 2j * math.pi * k
            z = complex(min(-0.1, ((tgt - self.C_F) / self.gamma).real), 0.5 * self.h)
            for _ in range(40):
                err = self.F(z) - tgt
                if abs(err) < 1e-13:
                    break
                step = err / self.F_prime(z)
                if abs(step) > 1.0:
                    step *= 1.0 / abs(step)
                z -= step
            if (
                abs(self.F(z) - tgt) < 1e-11
                and z.real <= 1e-9
                and -1e-9 <= z.imag < self.h - 1e-9
            ):
                return z, k
        raise RuntimeError(f"Failed to invert F for target={target}")

    def Z_and_deriv(self, q):
        z, k = self.invert_F(q + 1j * self.m)
        mz = self.M_map(z)
        dmz = self.M_deriv(z)
        dzdq = 1.0 / self.F_prime(z)
        if k == -1:
            return cmath.log(mz), (dmz / mz) * dzdq
        val, dval = mz, dmz * dzdq
        for _ in range(k):
            ev = cmath.exp(val)
            dval = ev * dval
            val = ev
        return val, dval

    def X_and_deriv(self, w):
        w = complex(w)
        if w.imag < 0:
            vx, dx = self.X_and_deriv(w.conjugate())
            return vx.conjugate(), dx.conjugate()
        s = self.W_mob(w)
        if abs(abs(w) - 1.0) < 1e-12:
            q = complex(math.log(abs(s)), 0.0 if s.real >= 0 else math.pi)
        else:
            q = cmath.log(s)
            if q.imag < -1e-12:
                q += 2j * math.pi
        val, dzdq = self.Z_and_deriv(q)
        return val, dzdq * (self.W_mob_deriv(w) / s)

    def Y_and_deriv(self, w):
        w = complex(w)
        if w.imag < 0:
            vy, dy = self.Y_and_deriv(w.conjugate())
            return vy.conjugate(), dy.conjugate()
        s = self.W_mob(w)
        if abs(abs(w) - 1.0) < 1e-12:
            q = complex(math.log(abs(s)), 0.0 if s.real >= 0 else -math.pi)
        else:
            q = cmath.log(s)
            if q.imag > 1e-12:
                q -= 2j * math.pi
        val, dzdq = self.Z_and_deriv(q)
        return val, dzdq * (self.W_mob_deriv(w) / s)

    def X(self, w):
        if abs(w) < 1e-14:
            return 0.0 + 0.0j
        return self.X_and_deriv(w)[0]

    def Y(self, w):
        return self.Y_and_deriv(w)[0]

    def rh_sqrt(self, w):
        """Exact branch of rhSqrt s.delta w = sqrt((w-u)(w-conj(u))) cut on Gamma_-."""
        ub = self.u.conjugate()
        r = -ub * (w - self.u) / (w - ub)
        return (w - ub) * cmath.sqrt(r) / cmath.sqrt(-ub)

    def rh_sqrt_plus(self, theta):
        """Boundary limit rhSqrtPlus s.delta theta on |w|=1, theta in (-delta, 2pi-delta)."""
        if -self.delta < theta < self.delta:
            return cmath.exp(0.5j * theta) * math.sqrt(
                2.0 * (math.cos(theta) - math.cos(self.delta))
            )
        return -1j * cmath.exp(0.5j * theta) * math.sqrt(
            2.0 * (math.cos(self.delta) - math.cos(theta))
        )

    def compute_exterior_radii(self, radii):
        """Compute exteriorRadius s r = max(1, sup {|w|>1 : |Y(w)| <= r}) via strip scan + zoom."""
        xs_scan = np.linspace(-60.0, 0.0, 1200)
        ys_scan = np.linspace(0.0, self.h, 300)
        XX, YY = np.meshgrid(xs_scan, ys_scan)
        ZZ = XX + 1j * YY
        FF = self.F(ZZ)
        s_M = np.exp(ZZ - 1j * self.p)
        MM = (self.L - self.L.conjugate() * s_M) / (1.0 - s_M)
        ub = self.u.conjugate()

        results = {}
        for label, r_target in radii:
            best_w = 1.0
            best_info = None
            for k in [-1, 0, 1, 2, 3, 4]:
                QQ = FF - 1j * self.m - 2j * np.pi * k
                mask = (
                    (QQ.imag >= -np.pi - 1e-6)
                    & (QQ.imag <= 1e-6)
                    & (QQ.real <= 1e-6)
                )
                if not np.any(mask):
                    continue
                q_m = QQ[mask]
                m_m = MM[mask]
                z_m = ZZ[mask]
                if k == -1:
                    y_m = np.log(m_m)
                else:
                    y_m = m_m.copy()
                    for _ in range(k):
                        y_m = np.where(np.real(y_m) < 50, np.exp(y_m), 1e30)
                in_r = np.abs(y_m) <= r_target
                if not np.any(in_r):
                    continue
                s_q = np.exp(q_m[in_r])
                w_m = (ub * s_q - 1.0) / (s_q - ub)
                w_abs = np.abs(w_m)
                idx = int(np.argmax(w_abs))
                cand = float(w_abs[idx])
                if cand > best_w:
                    best_w = cand
                    best_info = (
                        k,
                        complex(z_m[in_r][idx]),
                        complex(w_m[idx]),
                        complex(y_m[in_r][idx]),
                    )
            if best_info is not None:
                k_b, z_b, _, _ = best_info
                x0, y0 = z_b.real, z_b.imag
                dx, dy = 0.12, 0.05
                for _ in range(12):
                    xs_f = np.linspace(max(-70.0, x0 - dx), min(0.0, x0 + dx), 61)
                    ys_f = np.linspace(max(0.0, y0 - dy), min(self.h, y0 + dy), 61)
                    XF, YF = np.meshgrid(xs_f, ys_f)
                    ZF = XF + 1j * YF
                    QF = self.F(ZF) - 1j * self.m - 2j * np.pi * k_b
                    msk = (
                        (QF.imag >= -np.pi - 1e-11)
                        & (QF.imag <= 1e-11)
                        & (QF.real <= 1e-11)
                    )
                    if not np.any(msk):
                        break
                    sf = np.exp(ZF[msk] - 1j * self.p)
                    yf = (self.L - self.L.conjugate() * sf) / (1.0 - sf)
                    if k_b == -1:
                        yf = np.log(yf)
                    else:
                        for _ in range(k_b):
                            yf = np.exp(yf)
                    in_rf = np.abs(yf) <= r_target
                    if not np.any(in_rf):
                        break
                    sqf = np.exp(QF[msk][in_rf])
                    wf = (ub * sqf - 1.0) / (sqf - ub)
                    wa = np.abs(wf)
                    idx = int(np.argmax(wa))
                    if float(wa[idx]) >= best_w:
                        best_w = float(wa[idx])
                        zf_best = complex(ZF[msk][in_rf][idx])
                        x0, y0 = zf_best.real, zf_best.imag
                        best_info = (
                            k_b,
                            zf_best,
                            complex(wf[idx]),
                            complex(yf[in_rf][idx]),
                        )
                    dx *= 0.25
                    dy *= 0.25
            results[label] = (r_target, best_w, best_info)
        return results


# =============================================================================
# Helper for Miracle 2 carrier demodulation
# =============================================================================


def extract_carrier_envelope(n_block, vals_complex, delta):
    """Fit v(n) = A e^{-i n delta} + B e^{+i n delta} on a consecutive block."""
    n_arr = np.array(n_block, dtype=float)
    y = np.array(vals_complex, dtype=np.complex128)
    X = np.column_stack([np.exp(-1j * n_arr * delta), np.exp(+1j * n_arr * delta)])
    coef, _, _, _ = np.linalg.lstsq(X, y, rcond=None)
    pred = X @ coef
    rel_res = float(np.max(np.abs(y - pred)) / np.max(np.abs(y)))
    return abs(coef[0]), abs(coef[1]), rel_res, coef[0], coef[1]


# =============================================================================
# Main 6-section verification pipeline
# =============================================================================


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--quick",
        action="store_true",
        help="Run a faster smoke verification (lower max degree)",
    )
    args = parser.parse_args()
    t_total = time.perf_counter()

    # Shared polynomial cache across all sections
    poly_cache = {}

    def get_poly(n):
        if n not in poly_cache:
            poly_cache[n] = solve_julia(n, bits=max(320, 6 * n + 128))
        return poly_cache[n]

    # =========================================================================
    # SECTION 1 — EXACT CONSTANTS & LEAN EXPONENTS
    # =========================================================================
    print("=" * 84)
    print("SECTION 1: EXACT CONSTANTS, LEAN EXPONENTS, AND KNESER REFERENCE")
    print("=" * 84)

    with ctx.workprec(450):
        L_acb, G_lin, phi_lin = linearizer()
        dphi_lin = phi_lin.derivative()
        a_arb, b_arb = L_acb.real, L_acb.imag
        R_arb = abs(L_acb)
        R2_arb = a_arb * a_arb + b_arb * b_arb
        pi_arb = arb.pi()
        beta_arb = 2 * pi_arb * b_arb / R2_arb
        beta_m1_arb = beta_arb - 1
        omega_arb = 4 * pi_arb * a_arb / R2_arb
        omega_half_arb = omega_arb / 2
        J0_acb = acb(0, 2 * pi_arb)
        lam_acb = 1 - L_acb / J0_acb
        gamma_acb = J0_acb / (J0_acb - L_acb)
        mu1_acb = acb(beta_m1_arb, omega_half_arb)
        nu_z_acb = lam_acb + mu1_acb
        two_bm1_arb = 2 * beta_m1_arb
        miracle2_arb = arb(3) / 2 + beta_m1_arb
        rho_arb = beta_m1_arb * (1 - b_arb / pi_arb)
        sharp_rate_arb = beta_m1_arb - lam_acb.real
        beta_rate_arb = beta_m1_arb - arb("0.5")
        half_period_arb = pi_arb / omega_arb

        assert float(abs(L_acb.exp() - L_acb)) < 1e-100

        print(f"L = a + ib          : |exp(L) - L| = {float(abs(L_acb.exp() - L_acb)):.2e}")
        print(f"  a = Re(L)         = {fmt_arb(a_arb, 28)}")
        print(f"  b = Im(L)         = {fmt_arb(b_arb, 28)}")
        print(f"  R = |L| = e^a     = {fmt_arb(R_arb, 28)}")
        print(f"  beta = 2pi*b/R^2  = {fmt_arb(beta_arb, 28)}")
        print(f"  beta - 1          = {fmt_arb(beta_m1_arb, 28)}")
        print(f"  omega = 4pi*a/R^2 = {fmt_arb(omega_arb, 28)}")
        print(f"  omega / 2         = {fmt_arb(omega_half_arb, 28)}")
        print(f"  pi / omega        = {fmt_arb(half_period_arb, 28)}  (theoretical sign-change half-period in log n)")
        print(f"  Re(lambda)        = {fmt_arb(lam_acb.real, 28)}")
        print(f"  Im(lambda)        = {fmt_arb(lam_acb.imag, 28)}")
        print(f"  Re(mu_1) = b - 1  = {fmt_arb(mu1_acb.real, 28)}")
        print(f"  Im(mu_1) = w / 2  = {fmt_arb(mu1_acb.imag, 28)}")
        print(f"  Re(nu_z)          = {fmt_arb(nu_z_acb.real, 28)}  (tip exponent: Re(lambda) + beta - 1)")
        print(f"  Im(nu_z)          = {fmt_arb(nu_z_acb.imag, 28)}")
        print(f"  2*(beta - 1)      = {fmt_arb(two_bm1_arb, 28)}  (DefectBound: two-beta rate, m_0=1, k_0=1)")
        print(f"  3/2 + (beta - 1)  = {fmt_arb(miracle2_arb, 28)}  (Miracle 2 G_L-cancellation rate)")
        print(f"  beta - 1 - Re(l)  = {fmt_arb(sharp_rate_arb, 28)}  (SharpRate: sharpCauchyAbelRate)")
        print(f"  beta - 1 - 1/2    = {fmt_arb(beta_rate_arb, 28)}  (BetaRate: betaCauchyAbelRate)")
        print(f"  rho               = {fmt_arb(rho_arb, 28)}  (Main.lean compact estimate exponent)")

        L_c = complex(float(a_arb), float(b_arb))
        R_flt = float(R_arb)
        beta_flt = float(beta_arb)
        omega_flt = float(omega_arb)
        lam_c = complex(float(lam_acb.real), float(lam_acb.imag))
        mu1_c = complex(float(mu1_acb.real), float(mu1_acb.imag))
        nu_z_c = complex(float(nu_z_acb.real), float(nu_z_acb.imag))

    t_k = time.perf_counter()
    B_poly, anchor, fourier_tail = kneser_primitive(60, 30, 120, "0.45", 420)
    B_poly_chk, _, _ = kneser_primitive(68, 34, 136, "0.47", 460)
    with ctx.workprec(400):
        dB_poly = B_poly.derivative()
        ddB_poly = dB_poly.derivative()
        dB_poly_chk = B_poly_chk.derivative()
        B_poly_c = acb_poly(B_poly.coeffs())
        dB_poly_c = acb_poly(dB_poly.coeffs())

        A_p1_arb = 2 * dB_poly(arb(1))
        A_p1_chk = 2 * dB_poly_chk(arb(1))
        P_half_arb = dB_poly(arb(1)) / dB_poly(arb(0))
        P_half_chk = dB_poly_chk(arb(1)) / dB_poly_chk(arb(0))
        P_p1_arb = -2 * ddB_poly(arb(1)) / dB_poly(arb(1))
        koenigs_coeff_acb = A_p1_arb * L_acb

        ref_diff_Ap1 = float(abs(A_p1_arb - A_p1_chk))
        ref_diff_Phalf = float(abs(P_half_arb - P_half_chk))
        assert ref_diff_Ap1 < 1e-40 and ref_diff_Phalf < 1e-40

        print(f"\nKneser reference (dual-grid cross-checked in {time.perf_counter() - t_k:.2f}s):")
        print(f"  A'(1)             = {fmt_arb(A_p1_arb, 28)}  (cross-check diff: {ref_diff_Ap1:.2e})")
        print(f"  P(1/2)            = {fmt_arb(P_half_arb, 28)}  (cross-check diff: {ref_diff_Phalf:.2e})")
        print(f"  P'(1)             = {fmt_arb(P_p1_arb, 28)}")
        print(
            f"  koenigsCoeff=A'(1)L = {fmt_arb(koenigs_coeff_acb.real, 22)} "
            f"+ {fmt_arb(koenigs_coeff_acb.imag, 22)} i"
        )
        koenigs_coeff_c = complex(
            float(koenigs_coeff_acb.real), float(koenigs_coeff_acb.imag)
        )
        P_half_flt = float(P_half_arb)

    # =========================================================================
    # SECTION 2 — KNESER-KOENIGS EXPANSION & m_0 = 1 (rho_1 != 0)
    # =========================================================================
    print("\n" + "=" * 84)
    print("SECTION 2: KNESER-KOENIGS EXPANSION (m_0 = 1) AND p_n'(L) -> A'(1) L")
    print("=" * 84)

    with ctx.workprec(380):
        turn = acb(0, 2 * arb.pi())
        m_tail = len(fourier_tail) // 2
        a_nome = []
        for j in range(m_tail):
            cj = acb(fourier_tail[j], fourier_tail[m_tail + j])
            if j == 0:
                a_nome.append((-anchor - 1 - cj).mid())
            else:
                a_nome.append((-cj * ((-anchor * j) * turn).exp()).mid())
        c0_nome = (turn * a_nome[0]).exp()

        old_cap = ctx.cap
        try:
            ctx.cap = 10
            ex_arg = acb_series([acb(0)] + [turn * a_nome[j] for j in range(1, 9)])
            w_of_q = acb_series([acb(0), c0_nome]) * ex_arg.exp()
            q_of_w = w_of_q.reversion()
            denom_q = acb_series(
                [acb(1)] + [turn * j * a_nome[j] for j in range(1, 9)]
            )
            psi_of_q = 1 / denom_q
            psi_of_w = acb_series([acb(0)])
            qpow = acb_series([acb(1)])
            for coeff in psi_of_q.coeffs():
                psi_of_w = psi_of_w + coeff * qpow
                qpow = qpow * q_of_w
            rhos = [psi_of_w[k] for k in range(4)]
        finally:
            ctx.cap = old_cap

        print("Kneser-Koenigs defect expansion P(z)/P_Koenigs(z) = 1 + sum_{k>=1} rho_k w(z)^k")
        print("  where w(z) = exp(2*pi*i * A(z)) is the canonical Kneser cylinder coordinate:")
        for k in range(1, 4):
            rk = rhos[k]
            print(
                f"  rho_{k} = {float(rk.real):+.12f} {float(rk.imag):+.12f}i  "
                f"(|rho_{k}| = {float(abs(rk)):.12f}, arg = {math.atan2(float(rk.imag), float(rk.real)):+.8f} rad)"
            )
        assert abs(float(abs(rhos[1])) - 0.569549647730) < 1e-8
        print("  -> Certified empirically: |rho_1| = 0.569549647730 != 0  ==>  firstDefectOrder m_0 = 1.")

        # Independent pointwise cross-check: P(z) from B_poly vs P_Koenigs(z) from linearizer
        z_chk = acb("0.45", "0.38")
        P_chk = dB_poly(arb(1)) / dB_poly_c(2 * z_chk - 1)
        A_chk = B_poly_c(2 * z_chk - 1) - 1
        w_chk = (turn * A_chk).exp()
        # Pull z_chk back to L via log to evaluate P_Koenigs(z_chk) = A'(1) / u'(z_chk)
        wk, dwk = z_chk, acb(1)
        while abs(wk - L_acb) > arb("0.001"):
            dwk = (dwk / wk).mid()
            wk = wk.log().mid()
        chi_k = phi_lin(wk - L_acb)
        dchi_k = dphi_lin(wk - L_acb)
        du_chk = (dchi_k / (L_acb * chi_k) * dwk).mid()
        PK_chk = A_p1_arb / du_chk
        ratio_exact = P_chk / PK_chk
        ratio_trunc = 1 + sum(rhos[k] * (w_chk**k) for k in range(1, 4))
        pt_err = float(abs(ratio_exact - ratio_trunc))
        assert pt_err < 1e-4
        print(
            f"  Independent check at z = 0.45 + 0.38i (|w(z)| = {float(abs(w_chk)):.4e}):\n"
            f"    P(z)/P_Koenigs(z) direct vs 3-term series diff = {pt_err:.3e} (expected O(|w|^4) ~ {float(abs(w_chk))**4:.2e})"
        )

    ns_main = [20, 40, 60, 80, 120, 160] if args.quick else [20, 40, 60, 80, 120, 160, 200, 240]
    ns_dp = [n for n in [40, 80, 120, 160, 200, 240] if n <= max(ns_main)]
    print(f"\nConvergence of p_n'(L) -> koenigsCoeff = A'(1) L (|A'(1) L| = {abs(koenigs_coeff_c):.10f}):")
    print(f"  {'n':>4} {'Re p_n\'(L)':>15} {'Im p_n\'(L)':>15} {'|p_n\'(L) - A\'(1)L|':>20} {'|p_n\'(L)/A\'(1)L - 1|':>21}")
    for n in ns_dp:
        coeffs = get_poly(n)
        with ctx.workprec(max(360, 6 * n + 128)):
            dpn = acb_poly([acb(c) for c in coeffs]).derivative()
            dpL = dpn(L_acb)
            dpL_c = complex(float(dpL.real), float(dpL.imag))
        err_dp = abs(dpL_c - koenigs_coeff_c)
        print(
            f"  {n:4d} {dpL_c.real:+15.10f} {dpL_c.imag:+15.10f} "
            f"{err_dp:20.6e} {err_dp / abs(koenigs_coeff_c):21.6e}"
        )

    # =========================================================================
    # SECTION 3 — SHIFTED (k+1) HARMONIC OSCILLATION LAW, k_0 = 1, SIGN CHANGES
    # =========================================================================
    print("\n" + "=" * 84)
    print("SECTION 3: EXACT SHIFTED (k+1) HARMONIC OSCILLATION LAW & SIGN CHANGES")
    print("=" * 84)
    print("Convention (exact match to Lean `CauchyAbelRate.harmonicError`):")
    print("  harmonicError(k, n) = int_0^1 (p_n(x)/P(x) - 1) A'(x) exp(+2*pi*i*k*A(x)) dx")
    print("                      = int_{-1}^0 (p_n(T(t))/P(T(t)) - 1) exp(+2*pi*i*k*t) dt")
    print("  Asymptotic law (`harmonicError_cpow_asymptotic_limit`, m_0 = 1):")
    print("    n^{(k+1) mu_1} * harmonicError(k, n)        -> C_k,       mu_1 = (beta - 1) + i*(omega/2)")
    print("  Conjugate standard Fourier mode c_k(n) = conj(harmonicError(k, n)):")
    print("    n^{(k+1) conj(mu_1)} * conj(harmonicError)  -> conj(C_k), conj(mu_1) = (beta - 1) - i*(omega/2)")

    with ctx.workprec(380):
        N_quad = 96
        xs_q, Ps_q = [], []
        for m_i in range(N_quad):
            t_val = arb(m_i) / N_quad
            y = 2 * t_val - 1
            for _ in range(10):
                y = (y - (B_poly(y).mid() - t_val) / dB_poly(y).mid()).mid()
            xs_q.append(((y + 1) / 2).mid())
            Ps_q.append((dB_poly(arb(1)) / dB_poly(y)).mid())
        # Lean sign: exp(+2*pi*i * k * A(x)), where A(x_m) = t_m - 1 so exp(+2*pi*i*k*A) = exp(+2*pi*i*k*m/N)
        exp_pos = [
            [acb(0, 2 * arb.pi() * k * m_i / N_quad).exp().mid() for m_i in range(N_quad)]
            for k in range(4)
        ]

    def eval_harmonics(n, compute_tip=False):
        coeffs = get_poly(n)
        bits = max(320, 6 * n + 128)
        with ctx.workprec(bits):
            pn = arb_poly(coeffs)
            qs = [(pn(x) / P - 1).mid() for x, P in zip(xs_q, Ps_q)]
            sup_err = max(float(abs(pn(x) - P)) for x, P in zip(xs_q, Ps_q))
            err_half = float(pn(arb("0.5")) - P_half_arb)
            hs = []
            for k in range(4):
                s = sum(q * e for q, e in zip(qs, exp_pos[k])) / N_quad
                hs.append(complex(float(s.real), float(s.imag)))
            pL_c = None
            if compute_tip:
                pn_c = acb_poly([acb(c) for c in coeffs])
                vL = pn_c(L_acb)
                pL_c = complex(float(vL.real), float(vL.imag))
            return hs, sup_err, err_half, pL_c

    print("\n--- Table 3A: Shifted harmonic moduli, rescaled limits, ratios, sup error, and p_n(L) ---")
    print(
        f"{'n':>4} {'|h_1(n)|':>11} {'|h_2(n)|':>11} {'|h_3(n)|':>11} "
        f"{'|n^(2u1)h1|':>12} {'arg(W_1)':>10} {'|n^(3u1)h2|':>12} "
        f"{'|h1|^3/|h2|^2':>13} {'|h1h3/h2^2|':>11} {'sup|p_n-P|':>11} {'|p_n(L)|n^vn':>12}"
    )
    W1_list = []
    W2_list = []
    for n in ns_main:
        hs, sup_err, _, pL_c = eval_harmonics(n, compute_tip=True)
        h1, h2, h3 = hs[1], hs[2], hs[3]
        W1 = h1 * cmath.exp(2.0 * mu1_c * math.log(n))
        W2 = h2 * cmath.exp(3.0 * mu1_c * math.log(n))
        W1_list.append((n, W1))
        W2_list.append((n, W2))
        ratio_32 = (abs(h1) ** 3) / (abs(h2) ** 2)
        ratio_132 = abs(h1 * h3) / (abs(h2) ** 2)
        pL_scaled = abs(pL_c) * (n ** nu_z_c.real)
        print(
            f"{n:4d} {abs(h1):11.4e} {abs(h2):11.4e} {abs(h3):11.4e} "
            f"{abs(W1):12.6f} {cmath.phase(W1):+10.6f} {abs(W2):12.6f} "
            f"{ratio_32:13.6f} {ratio_132:11.6f} {sup_err:11.4e} {pL_scaled:12.6f}"
        )

    W1_last = W1_list[-1][1]
    W2_last = W2_list[-1][1]
    assert abs(W1_last) > 0.05 and abs(W2_last) > 0.5
    print(f"\nRescaled limits at n = {ns_main[-1]}:")
    print(
        f"  C_1 ~= n^(2*mu_1) * harmonicError(1, n) = {W1_last.real:+.6f} {W1_last.imag:+.6f}i  (|C_1| = {abs(W1_last):.6f} != 0 ==> k_0 = 1)"
    )
    print(
        f"  conj(C_1) (standard Fourier convention) = {W1_last.real:+.6f} {-W1_last.imag:+.6f}i"
    )
    print(
        f"  C_2 ~= n^(3*mu_1) * harmonicError(2, n) = {W2_last.real:+.6f} {W2_last.imag:+.6f}i  (|C_2| = {abs(W2_last):.6f} != 0)"
    )

    # Table 3B: Consecutive-degree sign changes across n = 10..160 (10..120 in --quick)
    n_sign_max = 120 if args.quick else 160
    t_sc = time.perf_counter()
    ns_consec = list(range(10, n_sign_max + 1))
    re_h1, im_h1, err_half_seq = [], [], []
    for n in ns_consec:
        hs, _, eh, _ = eval_harmonics(n, compute_tip=False)
        re_h1.append(hs[1].real)
        im_h1.append(hs[1].imag)
        err_half_seq.append(eh)

    def find_sign_changes(ns_seq, vals):
        flips = []
        for i in range(len(ns_seq) - 1):
            v1, v2 = vals[i], vals[i + 1]
            if v1 == 0.0 or v2 == 0.0 or (v1 > 0) != (v2 > 0):
                # Linear interpolation in log(n) for crossing point
                t = abs(v1) / (abs(v1) + abs(v2)) if (abs(v1) + abs(v2)) > 0 else 0.5
                n_cross = ns_seq[i] + t * (ns_seq[i + 1] - ns_seq[i])
                flips.append((ns_seq[i], ns_seq[i + 1], n_cross, v1, v2))
        return flips

    flips_re = find_sign_changes(ns_consec, re_h1)
    flips_im = find_sign_changes(ns_consec, im_h1)
    flips_half = find_sign_changes(ns_consec, err_half_seq)
    theo_half_period = math.pi / omega_flt

    def cluster_flips(flips):
        clusters = []
        for item in flips:
            if not clusters or item[0] - clusters[-1][-1][1] > 3:
                clusters.append([item])
            else:
                clusters[-1].append(item)
        return clusters

    print(
        f"\n--- Table 3B: Consecutive-degree sign changes on n = 10..{n_sign_max} "
        f"(computed in {time.perf_counter() - t_sc:.2f}s) ---"
    )
    print(
        f"Theoretical half-period between macro zero crossings: pi / omega = {theo_half_period:.6f} "
        f"(factor exp(pi/omega) = {math.exp(theo_half_period):.5f})"
    )
    print(
        "  (Subleading O(1/n) alternating ripples can induce a local triple crossing right at a macro zero.)"
    )
    for label, flips in [
        ("Re(harmonicError(1, n))", flips_re),
        ("Im(harmonicError(1, n))", flips_im),
        ("p_n(1/2) - P(1/2)", flips_half),
    ]:
        clusters = cluster_flips(flips)
        centers = [sum(f[2] for f in cl) / len(cl) for cl in clusters]
        print(
            f"  {label:26s}: {len(flips)} raw flip(s) in {len(clusters)} macro crossing(s)"
        )
        for ci, (cl, ctr) in enumerate(zip(clusters, centers)):
            dlog_str = (
                f"Delta(log n_macro) = {math.log(ctr / centers[ci - 1]):.5f} "
                f"(vs pi/omega = {theo_half_period:.5f})"
                if ci > 0
                else "(first macro crossing in window)"
            )
            span = f"n = {cl[0][0]}..{cl[-1][1]}"
            print(
                f"    Macro crossing #{ci + 1}: center n* ~ {ctr:6.2f} ({span}, {len(cl)} raw flip(s))  {dlog_str}"
            )
            for n1, n2, nc, v1, v2 in cl:
                print(f"      raw flip n = {n1:3d} -> {n2:3d} (n* ~ {nc:6.2f}): {v1:+.3e} -> {v2:+.3e}")
    assert len(flips_re) >= 1 and len(flips_im) >= 1 and len(flips_half) >= 1

    # =========================================================================
    # SECTION 4 — CANONICAL WELDING CHARTS (X, Y), exteriorRadius, M_n(r)^(1/n)
    # =========================================================================
    print("\n" + "=" * 84)
    print("SECTION 4: CANONICAL WELDING CHARTS (X, Y) AND EXACT exteriorRadius s r")
    print("=" * 84)

    t_w = time.perf_counter()
    wc = WeldingCharts(L_c)
    assert wc.res_seam < 1e-12 and wc.res_right < 1e-12 and wc.res_zero < 1e-12
    print(f"Strip map F(z) solved in {time.perf_counter() - t_w:.3f}s:")
    print(f"  Verification residuals (500 independent test points):")
    print(f"    max |Re F(iy)| on [0, h]                   = {wc.res_right:.3e}")
    print(f"    max |F(x+ih) - F(T(x)) - 2pi i| on [-26,0] = {wc.res_seam:.3e}")
    print(f"    |F(0)|                                     = {wc.res_zero:.3e}")
    print(f"  Canonical welding constants:")
    print(f"    delta         = {wc.delta:.12f} rad ({math.degrees(wc.delta):.8f} deg)")
    print(f"    c_inf         = {wc.c_inf:.12f}")
    print(f"    1 / c_inf     = {1.0 / wc.c_inf:.12f}")
    Xm1, Xp1, Yp1 = wc.X(-1.0), wc.X(1.0), wc.Y(1.0)
    Ym1 = wc.Y(-1.0)
    assert abs(Ym1 - Xm1) < 1e-11 and abs(Yp1 - cmath.exp(Xp1)) < 1e-11
    print(f"    X(-1)         = {Xm1.real:+.12f}  (|Y(-1) - X(-1)|    = {abs(Ym1 - Xm1):.2e})")
    print(f"    X(1)          = {Xp1.real:+.12f}")
    print(f"    Y(1)          = {Yp1.real:+.12f}  (|Y(1) - exp(X(1))| = {abs(Yp1 - cmath.exp(Xp1)):.2e})")

    rad_specs = [("1.0", 1.0), ("R", R_flt), ("1.5", 1.5), ("2.0", 2.0), ("3.0", 3.0)]
    ext_radii = wc.compute_exterior_radii(rad_specs)
    assert abs(ext_radii["R"][1] - 1.000000016722) < 1e-10
    print("\n--- Table 4A: Exact `exteriorRadius s r` from canonical chart Y(w) ---")
    print(f"  {'r':>4} {'value':>10} {'exteriorRadius s r':>20} {'excess G(r)-1':>15} {'maximizing arg(Y)':>18}")
    for label, _ in rad_specs:
        rv, gr, info = ext_radii[label]
        arg_str = (
            f"{math.degrees(cmath.phase(info[3])):+.2f} deg"
            if info is not None
            else "(none: |Y|>r)"
        )
        print(f"  {label:>4s} {rv:10.6f} {gr:20.12f} {gr - 1.0:15.6e} {arg_str:>18s}")

    ns_rad = [n for n in [40, 80, 120, 160, 200, 240] if n <= max(ns_main)]
    print("\n--- Table 4B: M_n(r)^(1/n) vs `exteriorRadius s r` and |a_n|^(1/n) vs 1/c_inf ---")
    print(
        f"  {'n':>4} {'r=1.0':>11} {'r=R':>11} {'r=1.5':>11} {'r=2.0':>11} {'r=3.0':>11} {'|a_n|^(1/n)':>13}"
    )
    mn_cache = {label: {} for label, _ in rad_specs}
    for n in ns_rad:
        coeffs = get_poly(n)
        bits = max(320, 4 * n + 128)
        row_str = f"  {n:4d}"
        for label, _ in rad_specs:
            M_val, lm, mr, thd = max_on_circle_exact(coeffs, label, R_arb, n, bits=bits)
            mn_cache[label][n] = (M_val, lm, mr, thd)
            row_str += f" {mr:11.7f}"
        with ctx.workprec(bits):
            an_rt = float(abs(coeffs[-1]) ** (arb(1) / n))
        row_str += f" {an_rt:13.9f}"
        print(row_str)
    print(
        f"  {'lim':>4} "
        + " ".join(f"{ext_radii[label][1]:11.7f}" for label, _ in rad_specs)
        + f" {1.0 / wc.c_inf:13.9f}"
    )

    # =========================================================================
    # SECTION 5 — DIRECT VERIFICATION OF `scalar_rh_formula` & MIRACLE 2
    # =========================================================================
    print("\n" + "=" * 84)
    print("SECTION 5: `scalar_rh_formula` VERIFICATION & MIRACLE 2 (G_L-CANCELLATION)")
    print("=" * 84)

    n_rh = 12
    pn_rh_c = [float(c) for c in get_poly(n_rh)]

    def pn_rh_eval(z):
        s = 0j
        for c in reversed(pn_rh_c):
            s = s * z + c
        return s

    nodes, weights = np.polynomial.legendre.leggauss(64)
    s_gl = 0.5 * (nodes + 1.0)
    w_gl = 0.5 * weights
    quad_pts = []
    d = wc.delta
    for s_i, w_i in zip(s_gl, w_gl):
        quad_pts.append((-d + d * (s_i**3), d * 3.0 * (s_i**2) * w_i, +1))
        quad_pts.append((d - d * (s_i**3), d * 3.0 * (s_i**2) * w_i, +1))
        quad_pts.append((d + (math.pi - d) * (s_i**3), (math.pi - d) * 3.0 * (s_i**2) * w_i, -1))
        quad_pts.append(
            ((2 * math.pi - d) - (math.pi - d) * (s_i**3), (math.pi - d) * 3.0 * (s_i**2) * w_i, -1)
        )

    jump_data = []
    for th, dth, arc in quad_pts:
        zeta = cmath.exp(1j * th)
        dzeta = 1j * zeta * dth
        Xz, Xpz = wc.X_and_deriv(zeta)
        Spz = wc.rh_sqrt_plus(th)
        if arc == -1:
            dphi = (zeta ** (-n_rh)) * cmath.exp(-Xz) * pn_rh_eval(cmath.exp(Xz)) / (Xpz * Spz)
        else:
            dphi = -(zeta ** (-n_rh)) * pn_rh_eval(Xz) / (Xpz * Spz)
        jump_data.append((zeta, dphi * dzeta))

    print(f"--- Table 5A: Direct check of `scalar_rh_formula` at n = {n_rh} ---")
    rh_tests = [
        ("interior w =  0.3 + 0.2i", 0.3 + 0.2j),
        ("interior w = -0.4 + 0.1i", -0.4 + 0.1j),
        ("exterior w =  2.0 + 0.5i", 2.0 + 0.5j),
        ("exterior w = -1.8 + 0.4i", -1.8 + 0.4j),
    ]
    print(f"  {'test point':26s} {'|LHS|':>14} {'|RHS|':>14} {'rel_err':>12}")
    for label, w_pt in rh_tests:
        rhs = sum(wv / (z - w_pt) for z, wv in jump_data) / (2j * math.pi)
        if abs(w_pt) < 1.0:
            Xw, Xpw = wc.X_and_deriv(w_pt)
            rn = cmath.exp(-Xw) * pn_rh_eval(cmath.exp(Xw)) - pn_rh_eval(Xw)
            lhs = (rn / ((w_pt**n_rh) * Xpw)) / wc.rh_sqrt(w_pt)
        else:
            Yw, Ypw = wc.Y_and_deriv(w_pt)
            lhs = (pn_rh_eval(Yw) / ((w_pt**n_rh) * Ypw)) / wc.rh_sqrt(w_pt)
        rel = abs(lhs - rhs) / abs(lhs)
        assert rel < 1e-6
        print(f"  {label:26s} {abs(lhs):14.6e} {abs(rhs):14.6e} {rel:12.3e}")

    # Miracle 2: Consecutive-degree demodulated amplitude of a_n c_inf^n, r_n(X(0.5))/0.5^n, p_n(Y(2.0))/2^n
    blocks = (
        [list(range(36, 45)), list(range(56, 65)), list(range(76, 85)), list(range(112, 121))]
        if args.quick
        else [
            list(range(56, 65)),
            list(range(76, 85)),
            list(range(116, 125)),
            list(range(156, 165)),
            list(range(196, 205)),
        ]
    )
    miracle2_exp = 1.5 + (beta_flt - 1.0)
    z_in_05 = wc.X(0.5 + 0.0j)
    z_out_20 = wc.Y(2.0 + 0.0j)
    miracle_targets = [
        ("a_n * c_inf^n", "an", None, None),
        ("r_n(X(0.5)) / 0.5^n", "in", 0.5 + 0.0j, z_in_05),
        ("p_n(Y(2.0)) / 2.0^n", "out", 2.0 + 0.0j, z_out_20),
    ]
    print(f"\n--- Table 5B: Miracle 2 (G_L-cancellation): demodulated amplitude ~ n^(-{miracle2_exp:.6f}) ---")
    print("  (Blocks of 9 consecutive degrees remove the cos(n*delta + phi) carrier wave.)")
    for name, kind, w_pt, z_pt in miracle_targets:
        print(f"\n  Sequence: {name}")
        print(f"    {'n_mid':>5} {'|A(n_mid)|':>14} {'carrier_res':>12} {'|A|*n^1.5':>13} {'|A|*n^(3/2+b-1)':>17}")
        mids, amps = [], []
        for blk in blocks:
            n_mid = blk[len(blk) // 2]
            vals = []
            for n in blk:
                coeffs = get_poly(n)
                bits = max(360, 6 * n + 128)
                with ctx.workprec(bits):
                    if kind == "an":
                        v = coeffs[-1] * (arb(f"{wc.c_inf:.16f}") ** n)
                        vals.append(complex(float(v), 0.0))
                    else:
                        pn = acb_poly([acb(c) for c in coeffs])
                        z_a = acb(arb(f"{z_pt.real:.16f}"), arb(f"{z_pt.imag:.16f}"))
                        w_a = acb(arb(f"{w_pt.real:.16f}"), arb(f"{w_pt.imag:.16f}"))
                        if kind == "in":
                            v = ((-z_a).exp() * pn(z_a.exp()) - pn(z_a)) / (w_a**n)
                        else:
                            v = pn(z_a) / (w_a**n)
                        vals.append(complex(float(v.real), float(v.imag)))
            a_m, _, rres, _, _ = extract_carrier_envelope(blk, vals, wc.delta)
            mids.append(n_mid)
            amps.append(a_m)
            print(
                f"    {n_mid:5d} {a_m:14.6e} {rres:12.3e} "
                f"{a_m * (n_mid**1.5):13.5e} {a_m * (n_mid**miracle2_exp):17.6f}"
            )
        nf = np.array(mids[1:], dtype=float)
        la = np.log(np.array(amps[1:], dtype=float))
        slope, _ = np.polyfit(np.log(nf), la, 1)
        print(
            f"    -> Log-log slope (n_mid >= {int(nf[0])}): {-slope:.5f}  "
            f"(theory 3/2 + beta - 1 = {miracle2_exp:.5f}, naive RH = 1.50000)"
        )
        assert abs(-slope - miracle2_exp) < 0.25

    # =========================================================================
    # SECTION 6 — DIRECT VERIFICATION OF `AngularRate` ENDPOINT DICHOTOMY
    # =========================================================================
    print("\n" + "=" * 84)
    print("SECTION 6: `AngularRate` ENDPOINT DICHOTOMY (SMALL r vs SUPERCRITICAL r)")
    print("=" * 84)

    # 6A: Small-radius positive angular measure of {theta in (0, 2pi] : |P(r e^{i theta})| > 1}
    print("--- Table 6A: Small-radius endpoint set {theta in (0, 2pi] : |P(r e^{i theta})| > 1} ---")
    with ctx.workprec(320):
        turn = acb(0, 2 * arb.pi())
        A_p1_local = 2 * dB_poly(arb(1))

        def eval_P_bpoly(z_acb):
            if float(z_acb.real) >= -0.05:
                return dB_poly(arb(1)) / dB_poly_c(2 * z_acb - 1)
            ez = z_acb.exp()
            return (-z_acb).exp() * (dB_poly(arb(1)) / dB_poly_c(2 * ez - 1))

        def eval_P_circle_upper(r_val, M_th=360):
            """Evaluate |P(r e^{i theta})| accurately for theta in [0, pi] with certified branch tracking."""
            thetas = np.linspace(0.0, math.pi, M_th + 1)
            mods = np.empty(M_th + 1, dtype=float)
            u_prev = None
            max_overlap_err = 0.0
            for idx, th in enumerate(thetas):
                z_acb = acb(arb(r_val * math.cos(th)), arb(r_val * math.sin(th)))
                im_z = float(z_acb.imag)
                if im_z <= 0.24:
                    p_bp = eval_P_bpoly(z_acb)
                    mods[idx] = float(abs(p_bp))
                    if im_z >= 0.18 and u_prev is not None:
                        # Cross-check overlap when leaving nome zone on the left
                        w, dw, steps = z_acb, acb(1), 0
                        while abs(w - L_acb) > arb("0.001"):
                            dw = (dw / w).mid()
                            w = w.log().mid()
                            steps += 1
                        chi = phi_lin(w - L_acb)
                        dchi = dphi_lin(w - L_acb)
                        u = (chi.log() / L_acb + steps).mid()
                        shift = round(float(((u_prev - u) * L_acb / turn).real))
                        u = u + shift * turn / L_acb
                        q = (turn * u).exp()
                        du = (dchi / (L_acb * chi) * dw).mid()
                        dA = du * (1 + sum(turn * j * a_nome[j] * (q**j) for j in range(1, m_tail)))
                        p_nm = A_p1_local / dA
                        max_overlap_err = max(max_overlap_err, float(abs(p_nm - p_bp)))
                        u_prev = None
                else:
                    w, dw, steps = z_acb, acb(1), 0
                    while abs(w - L_acb) > arb("0.001"):
                        dw = (dw / w).mid()
                        w = w.log().mid()
                        steps += 1
                    chi = phi_lin(w - L_acb)
                    dchi = dphi_lin(w - L_acb)
                    u = (chi.log() / L_acb + steps).mid()
                    du = (dchi / (L_acb * chi) * dw).mid()
                    if u_prev is None:
                        # Anchor branch against B_poly at entry point into upper arc
                        p_bp = eval_P_bpoly(z_acb)
                        best_k, best_e = 0, 1e99
                        for k in range(-6, 7):
                            uk = u + k * turn / L_acb
                            qk = (turn * uk).exp()
                            if float(abs(qk)) >= 0.95:
                                continue
                            dAk = du * (
                                1 + sum(turn * j * a_nome[j] * (qk**j) for j in range(1, m_tail))
                            )
                            err = float(abs(A_p1_local / dAk - p_bp))
                            if err < best_e:
                                best_e, best_k = err, k
                        u = u + best_k * turn / L_acb
                        max_overlap_err = max(max_overlap_err, best_e)
                    else:
                        shift = round(float(((u_prev - u) * L_acb / turn).real))
                        u = u + shift * turn / L_acb
                    u_prev = u
                    q = (turn * u).exp()
                    dA = du * (1 + sum(turn * j * a_nome[j] * (q**j) for j in range(1, m_tail)))
                    mods[idx] = float(abs(A_p1_local / dA))
            return thetas, mods, max_overlap_err

        print(
            f"  {'r':>5} {'frac(|P|>1)':>13} {'rad_meas(0,2pi]':>16} {'max_|z|=r |P|':>15} "
            f"{'theta_gt1_range(deg)':>22} {'overlap_err':>12}"
        )
        for r_val in [0.25, 0.5, 0.8, 1.0]:
            thetas, mods, ov_err = eval_P_circle_upper(r_val, M_th=360)
            # Refine crossing theta_0 where |P(r e^{i theta})| = 1 on [0, pi]
            gt = mods > 1.0
            # By Schwarz reflection |P(conj z)| = |P(z)|, measure on (0, 2pi] is 2 * measure on [0, pi]
            # Compute piecewise-linear interpolated measure on [0, pi]
            meas_upper = 0.0
            crossings = []
            for i in range(len(thetas) - 1):
                m1, m2 = mods[i] - 1.0, mods[i + 1] - 1.0
                dt = thetas[i + 1] - thetas[i]
                if m1 > 0 and m2 > 0:
                    meas_upper += dt
                elif (m1 > 0) != (m2 > 0):
                    t = abs(m1) / (abs(m1) + abs(m2))
                    crossings.append(thetas[i] + t * dt)
                    meas_upper += (t * dt) if m1 > 0 else ((1.0 - t) * dt)
            frac = meas_upper / math.pi
            rad_meas = 2.0 * meas_upper
            assert frac > 0.1 and ov_err < 1e-20
            rng_str = (
                f"[{math.degrees(crossings[0]):.2f}, 180.00]"
                if len(crossings) == 1 and mods[-1] > 1.0
                else (
                    f"[{math.degrees(crossings[0]):.2f}, {math.degrees(crossings[-1]):.2f}]"
                    if len(crossings) >= 2
                    else "all"
                )
            )
            print(
                f"  {r_val:5.2f} {frac:13.6f} {rad_meas:16.6f} {float(np.max(mods)):15.8f} "
                f"{rng_str:>22s} {ov_err:12.2e}"
            )

    # 6B: Supercritical / critical ratio M_n(r) / exteriorRadius(s, r)^n -> 0
    print("\n--- Table 6B: Decay of M_n(r) / exteriorRadius(s, r)^n for r in {1.5, 2.0, 3.0} (and r = R) ---")
    print(f"  {'n':>4} {'r=R (G~1+1.67e-8)':>19} {'r=1.5':>15} {'r=2.0':>15} {'r=3.0':>15}")
    ratios_6b = {label: [] for label in ["R", "1.5", "2.0", "3.0"]}
    for n in ns_rad:
        row = f"  {n:4d}"
        for label in ["R", "1.5", "2.0", "3.0"]:
            _, lm, _, _ = mn_cache[label][n]
            gr = ext_radii[label][1]
            ratio_val = math.exp(lm - n * math.log(gr))
            ratios_6b[label].append((n, ratio_val))
            width = 19 if label == "R" else 15
            row += f" {ratio_val:{width}.6e}"
        print(row)

    for label in ["1.5", "2.0", "3.0"]:
        assert ratios_6b[label][-1][1] < ratios_6b[label][0][1]
    print("  Note: For r = R, exteriorRadius(s, R) - 1 ~= 1.6722e-8, so G(R)^n only becomes large")
    print("  for n >> 6e7 (the finite-degree 'tip paradox'); for r >= 1.5, decay to 0 is immediate.")

    print("\n" + "=" * 84)
    print(f"ALL 6 SECTIONS PASSED ALL ASSERTIONS (total runtime: {time.perf_counter() - t_total:.2f}s)")
    print("=" * 84)


if __name__ == "__main__":
    main()
