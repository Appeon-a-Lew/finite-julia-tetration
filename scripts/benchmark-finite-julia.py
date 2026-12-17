#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.10"
# dependencies = ["python-flint==0.9.0"]
# ///
"""Numerical experiment with accelerated finite Julia polynomials, base e.

    uv run scripts/benchmark-finite-julia.py
    uv run scripts/benchmark-finite-julia.py --runs 70 --scale 10
    uv run scripts/benchmark-finite-julia.py 0.5 1.337
    uv run scripts/benchmark-finite-julia.py --method kneser 0.5 1.337

Without arguments, compare from-scratch and memoized computations on one
CPU thread. With arguments, evaluate the hybrid at heights in [0, 2).
Each solver saves its Taylor polynomial under $XDG_CACHE_HOME/finite-julia-benchmark
(default ~/.cache/finite-julia-benchmark). Only the coefficients go to disk.
Heights and answers are memoized in RAM. No reference values or GPU are
needed to build either polynomial.

This hybrid selects a linear combination of p_104 through p_124 using
complex Fourier constraints. The Lean theorem for the original p_n does
not certify this acceleration or give a 50-place error bound. The numbers
below use approximate solves and midpoint arithmetic throughout.
"""

import argparse
import hashlib
import json
import os
import subprocess
import sys
from decimal import Decimal, localcontext
from functools import lru_cache
from pathlib import Path
from statistics import median
from tempfile import NamedTemporaryFile
from time import perf_counter

import flint
from flint import (
    acb,
    acb_mat,
    acb_poly,
    acb_series,
    arb,
    arb_mat,
    arb_poly,
    arb_series,
    ctx,
)

DEGREE, MODES, NODES = 124, 10, 36
EVAL_BITS, ORDER = 270, 120
METHODS = ("hybrid", "kneser")
CACHE_DIR = (
    Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache")
    / "finite-julia-benchmark"
)


def linearizer():
    """Return L, G and G inverse, where exp(L + G(t)) = L + G(L*t)."""
    L = -acb(-1).lambertw(-1)
    order = ctx.prec // 8 + 5
    powers = [L**i for i in range(order)]
    c = [acb(0), acb(1)]
    for j in range(2, order):
        s = sum(k * c[k] * powers[j - k - 1] * c[j - k] for k in range(1, j))
        c.append((s / (j * (powers[j - 1] - 1))).mid())
    ctx.cap = order
    phi = acb_poly([x.mid() for x in acb_series(c).reversion().coeffs()])
    return L, acb_poly(c), phi


def arc(count):
    """Sample z(t) with z(t+1) = exp(z(t)) and return (z, 1/z')."""
    L, G, phi = linearizer()
    derivative = G.derivative()
    z = acb(arb("0.045"), arb("0.42"))
    steps = 23
    for _ in range(steps):
        z = z.log().mid()
    start = phi(z - L).mid()
    factor = (L / count).exp().mid()
    for i in range(count):
        s = (start * factor**i).mid()
        z = (L + G(s)).mid()
        dz = (derivative(s) * s * L).mid()
        for _ in range(steps):
            z = z.exp().mid()
            dz = (dz * z).mid()
        yield z, (1 / dz).mid()


def moment_rows(n, m, count):
    """Kill the first m negative modes of p(z(t))/z'(t) by quadrature."""
    V = acb_mat(count, n + 1)
    D = acb_mat(m, count)
    root = acb(0, 2 * arb.pi() / count).exp().mid()
    roots = [(root**k).mid() for k in range(count)]
    for i, (z, value) in enumerate(arc(count)):
        for j in range(n + 1):
            V[i, j] = value
            value = (value * z).mid()
        for k in range(1, m + 1):
            D[k - 1, i] = roots[i * k % count]
    block = D * V
    rows = []
    for k in range(m):
        row = [block[k, j] for j in range(n + 1)]
        rows.extend(([x.real.mid() for x in row], [x.imag.mid() for x in row]))
    return rows


def solve_julia(n, extra=()):
    """Fix p(0)=1, match d coefficients of exp(-x)p(exp x)-p(x), then add rows."""
    d = n - len(extra)
    ctx.cap = d
    # Column j corresponds to x^(j+1) and contributes exp(j*x)-x^(j+1).
    cols = [[arb(1)] + [arb(0)] * (d - 1)]
    for j in range(1, n):
        cols.append([x.mid() for x in arb_series([0, j]).exp().coeffs()])
    for i in range(1, d):
        cols[i - 1][i] = (cols[i - 1][i] - 1).mid()
    A = arb_mat([*map(list, zip(*cols)), *(row[1:] for row in extra)])
    rhs = [arb(0)] + [(-x).mid() for x in arb_series([0, -1]).exp().coeffs()[1:]]
    rhs.extend(-row[0] for row in extra)
    return [arb(1)] + A.solve(arb_mat(n, 1, rhs), algorithm="approx").entries()


def hybrid_coefficients(bits=320, arc_bits=256):
    with ctx.workprec(arc_bits):
        rows = moment_rows(DEGREE, MODES, NODES)
    with ctx.workprec(bits):
        return solve_julia(DEGREE, rows)


def finite_julia_primitive():
    # Use y=2x-1 on [-1,1]. The factor 1/2 cancels in endpoint normalization.
    half = arb("0.5")
    p = arb_poly(hybrid_coefficients())(arb_poly([half, half]))
    ctx.cap = 166
    reciprocal = 1 / arb_series([a.mid() for a in p.coeffs()])
    return arb_poly([x.mid() for x in reciprocal.coeffs()]).integral()


def kneser_primitive(m, sides, segments, height, bits):
    """Direct comparison solver. Match a real Abel polynomial to a complex
    fixed-point coordinate plus a holomorphic periodic correction on top.
    Also match A(exp(z))=A(z)+1 along the side, with A(0)=0 and A(1)=1.
    """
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
        return arb_poly(a.entries()[: degree + 1])


def inverse_at(p, dp, target, y):
    for _ in range(6):
        y = (y - (p(y).mid() - target) / dp(y).mid()).mid()
    return y


def build(method):
    """Compute the coefficients from scratch, bypassing all caches."""
    old_cap = ctx.cap
    try:
        with ctx.workprec(EVAL_BITS):
            if method == "hybrid":
                p = finite_julia_primitive()
                a, b = p(-1).mid(), p(1).mid()
            elif method == "kneser":
                p = kneser_primitive(56, 23, 120, "0.39", 390)
                a, b = arb(0), arb(1)
            else:
                raise ValueError(method)
            y = inverse_at(p, p.derivative(), ((a + b) / 2).mid(), arb(0))
            ctx.cap = ORDER
            shifted = p(arb_poly([y, 1])).coeffs()
            series = arb_series([arb(0)] + [(x / (b - a)).mid() for x in shifted[1:]])
            inverse = series.reversion()
            field = ((inverse + (1 + y)) / 2).exp()
            return arb_poly([x.mid() for x in field.coeffs()])
    finally:
        ctx.cap = old_cap


@lru_cache(maxsize=2)
def cache_path(method):
    # Invalidate whenever the solver code, parameters or FLINT version changes.
    version = f"{flint.__version__}-{flint.__FLINT_VERSION__}"
    source = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()[:20]
    return CACHE_DIR / f"{method}-{version}-{source}.json"


def persist(path, polynomial):
    # Exact signed binary mantissa/exponent pairs preserve all midpoint bits.
    pairs = [list(map(int, x.man_exp())) for x in polynomial.coeffs()]
    path.parent.mkdir(parents=True, exist_ok=True)
    with NamedTemporaryFile("w", dir=path.parent, delete=False) as stage:
        json.dump(pairs, stage, separators=(",", ":"))
    os.replace(stage.name, path)


@lru_cache(maxsize=2)
def prepare(method):
    path = cache_path(method)
    if path.exists():
        pairs = json.loads(path.read_bytes())
        with ctx.workprec(EVAL_BITS):
            return arb_poly([arb((m, e)) for m, e in pairs])
    polynomial = build(method)
    persist(path, polynomial)
    return polynomial


def at_height(polynomial, text):
    h = Decimal(text)
    if not 0 <= h < 2:
        raise ValueError("Expected a height in [0,2)")
    k = int(h)
    v = polynomial((arb(str(h)) - k - arb("0.5")).mid()).mid()
    return v.exp().mid() if k else v


@lru_cache(maxsize=40960)
def _value(method, text):
    return at_height(prepare(method), text)


def evaluate(heights, method="hybrid"):
    """Evaluate real heights in [0,2). Pass strings to avoid float rounding."""
    with ctx.workprec(EVAL_BITS):
        return [_value(method, text) for text in heights]


def reference(heights, m, height, bits):
    # Direct high-order solve and Newton for EVERY height, no series reversion.
    with ctx.workprec(bits):
        p = kneser_primitive(m, m // 2, 2 * m, height, bits)
        dp = p.derivative()
        out = []
        for text in heights:
            h = Decimal(text)
            t = arb(text) - int(h)
            y = inverse_at(p, dp, t, 2 * t - 1)
            v = ((y + 1) / 2).exp().mid()
            out.append(v.exp().mid() if h >= 1 else v)
        return out


def verify_combination():
    # Separate, higher precision check, excluded from all timings.
    with ctx.workprec(570):
        remainder = hybrid_coefficients(560, 490)
        weights = []
        for j in range(DEGREE, DEGREE - 2 * MODES - 1, -1):
            pj = solve_julia(j)
            weight = (remainder[j] / pj[-1]).mid()
            weights.append(weight)
            for i, c in enumerate(pj):
                remainder[i] = (remainder[i] - weight * c).mid()
        print(
            "Finite Julia degrees",
            DEGREE - 2 * MODES,
            "to",
            DEGREE,
            f"weight L1 {float(sum(map(abs, weights))):.4g}, "
            f"|sum-1| {abs(float(sum(weights) - 1)):.3g}, "
            f"coefficient discrepancy {max(abs(float(x)) for x in remainder):.3g}",
        )


def distance(xs, ys):
    with ctx.workprec(360):
        return max(float(abs(x - y)) for x, y in zip(xs, ys, strict=True))


def rounded(x):
    with localcontext() as c, ctx.workprec(EVAL_BITS):
        c.prec = 82
        return round(Decimal(x.str(75, radius=False)), 50)


def grids(scale):
    grid = [str((Decimal(j) + Decimal("0.1875")) / 1000) for j in range(1000)]
    grid += ["0.5", "0.337", "1.337"]
    second = [str((Decimal(j) + Decimal("0.4375")) / 512) for j in range(1024)]
    # Preserve both original grids as prefixes. Offset the extra points to
    # avoid duplicating inputs and accidentally timing memo hits.
    extra = (scale - 1) * len(grid)
    grid.extend(str((Decimal(j) + Decimal("0.37")) / extra) for j in range(extra))
    extra = (scale - 1) * len(second)
    second.extend(
        str((2 * Decimal(j) + Decimal("0.1234567")) / extra) for j in range(extra)
    )
    return grid, second


def validate(grid, second):
    heights = grid + second
    print(f"Testing {len(set(map(Decimal, heights)))} distinct heights", flush=True)
    verify_combination()
    ref = reference(heights, 91, "0.50", 512)
    check = reference(heights, 94, "0.47", 544)
    print(f"Reference discrepancy {distance(ref, check):.4g}")
    for method in METHODS:
        path = cache_path(method)
        if not path.exists():
            prepare(method)
        prepare.cache_clear()
        if prepare(method).coeffs() != build(method).coeffs():
            raise AssertionError(f"Coefficient round-trip mismatch for {method}")
        print(method, path, path.stat().st_size, "bytes, exact coefficient match")
        v = evaluate(heights, method)
        errors = [
            distance(v[: len(grid)], ref[: len(grid)]),
            distance(v[len(grid) :], ref[len(grid) :]),
        ]
        mismatches = sum(rounded(x) != rounded(y) for x, y in zip(v, ref, strict=True))
        print(
            method,
            f"max absolute errors {errors[0]:.5g} ({len(grid)}) {errors[1]:.5g} ({len(second)})",
            "50-place rounding mismatches",
            mismatches,
            "of",
            len(v),
            flush=True,
        )
    print("  T(0.5) =", rounded(ref[1000]), "T(1.337) =", rounded(ref[1002]))
    return str(rounded(ref[1000]))


def sample(method, grid, second, expected):
    # A bare Python process includes imports, parsing, disk load, formatting
    # and exit. No uv resolver and no inherited in-memory values.
    cmd = [sys.executable, "-B", __file__, "--method", method, "0.5"]
    start = perf_counter()
    output = subprocess.check_output(cmd, text=True)
    cli = perf_counter() - start
    if output.strip() != f"0.5 {expected}":
        raise AssertionError(output)

    with ctx.workprec(EVAL_BITS):
        start = perf_counter()
        at_height(build(method), "0.5")
        fresh = perf_counter() - start

    def measure(heights, *, reload=False, repeat=False):
        if reload:
            prepare.cache_clear()
            cache_path.cache_clear()
        if not repeat:
            _value.cache_clear()
        start = perf_counter()
        values = evaluate(heights, method)
        elapsed = perf_counter() - start
        return elapsed, len(values)

    one = measure(["0.5"], reload=True)[0]
    small = measure(grid[:1003], reload=True)[0]
    large = measure(grid, reload=True)[0] if len(grid) > 1003 else small
    again = measure(grid, repeat=True)[0]
    warm = measure(second)[0]
    return fresh, one, cli, small, large, warm, again


def benchmark(runs, scale):
    grid, second = grids(scale)
    expected = validate(grid, second)
    timings = {name: [] for name in METHODS}
    for i in range(runs):
        for method in METHODS[:: (-1 if i % 2 else 1)]:
            timings[method].append(sample(method, grid, second, expected))
        if (i + 1) % 10 == 0:
            print(f"Completed {i + 1}/{runs} per method", flush=True)
    print(f"Median of {runs} (ms), single CPU thread")
    labels = [
        "From scratch, first",
        "Disk, first",
        "Disk, fresh Python process",
        "Disk, 1003",
        f"Disk, {len(grid)}",
        f"RAM polynomial, {len(second)} new",
        f"RAM answers, {len(grid)} repeats",
    ]
    print(f"{'Workload':32} {'Hybrid':>11} {'Kneser':>11} {'K/H':>9}")
    for i, label in enumerate(labels):
        if i == 4 and scale == 1:
            continue
        p, k = (1000 * median(row[i] for row in timings[m]) for m in METHODS)
        print(f"{label:32} {p:11.4f} {k:11.4f} {k / p:8.3f}x")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--method", choices=METHODS, default="hybrid", help="Solver for height queries"
    )
    parser.add_argument(
        "--runs", type=int, default=7, help="Benchmark repetitions per method"
    )
    parser.add_argument(
        "--scale", type=int, default=1, help="Multiplier for both accuracy grids"
    )
    parser.add_argument("height", nargs="*")
    args = parser.parse_args()
    ctx.threads = 1
    if args.height:
        for height, val in zip(
            args.height, evaluate(args.height, args.method), strict=True
        ):
            print(height, rounded(val))
    else:
        benchmark(args.runs, args.scale)
