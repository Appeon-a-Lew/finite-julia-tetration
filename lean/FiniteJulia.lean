import FiniteJulia.Angular.AngularRate
import FiniteJulia.Coefficients.FiniteBoundary
import FiniteJulia.Constants.Exponents
import FiniteJulia.Constants.HigherFixedPoints
import FiniteJulia.Estimates.InitialTheorem
import FiniteJulia.Estimates.L2Estimate
import FiniteJulia.Estimates.LogTail
import FiniteJulia.Estimates.TailCriterion
import FiniteJulia.Germs.FixedDiskGrowth
import FiniteJulia.Germs.JuliaCover
import FiniteJulia.Growth.BlockEnergy
import FiniteJulia.Growth.CirclePeaks
import FiniteJulia.Growth.CriticalCoefficients
import FiniteJulia.Preprint.Geometry
import FiniteJulia.Preprint.Tetration
import FiniteJulia.Systems.AdjacentMinors
import FiniteJulia.Systems.InverseBounds
import FiniteJulia.Winding.StripExponent
import FiniteJulia.OpenQuestions

/-!
# Kneser's Tetration from Finite Julia Systems

The entry points are FiniteJulia.Interval for convergence of the polynomials,
FiniteJulia.Preprint.Tetration for the real reconstruction and
FiniteJulia.Divergence for the obstruction to convergence on the full disk.
The optional Arithmetic library is independent of these results.
-/
