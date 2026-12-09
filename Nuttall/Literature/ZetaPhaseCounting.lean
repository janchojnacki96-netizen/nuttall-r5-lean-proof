import Nuttall.MomentXiUpperZeroEnumeration
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Nuttall.Literature

/-- Count actual upper-strip zero tags with strict bounding ordinate.
The real-part cutoff is also strict, as in KLN equation (1.1). -/
noncomputable def riemannZeroCountEastLT
    (e : ℕ ≃ RiemannUpperZeroTag) (σ v : ℝ) : ℕ := by
  classical
  exact ((riemannUpperTagHeightSection e v).filter
    (fun i => σ < (e i).val.1.re ∧ riemannUpperTagHeight (e i)<v)).card

/-- Bellotti and Wong, with an appendix by Fiori,
*Improved estimates for the argument and zero-counting function of
the Riemann zeta-function*, https://doi.org/10.1090/mcom/4133.
The constants are from the published result. The count is inclusive
in height and includes multiplicities. There is no 7/8 term here. -/
axiom bellottiWong_zeroCounting
    (e : ℕ ≃ RiemannUpperZeroTag) {v : ℝ} (hv : Real.exp 1≤v) :
    |((riemannUpperTagHeightSection e v).card:ℝ) -
        v/(2*Real.pi)*Real.log (v/(2*Real.pi*Real.exp 1))| ≤
      0.10076*Real.log v + 0.24460*Real.log (Real.log v) + 8.08344

/-- Kadiri, Lumley and Ng, *Explicit zero density for the Riemann
zeta function*, https://doi.org/10.1016/j.jmaa.2018.04.071,
equation (4.71), Table 1, σ₀=0.85 and k=1. The published coefficients
8.975 and 3.588 are rounded upwards here. The height range is narrowed. -/
axiom kadiriLumleyNg_zeroDensity085
    (e : ℕ ≃ RiemannUpperZeroTag) {v : ℝ} (hv : 3000000000000≤v) :
    (riemannZeroCountEastLT e 0.85 v:ℝ) ≤
      8.98*(Real.log v)^((33:ℝ)/10)*v^((2:ℝ)/5)+3.59*(Real.log v)^2

/-- The same result for σ₀=0.90 and k=1. The two coefficients
11.499 and 3.186 are rounded upwards. -/
axiom kadiriLumleyNg_zeroDensity090
    (e : ℕ ≃ RiemannUpperZeroTag) {v : ℝ} (hv : 3000000000000≤v) :
    (riemannZeroCountEastLT e 0.90 v:ℝ) ≤
      11.50*(Real.log v)^((16:ℝ)/5)*v^((4:ℝ)/15)+3.19*(Real.log v)^2

end Nuttall.Literature
