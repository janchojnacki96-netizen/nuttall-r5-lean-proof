import Nuttall.DeficitIMellinPhysicalWeightIdentity
import Nuttall.DeficitISzegoPhysicalTube
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Analytic.Polynomial

/-! The actual (unapproximated) D1 source density is analytic on the
right physical domain. This is the F used in the finite vertical
residue, not a model density. -/
namespace Nuttall.DeficitI
open Complex Filter Set
open Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.SzegoPhysicalTube
open scoped Topology
noncomputable section

theorem physicalMellinPolynomial_analytic_right
    {q : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ))
    (P : Polynomial ℂ) :
    let X := Real.pi*Real.exp (4*τ)
    let eps := (mellinW q X hq hX)⁻¹
    let d := 4*(q:ℝ)*eps
    AnalyticOnNhd ℂ (fun z => P.eval z * scaledMellinWeight q τ d z)
      (physicalWeightLogDomain d) := by
  intro X eps d w hw
  have heps : 0 < eps := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < d := mul_pos (mul_pos (by norm_num) hqR) heps
  have ho : IsOpen (physicalWeightLogDomain d) :=
    isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)
  have hlog : AnalyticAt ℂ Complex.log w := by
    apply analyticAt_clog
    apply Complex.mem_slitPlane_iff.mpr
    left
    change 128 < d*w.re at hw
    by_contra! H
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le H]
  have hV : AnalyticAt ℂ (physicalMellinPotential eps) w := by
    unfold physicalMellinPotential
    fun_prop
  have hl := weightLog_analyticOnNhd_physical_domain hd w hw
  have hA : AnalyticAt ℂ (fun z => P.eval z*
      Complex.exp (weightLog d z-(q:ℂ)*physicalMellinPotential eps z)) w := by
    have hP : AnalyticAt ℂ (fun z => P.eval z) w :=
      (AnalyticOnNhd.eval_polynomial (𝕜:=ℂ) P) w (Set.mem_univ w)
    exact hP.mul (hl.sub (analyticAt_const.mul hV)).cexp
  apply hA.congr
  filter_upwards [ho.mem_nhds hw] with z hz
  change 128 < d*z.re at hz
  rw [scaledMellinWeight_eq_physical_exp hq τ hX hz.le]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalMellinPolynomial_analytic_right
