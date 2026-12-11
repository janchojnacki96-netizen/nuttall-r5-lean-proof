import Nuttall.DeficitIActualKExponentialGauge
import Nuttall.DeficitIMellinPhysicalWeightIdentity
import Nuttall.DeficitILowerEndpointGraph

namespace Nuttall.DeficitI
open Complex Set PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph Nuttall.DeficitI.OuterLog
noncomputable section

/-- Exact elementary identities of the two sheets of the same
physical saddle. Neither sheet is selected using a logarithm. -/
theorem actual_two_rootSheet_products
    {a b u h : ℝ} {w T : ℂ} (hu : 0<u) (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hT : T^2=(w-(a:ℂ))^2+(b:ℂ)^2) :
    let v₁ := rootSheet a u w T
    let v₂ := rootSheet a u w (-T)
    v₁*v₂= -(h:ℂ)/(u:ℂ) ∧ (1-v₁)*(1-v₂)=w/(u:ℂ) ∧
      (u:ℂ)*(v₁+v₂)=(a:ℂ)-w := by
  intro v₁ v₂
  have huC : (u:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have haC : (a:ℂ)=(u:ℂ)-(h:ℂ) := by exact_mod_cast ha
  have hbC : (b:ℂ)^2=4*(u:ℂ)*(h:ℂ) := by exact_mod_cast hb₂
  have hP : v₁*v₂= -(h:ℂ)/(u:ℂ) := by
    dsimp only [v₁,v₂,rootSheet]
    field_simp [huC]
    linear_combination -hT-hbC
  have hS : (u:ℂ)*(v₁+v₂)=(a:ℂ)-w := by
    dsimp only [v₁,v₂,rootSheet]
    field_simp [huC]
    ring
  refine ⟨hP,?_,hS⟩
  apply (eq_div_iff huC).mpr
  calc
    (1-v₁)*(1-v₂)*(u:ℂ) = (u:ℂ)-(u:ℂ)*(v₁+v₂)+(v₁*v₂)*(u:ℂ) := by ring
    _ = w := by
      rw [hS,hP,div_mul_cancel₀ _ huC,haC]
      ring

/-- The literal full Mellin weight, not an asymptotic replacement,
converts the two physical root gauges on regular K to f exactly.
The choice of T versus -T is immaterial. -/
theorem actual_K_scaledMellin_core_coefficient
    {q p : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ))
    {a b u h R lam : ℝ} {w T : ℂ}
    (hu : 0 < u) (hh : 0 < h) (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hT : T^2=(w-(a:ℂ))^2+(b:ℂ)^2)
    (hDegree : (q:ℝ)*lam=(p:ℝ)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let G₁ := localG u h R lam ε w (rootSheet a u w T)
    let G₂ := localG u h R lam ε w (rootSheet a u w (-T))
    2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    128 ≤ d*w.re →
    scaledMellinWeight q τ d w * Complex.exp ((q:ℂ)*(G₁+G₂-ell)) =
      Complex.exp (weightLog d w) := by
  intro ε d ell G₁ G₂ hR hClear
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have hd : 0 < d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hw : 0 < w.re := by
    by_contra! H
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le H]
  obtain ⟨hv,hprod,hsum⟩ := actual_two_rootSheet_products hu ha hb₂ hT
  have hg : Complex.exp ((q:ℂ)*(G₁+G₂-ell)) =
      Complex.exp ((q:ℂ)*physicalMellinPotential ε w) :=
    actual_K_two_sheet_exp_gauge hu hh hw hDegree hv hprod hsum hR
  rw [scaledMellinWeight_eq_physical_exp hq τ hX hClear,hg,← Complex.exp_add,sub_add_cancel]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_two_rootSheet_products
#print axioms Nuttall.DeficitI.actual_K_scaledMellin_core_coefficient
