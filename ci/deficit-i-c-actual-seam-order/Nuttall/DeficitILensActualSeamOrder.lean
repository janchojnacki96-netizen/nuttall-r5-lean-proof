import Nuttall.DeficitILensCommonCollar
import Mathlib.Tactic

/-! Canonical seam order for the two endpoint charts. Both
selected seam heights come from the same actual collar band. -/
namespace Nuttall.DeficitI.LensCommonCollar

open Complex Set Metric

noncomputable section

set_option autoImplicit false

/-- Each actual axis height is strictly closer in height than the full inverse radius's vertical bound. -/
theorem Chart.axisHeight_lt_full_depth
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ y : ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ) (hy : y∈axisHeights q Z) :
    |y-A.im| < q.V*q.S := by
  obtain ⟨t,ht,rfl⟩ := hy
  have ht₀ : 0≤t := q.t₀_pos.le.trans ht.1
  have htS : t<q.S := ht.2.trans_lt q.t₁_lt_S
  have hp : -(t:ℂ)∈closedBall (0:ℂ) q.S := by
    simpa only [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht₀] using htS.le
  have H := D.distortion 0 (mem_closedBall_self (ht₀.trans htS.le)) _ hp
  rw [D.zero,sub_zero,norm_neg,Complex.norm_of_nonneg ht₀] at H
  have hI := (Complex.abs_im_le_norm (Z (-(t:ℂ))-A)).trans H
  rw [Complex.sub_im] at hI
  exact hI.trans_lt (mul_lt_mul_of_pos_left htS q.V_pos)

/-- For the actual opposite endpoint heights, the axis band
stays strictly within its respective half-plane. In particular
*any* two attained seams in these fixed bands are correctly
ordered for the explicit lower→upper walk. -/
theorem actual_two_axis_seams_order
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ Z Z₁ FL FL₁ FL₂ W W₁ : ℂ→ℂ}
    {b yL yU : ℝ}
    (DU : Chart q A FU FU₁ FU₂ Z Z₁ 1)
    (DL : Chart q B FL FL₁ FL₂ W W₁ (-1))
    (hA : A.im=b) (hB : B.im= -b) (hDepth : q.V*q.S≤b)
    (hyL : yL∈axisHeights q W) (hyU : yU∈axisHeights q Z) :
    yL<0 ∧ 0<yU ∧ yL<yU := by
  have hL := (DL.axisHeight_lt_full_depth hyL).trans_le hDepth
  have hU := (DU.axisHeight_lt_full_depth hyU).trans_le hDepth
  rw [hB] at hL
  rw [hA] at hU
  have hL₀ : yL<0 := by linarith only [(abs_lt.mp hL).2]
  have hU₀ : 0<yU := by linarith only [(abs_lt.mp hU).1]
  exact ⟨hL₀,hU₀,hL₀.trans hU₀⟩

end

#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.axisHeight_lt_full_depth
#print axioms Nuttall.DeficitI.LensCommonCollar.actual_two_axis_seams_order

end Nuttall.DeficitI.LensCommonCollar
