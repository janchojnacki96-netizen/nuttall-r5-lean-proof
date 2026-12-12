import Nuttall.DeficitICauchyLensParallelHeight
import Nuttall.DeficitICauchyLensTurnParallelJoin
import Nuttall.DeficitICauchyLensTurnChord

/-! Quantitative terminal distance to the genuine clipped parallel
stop and the physical increasing-height budgets of native graph
arclength. The upper splice remains parametrized by increasing
original ordinate; its near endpoint is the right endpoint. -/

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensPhysicalOrientation

noncomputable section

namespace Nuttall.DeficitI

structure CauchyPhysicalGraphHeightBudget
    (γ : ℝ → ℂ) (g : ℝ → ℝ) (L a b V : ℝ) : Prop where
  speed_pos : 0 < V
  left : γ 0 = graphPoint g a
  right : γ L = graphPoint g b
  band : ∀ s ∈ Icc 0 L, (γ s).im ∈ Icc a b
  onGraph : ∀ s ∈ Icc 0 L, γ s = graphPoint g (γ s).im
  originalChord : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, ‖graphPoint g y-graphPoint g z‖ ≤ V*|y-z|
  fromLeft : ∀ s ∈ Icc 0 L, s ≤ V*((γ s).im-a)
  fromRight : ∀ s ∈ Icc 0 L, L-s ≤ V*(b-(γ s).im)
  between : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t → t-s ≤ V*((γ t).im-(γ s).im)

theorem CauchyRegularCurveData.physicalGraphHeightBudget
    {g : ℝ → ℝ} {v w : ℝ → ℂ} {lo a b hi m M V : ℝ}
    (D : CauchyRegularCurveData (graphPoint g) v w lo a b hi m M V) :
    CauchyPhysicalGraphHeightBudget (cauchyCurveArclengthParam (graphPoint g) v a lo hi)
      g (cauchyCurveArclength v a b) a b V := by
  have hIm (t : ℝ) : (graphPoint g t).im = t := by simp [graphPoint,Complex.mul_im]
  have ha : a ∈ Icc a b := ⟨le_rfl,D.ordered⟩
  have hV : 0 < V := D.speed_pos.trans_le ((D.speed_lower a ha).trans (D.speed_upper a ha))
  refine ⟨hV,D.arclengthParam_endpoints.1,D.arclengthParam_endpoints.2,?_,?_,?_,?_,?_,?_⟩
  · intro s hs
    simpa only [cauchyCurveArclengthParam,hIm] using D.inverse_mem hs
  · intro s hs
    simp only [cauchyCurveArclengthParam,hIm]
  · intro y hy z hz
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (D.curve_deriv t (D.compact_subset ht)).hasDerivWithinAt)
      D.speed_upper (convex_Icc _ _) hz hy
    simpa only [Real.norm_eq_abs] using H
  · intro s hs
    simpa only [cauchyCurveArclengthParam,hIm] using (D.inverse_length_budgets hs).1
  · intro s hs
    simpa only [cauchyCurveArclengthParam,hIm] using (D.inverse_length_budgets hs).2
  · intro s hs t ht hst
    simpa only [cauchyCurveArclengthParam,hIm] using D.arclength_sub_le_inv_sub hs ht hst

theorem CauchyPhysicalGraphHeightBudget.chord
    {γ : ℝ → ℂ} {g : ℝ → ℝ} {L a b V : ℝ}
    (H : CauchyPhysicalGraphHeightBudget γ g L a b V) :
    ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, V⁻¹*|t-s| ≤ ‖γ t-γ s‖ := by
  have forward (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Icc 0 L) (hst : s ≤ t) :
      V⁻¹*|t-s| ≤ ‖γ t-γ s‖ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hst),← div_eq_inv_mul]
    refine ((div_le_iff₀ H.speed_pos).2 ?_ : (t-s)/V ≤ (γ t).im-(γ s).im).trans ?_
    · simpa only [mul_comm] using H.between s hs t ht hst
    · rw [← Complex.sub_im]
      exact Complex.im_le_norm _
  intro s hs t ht
  rcases le_total s t with hst|hts
  · exact forward s hs t ht hst
  · rw [abs_sub_comm,norm_sub_rev]
    exact forward t ht s hs hts

set_option maxHeartbeats 800000 in
theorem PhysicalEndpointInverseCertificate.parallel_actualStop_heightRate
    {q : Scales} {O : ℂ} {F Fc Fc₁ Fc₂ : ℂ → ℂ} {dlo dhi ρ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate O F q.R q.S dlo dhi q.K)
    (tip bank : Bool)
    (C : Chart q O Fc Fc₁ Fc₂ D.Z D.Z₁ (sideSign tip))
    (hρ : 0 < ρ) (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hLower : 2*(q.C₁*ρ) ≤ stop) (hUpper : stop < q.S) :
    let j := endpointLensUpper tip bank
    let m := q.c₁*ρ
    let d := q.C₁*ρ
    let u := d8PhysicalLensTurnD D.Z₁ ρ q.c₁ q.C₁ j
    let L := cauchyCurveArclength u (2*d) stop
    let P := cauchyCurveArclengthParam (fun r => D.Z (lensTransition ρ q.c₁ q.C₁ j r))
      u (2*d) (d/2) q.S
    let Z₀ := D.Z (lensHorizontal m j stop)
    let V := d8LensTurnSpeedCap dlo
    P L = Z₀ ∧ 0 < V ∧
      (∀ s ∈ Icc 0 L, (q.my/V)*(L-s) ≤ (-sideSign tip)*(Z₀.im-(P s).im)) := by
  intro j m d u L P Z₀ V
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have H := D.regular_lensParallel j hρ q.c₁_pos hC hSmall hdlo hdhi hLower hUpper
  have hV : 0 < V := by unfold V d8LensTurnSpeedCap; positivity
  have hm : 0 ≤ m := mul_nonneg q.c₁_pos.le hρ.le
  have hlow : m < 2*(q.C₁*ρ) := by
    have H₁ := mul_le_mul_of_nonneg_right hSmall hρ.le
    have H₂ := mul_pos q.c₁_pos hρ
    change q.c₁*ρ < _
    nlinarith only [H₁,H₂]
  have hHor (r : ℝ) (hr : 2*(q.C₁*ρ) ≤ r) :
      D.Z (lensTransition ρ q.c₁ q.C₁ j r) = D.Z (lensHorizontal m j r) :=
    congrArg D.Z (lensTransition_right_value_D ρ q.c₁ q.C₁ r j hρ q.c₁_pos hC hSmall hr).1
  refine ⟨H.arclengthParam_endpoints.2.trans (hHor stop hLower),hV,?_⟩
  intro s hs
  let i := cauchyCurveArclengthInv u (2*d) (d/2) q.S s
  have hi : i ∈ Icc (2*(q.C₁*ρ)) stop := H.inverse_mem hs
  have hStop : stop ∈ Icc (2*(q.C₁*ρ)) stop := ⟨hLower,le_rfl⟩
  have hL : L-s ≤ V*(stop-i) := (H.inverse_length_budgets hs).2
  have hH : q.my*(stop-i) ≤ (-sideSign tip)*(Z₀.im-(P s).im) := by
    change q.my*(stop-i) ≤ (-sideSign tip)*(Z₀.im-(D.Z (lensTransition ρ q.c₁ q.C₁ j i)).im)
    rw [hHor i hi.1]
    exact d8PhysicalParallelLens_signedHeight_increment C j hm hlow hUpper.le hi hStop hi.2
  calc
    _ ≤ (q.my/V)*(V*(stop-i)) :=
      mul_le_mul_of_nonneg_left hL (div_nonneg q.my_pos.le hV.le)
    _ = q.my*(stop-i) := by field_simp [hV.ne'] <;> ring
    _ ≤ _ := hH

end Nuttall.DeficitI
