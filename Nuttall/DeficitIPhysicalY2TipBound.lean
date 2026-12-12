import Nuttall.DeficitIPhysicalY2OffContour
import Nuttall.DeficitIPhysicalY2LocalJoined
import Nuttall.DeficitIPhysicalY2NumeratorBall
import Nuttall.DeficitICauchyCommonTipChart

/-! The normalized physical homogeneous Cauchy row is uniformly bounded
at a joined cut tip. The fixed chart is chosen independently of the
target w; its off-contour clearance can degenerate as w tends to a bank. -/
namespace Nuttall.DeficitI

open Complex Metric Set MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
noncomputable section

theorem physicalY2_bounded_near_joined_tip
    {a b s r d : ℝ} {χ χ' : ℝ → ℝ} (P : Polynomial ℂ) (q : ℕ) (τ : ℝ)
    (ε : Bool) (hs : 0 < s) (hsb : s < b) (hr : 0 < r)
    (hd : 0 < d) (hMellin : 1 < d * (a-r))
    (hχ : ContinuousOn χ (Icc (-b) b)) (hends : χ (-b) = a ∧ χ b = a)
    (hg : Integrable (physicalMomentDensity a b χ χ' P (scaledMellinWeight q τ d)))
    {M₁ M₂ : ℝ}
    (hChart :
      let c := if ε then b else -b
      let o := cartPoint a c
      let X := if ε then χ else fun _ : ℝ => a
      let Y := if ε then (fun _ : ℝ => a) else χ
      let J := if ε then χ' else fun _ : ℝ => 0
      let K := if ε then (fun _ : ℝ => 0) else χ'
      ContinuousOn X (Icc (c-s) c) ∧ ContinuousOn Y (Icc c (c+s)) ∧
      (∀ y ∈ Ioo (c-s) c, HasDerivAt X (J y) y) ∧
      (∀ y ∈ Ioo c (c+s), HasDerivAt Y (K y) y) ∧
      IntervalIntegrable (fun y => (J y:ℂ)+I) volume (c-s) c ∧
      IntervalIntegrable (fun y => (K y:ℂ)+I) volume c (c+s) ∧
      (∀ y ∈ Icc (c-s) c, ‖(J y:ℂ)+I‖ ≤ M₁) ∧
      (∀ y ∈ Icc c (c+s), ‖(K y:ℂ)+I‖ ≤ M₂) ∧
      (∀ y ∈ Icc (c-s) c, cartPoint (X y) y ∈ ball o r) ∧
      (∀ y ∈ Icc c (c+s), cartPoint (Y y) y ∈ ball o r)) :
    let c := if ε then b else -b
    let o := cartPoint a c
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity a b χ χ' P (scaledMellinWeight q τ d)
    let k : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹
    ∃ A : ℝ, ∀ w ∈ ball o (min r (s/2)), w ∉ range γ →
      ‖k * (∫ y, g y / (γ y-w))‖ ≤ A := by
  intro c o γ g k
  let X := if ε then χ else fun _ : ℝ => a
  let Y := if ε then (fun _ : ℝ => a) else χ
  let J := if ε then χ' else fun _ : ℝ => 0
  let K := if ε then (fun _ : ℝ => 0) else χ'
  let F := fun z => P.eval z * scaledMellinWeight q τ d z
  obtain ⟨hX,hY,hDX,hDY,hJ,hK,hM₁,hM₂,hXB,hYB⟩ := hChart
  have hjoin : X c = Y c := by cases ε <;> simp [X,Y,c,hends.1,hends.2]
  have hXL (y : ℝ) (hy : y ∈ Icc (c-s) c) : cartPoint (X y) y = γ y := by
    rcases hy with ⟨hlo,hhi⟩
    cases ε
    · have ho : y ∉ Ioo (-b) b := fun h => (not_lt_of_ge (by simpa [c] using hhi)) h.1
      simp [X,γ,physicalMomentPoint,ho]
    · have hlo' : -b < y := by change b-s ≤ y at hlo; linarith
      have hhi' : y ≤ b := by simpa [c] using hhi
      rcases lt_or_eq_of_le hhi' with hlt | rfl
      · simp [X,γ,physicalMomentPoint,show y ∈ Ioo (-b) b from ⟨hlo',hlt⟩]
      · simp [X,γ,physicalMomentPoint,hends.2]
  have hYR (y : ℝ) (hy : y ∈ Icc c (c+s)) : cartPoint (Y y) y = γ y := by
    rcases hy with ⟨hlo,hhi⟩
    cases ε
    · have hhi' : y < b := by change y ≤ -b+s at hhi; linarith
      have hlo' : -b ≤ y := by simpa [c] using hlo
      rcases lt_or_eq_of_le hlo' with hlt | he
      · simp [Y,γ,physicalMomentPoint,show y ∈ Ioo (-b) b from ⟨hlt,hhi'⟩]
      · subst y
        simp [Y,γ,physicalMomentPoint,hends.1]
    · have ho : y ∉ Ioo (-b) b := fun h => (not_lt_of_ge (by simpa [c] using hlo)) h.2
      simp [Y,γ,physicalMomentPoint,ho]
  obtain ⟨hFa,G,D,_,_,hFD⟩ := physicalY2_numerator_bound_closedBall P q τ hd hr
    (o := o) (by simpa only [o,cartPoint_re] using hMellin)
  let Λ := max |Real.log (s/2)| |Real.log (2*r)|+Real.pi
  let A₀ := (M₁*D)*s+(M₂*D)*s+G*(Λ+Λ)
  refine ⟨(2*Real.pi)⁻¹ * A₀ + ((2/s)/(2*Real.pi)) * (∫ y, ‖g y‖), ?_⟩
  intro w hw hOff
  have hwr : w ∈ ball o r := (ball_subset_ball (min_le_left _ _)) hw
  have hwh : |w.im-c| ≤ s/2 := by
    have hh := Complex.abs_im_le_norm (w-o)
    rw [Complex.sub_im,show o.im = c from cartPoint_im a c] at hh
    have hdist : dist w o < s/2 :=
      mem_ball.mp ((ball_subset_ball (min_le_right r (s/2))) hw)
    exact hh.trans (by simpa only [dist_eq_norm] using hdist.le)
  have hhh := abs_le.mp hwh
  have hf := physicalY2_integrable_off_contour (by linarith : 0 < b) hχ hends hg hOff
  obtain ⟨hSum,hTail⟩ := physicalY2_split_at_tip_height ε hs hwh hg hf
  have hLocal := physicalY2_local_joined_integrals ε hs hsb hf
  have hEx : w ∉ (fun y => cartPoint (X y) y) '' Icc (c-s) c ∪
      (fun y => cartPoint (Y y) y) '' Icc c (c+s) := by
    intro h
    apply hOff
    rcases h with ⟨y,hy,he⟩ | ⟨y,hy,he⟩
    · exact ⟨y,(hXL y hy).symm.trans he⟩
    · exact ⟨y,(hYR y hy).symm.trans he⟩
  have hMain := commonTip_weighted_graph_row_bound_of_chart
    (a := c-s) (c := c) (b := c+s) (η := s/2) (o := o) (F := F)
    (by linarith) (by linarith) hjoin (by positivity)
    (by linarith [hhh.1]) (by linarith [hhh.2]) hwr
    hX hY hDX hDY hJ hK hM₁ hM₂ hXB hYB hEx
    (fun z hz => (hFa z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => (hFD z (ball_subset_closedBall hz)).2)
    (hFD w (ball_subset_closedBall hwr)).1
  have hB : ‖∫ y in Ioc (c-s) (c+s), g y / (γ y-w)‖ ≤ A₀ := by
    rw [hLocal]
    convert hMain using 1 <;> dsimp [A₀,Λ] <;> ring
  have hk : ‖k‖ = (2*Real.pi)⁻¹ := by
    simp [k,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have hMass : (∫ y in (Ioc (c-s) (c+s))ᶜ, ‖g y‖) ≤ ∫ y, ‖g y‖ :=
    integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) hg.norm
  rw [hSum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,hk]
    exact mul_le_mul_of_nonneg_left hB (by positivity)
  · exact hTail.trans (mul_le_mul_of_nonneg_left hMass (by positivity))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalY2_bounded_near_joined_tip
