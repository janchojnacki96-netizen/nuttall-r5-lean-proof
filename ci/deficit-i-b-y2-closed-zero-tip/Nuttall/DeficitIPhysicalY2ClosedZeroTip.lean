import Nuttall.DeficitIPhysicalY2TipChartInputs
import Nuttall.DeficitIPhysicalY2TipBound

/-! Actual selected D5 cut, with the true upper/lower vertical join. The
only off-chart assumptions are Mellin clearance and the same literal
L¹ density (available from the zeroth global moment for positive p). -/
namespace Nuttall.DeficitI

open Complex Metric Set MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds
noncomputable section

theorem physicalY2_closedZero_bounded_at_tip
    {C E X d : ℝ} (hE : 0 ≤ E) (hX : RightAnchor C E X)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E)
    (P : Polynomial ℂ) (q : ℕ) (τ : ℝ) (hd : 0 < d) (hClear : 1 < d*(p 0))
    (ε : Bool) :
    let a := p 0
    let b := p 1
    let χ := closedZeroCoordinate a b (p 2) (p 3) (p 4) (p 5) (p 6) X
    let o := cartPoint a (if ε then b else -b)
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity a b χ (deriv χ) P (scaledMellinWeight q τ d)
    let k : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹
    Integrable g → ∃ R > 0, ∃ A : ℝ, ∀ w ∈ ball o R, w ∉ range γ →
      ‖k * (∫ y, g y / (γ y-w))‖ ≤ A := by
  intro a b χ o γ g k hg
  obtain ⟨hb,hχ,hends,hder,M,hM,hcap,hInt⟩ := physicalY2_closedZero_tangent_bounds hE hX hp
  have ha : 1/d < a := (div_lt_iff₀ hd).2 (by simpa [a,mul_comm] using hClear)
  let r := (a-1/d)/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hroom : 1/d < a-r := by dsimp [r]; linarith
  have hm := mul_lt_mul_of_pos_left hroom hd
  have hOne : d*(1/d) = 1 := by field_simp [hd.ne']
  rw [hOne] at hm
  obtain ⟨s,hs,hsb,hBall⟩ := physicalY2_small_closed_height_interval hb hr hχ hends ε
  have hCore (y : ℝ) (hy : y ∈ Icc (-b) b) : cartPoint (χ y) y = γ y := by
    rcases lt_or_eq_of_le hy.1 with hL | he
    · rcases lt_or_eq_of_le hy.2 with hR | he
      · simp [γ,physicalMomentPoint,show y ∈ Ioo (-b) b from ⟨hL,hR⟩]
      · subst y
        simp [γ,physicalMomentPoint]
        exact congrArg (fun x => cartPoint x b) hends.2
    · subst y
      simp [γ,physicalMomentPoint]
      exact congrArg (fun x => cartPoint x (-b)) hends.1
  have hRay (y : ℝ) (hy : y ≤ -b ∨ b ≤ y) : cartPoint a y = γ y := by
    have hn : y ∉ Ioo (-b) b := fun h => hy.elim
      (fun h₁ => (not_lt_of_ge h₁) h.1) (fun h₂ => (not_lt_of_ge h₂) h.2)
    simp [γ,physicalMomentPoint,hn]
  have hC : Continuous (fun _ : ℝ => a) := continuous_const
  have hD (y : ℝ) : HasDerivAt (fun _ : ℝ => a) 0 y := hasDerivAt_const y a
  have hI (u v : ℝ) : IntervalIntegrable (fun y : ℝ => (0:ℂ)+I) volume u v :=
    intervalIntegrable_const
  have hN : ‖(0:ℂ)+I‖ ≤ M := by simpa using hM
  refine ⟨min r (s/2),lt_min hr (by positivity),?_⟩
  apply physicalY2_bounded_near_joined_tip P q τ ε hs hsb hr hd hm hχ hends hg (M₁ := M) (M₂ := M)
  cases ε
  · change ∀ y ∈ Icc (-b-s) (-b+s), γ y ∈ ball (cartPoint a (-b)) r at hBall
    change ContinuousOn (fun _ : ℝ => a) (Icc (-b-s) (-b)) ∧
      ContinuousOn χ (Icc (-b) (-b+s)) ∧
      (∀ y ∈ Ioo (-b-s) (-b), HasDerivAt (fun _ : ℝ => a) 0 y) ∧
      (∀ y ∈ Ioo (-b) (-b+s), HasDerivAt χ (deriv χ y) y) ∧
      IntervalIntegrable (fun y : ℝ => (0:ℂ)+I) volume (-b-s) (-b) ∧
      IntervalIntegrable (fun y => ((deriv χ y : ℝ) : ℂ)+I) volume (-b) (-b+s) ∧
      (∀ _ ∈ Icc (-b-s) (-b), ‖(0:ℂ)+I‖ ≤ M) ∧
      (∀ y ∈ Icc (-b) (-b+s), ‖((deriv χ y : ℝ) : ℂ)+I‖ ≤ M) ∧ _ ∧ _
    have hu : -b+s ≤ b := by linarith
    refine ⟨hC.continuousOn,hχ.mono (fun _ h => ⟨h.1,h.2.trans hu⟩),fun y _ => hD y,
      fun y h => hder y ⟨h.1,h.2.trans_le hu⟩,hI _ _,hInt _ _ le_rfl (by linarith) hu,
      fun _ _ => hN,fun y h => hcap y ⟨h.1,h.2.trans hu⟩,?_,?_⟩
    · intro y hy
      change y ∈ Icc (-b-s) (-b) at hy
      change cartPoint a y ∈ ball (cartPoint a (-b)) r
      rw [hRay y (Or.inl hy.2)]
      exact hBall y ⟨hy.1,by linarith [hy.2]⟩
    · intro y hy
      change y ∈ Icc (-b) (-b+s) at hy
      change cartPoint (χ y) y ∈ ball (cartPoint a (-b)) r
      rw [hCore y ⟨hy.1,hy.2.trans hu⟩]
      exact hBall y ⟨by linarith [hy.1],hy.2⟩
  · change ∀ y ∈ Icc (b-s) (b+s), γ y ∈ ball (cartPoint a b) r at hBall
    change ContinuousOn χ (Icc (b-s) b) ∧
      ContinuousOn (fun _ : ℝ => a) (Icc b (b+s)) ∧
      (∀ y ∈ Ioo (b-s) b, HasDerivAt χ (deriv χ y) y) ∧
      (∀ y ∈ Ioo b (b+s), HasDerivAt (fun _ : ℝ => a) 0 y) ∧
      IntervalIntegrable (fun y => ((deriv χ y : ℝ) : ℂ)+I) volume (b-s) b ∧
      IntervalIntegrable (fun y : ℝ => (0:ℂ)+I) volume b (b+s) ∧
      (∀ y ∈ Icc (b-s) b, ‖((deriv χ y : ℝ) : ℂ)+I‖ ≤ M) ∧
      (∀ _ ∈ Icc b (b+s), ‖(0:ℂ)+I‖ ≤ M) ∧ _ ∧ _
    have hl : -b ≤ b-s := by linarith
    refine ⟨hχ.mono (fun _ h => ⟨hl.trans h.1,h.2⟩),hC.continuousOn,
      fun y h => hder y ⟨hl.trans_lt h.1,h.2⟩,fun y _ => hD y,
      hInt _ _ hl (by linarith) le_rfl,hI _ _,fun y h => hcap y ⟨hl.trans h.1,h.2⟩,
      fun _ _ => hN,?_,?_⟩
    · intro y hy
      change y ∈ Icc (b-s) b at hy
      change cartPoint (χ y) y ∈ ball (cartPoint a b) r
      rw [hCore y ⟨hl.trans hy.1,hy.2⟩]
      exact hBall y ⟨hy.1,by linarith [hy.2]⟩
    · intro y hy
      change y ∈ Icc b (b+s) at hy
      change cartPoint a y ∈ ball (cartPoint a b) r
      rw [hRay y (Or.inr hy.1)]
      exact hBall y ⟨by linarith [hy.1],hy.2⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalY2_closedZero_bounded_at_tip
