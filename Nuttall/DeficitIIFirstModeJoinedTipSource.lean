import Nuttall.DeficitIPhysicalY2OffContour
import Nuttall.DeficitIPhysicalY2LocalJoined
import Nuttall.DeficitIIFirstModeD10
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Polynomial
import Nuttall.DeficitICauchyCommonTipChart
import Nuttall.DeficitIPhysicalY2TipChartInputs

/-! The joined-source Cauchy estimate of Part I applies to the actual zeta-free numerator, analytic on the nonreal tip balls. -/
namespace Nuttall.DeficitII

open Complex Metric Set MeasureTheory
open Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
noncomputable section

private theorem firstModeY2_bounded_near_joined_tip
    {a b s r d : ℝ} {χ χ' : ℝ → ℝ} (P : Polynomial ℂ) (q : ℕ) (η₀ : ℝ)
    (ε : Bool) (hs : 0 < s) (hsb : s < b) (hr : 0 < r)
    (hd : 0 < d) (hNonreal : r < b)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hends : χ (-b) = a ∧ χ b = a)
    (hg : Integrable (physicalMomentDensity a b χ χ' P (firstModeWeight q d η₀)))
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
    let g := physicalMomentDensity a b χ χ' P (firstModeWeight q d η₀)
    let k : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹
    ∃ A : ℝ, ∀ w ∈ ball o (min r (s/2)), w ∉ range γ →
      ‖k * (∫ y, g y / (γ y-w))‖ ≤ A := by
  intro c o γ g k
  let X := if ε then χ else fun _ : ℝ => a
  let Y := if ε then (fun _ : ℝ => a) else χ
  let J := if ε then χ' else fun _ : ℝ => 0
  let K := if ε then (fun _ : ℝ => 0) else χ'
  let F := fun z => P.eval z * firstModeWeight q d η₀ z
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
  have hFa : AnalyticOnNhd ℂ F (closedBall o r) := by
    intro z hz
    have hz' : |z.im-c| ≤ r := by
      have hh := Complex.abs_im_le_norm (z-o)
      rw [Complex.sub_im,show o.im=c from cartPoint_im a c] at hh
      exact hh.trans (by simpa only [mem_closedBall,dist_eq_norm] using hz)
    have hNZ : z.im ≠ 0 := by
      intro h0
      rw [h0,zero_sub,abs_neg] at hz'
      have hc : |c|=b := by
        cases ε <;> simp [c,abs_of_pos (hs.trans hsb)]
      rw [hc] at hz'
      exact (not_le_of_gt hNonreal) hz'
    exact ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P) z (mem_univ z)).mul ((firstModeWeight_analyticOnNhd_slitPlane hd q η₀) z
      (Complex.mem_slitPlane_iff.mpr (Or.inr hNZ)))
  have hFc : ContinuousOn F (closedBall o r) :=
    fun z hz => (hFa z hz).continuousAt.continuousWithinAt
  have hDc : ContinuousOn (deriv F) (closedBall o r) :=
    fun z hz => (hFa z hz).deriv.continuousAt.continuousWithinAt
  obtain ⟨G,hG⟩ := (isCompact_closedBall o r).exists_bound_of_continuousOn hFc
  obtain ⟨D,hD⟩ := (isCompact_closedBall o r).exists_bound_of_continuousOn hDc
  have hFD (z : ℂ) (hz : z∈closedBall o r) : ‖F z‖≤G ∧ ‖deriv F z‖≤D :=
    ⟨hG z hz,hD z hz⟩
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

/-- Literal joined-source bound for an arbitrary signed physical
graph. The tangent input concerns only the actual geometry and is not
a bound for any of the transformed rows. -/
theorem firstModeY2_bounded_at_actual_signed_tip
    {a b d : ℝ} {χ : ℝ → ℝ}
    (P : Polynomial ℂ) (q : ℕ) (η₀ : ℝ) (hd : 0 < d) (ε : Bool)
    (hb : 0 < b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b)=a ∧ χ b=a)
    (hder : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    {M : ℝ} (hM : 1 ≤ M)
    (hcap : ∀ y ∈ Icc (-b) b, ‖((deriv χ y : ℝ) : ℂ)+I‖ ≤ M)
    (hInt : ∀ u v : ℝ, -b ≤ u → u ≤ v → v ≤ b →
      IntervalIntegrable (fun y => ((deriv χ y : ℝ) : ℂ)+I) volume u v) :
    let o := cartPoint a (if ε then b else -b)
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity a b χ (deriv χ) P (firstModeWeight q d η₀)
    let k : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹
    Integrable g → ∃ R > 0, ∃ A : ℝ, ∀ w ∈ ball o R, w ∉ range γ →
      ‖k * (∫ y, g y / (γ y-w))‖ ≤ A := by
  intro o γ g k hg
  let r := b/2
  have hr : 0<r := div_pos hb (by norm_num)
  have hm : r<b := by dsimp [r]; linarith only [hb]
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
  apply firstModeY2_bounded_near_joined_tip P q η₀ ε hs hsb hr hd hm hχ hends hg (M₁ := M) (M₂ := M)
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



/-- A fixed radius and bound for the actual first-mode Cauchy component at either genuine joined endpoint. No bound of the transformed Airy row is assumed. -/
theorem firstModeY2_closedZero_bounded_at_tip
    {C E X d : ℝ} (hE : 0 ≤ E) (hX : RightAnchor C E X)
    {p : PhaseParameterVector} (hp : p ∈ saddleParamDomain C E)
    (P : Polynomial ℂ) (q : ℕ) (η₀ : ℝ) (hd : 0 < d)
    (ε : Bool) :
    let a := p 0
    let b := p 1
    let χ := closedZeroCoordinate a b (p 2) (p 3) (p 4) (p 5) (p 6) X
    let o := cartPoint a (if ε then b else -b)
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity a b χ (deriv χ) P (firstModeWeight q d η₀)
    let k : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹
    Integrable g → ∃ R > 0, ∃ A : ℝ, ∀ w ∈ ball o R, w ∉ range γ →
      ‖k * (∫ y, g y / (γ y-w))‖ ≤ A := by
  intro a b χ o γ g k hg
  obtain ⟨hb,hχ,hends,hder,M,hM,hcap,hInt⟩ := physicalY2_closedZero_tangent_bounds hE hX hp
  exact firstModeY2_bounded_at_actual_signed_tip P q η₀ hd ε hb hχ hends hder hM hcap hInt hg

end
end Nuttall.DeficitII

