import Nuttall.DeficitICauchyActualFixedStopPhysicalPointReceipts
import Nuttall.DeficitICauchyActualFixedWindowCentralHeights

/-! The actual stopped D8 middle window lies in the quantitative
interior band required by the checked matrix constructor. This is
the only use of inward axis depth here: the same q.t₀ and the same
lower/upper inverse charts, not independently chosen heights. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set
open LensCommonCollar

set_option autoImplicit false

theorem d8ActualFixedWindow_axis_anchors_and_middle_band
    {q : Scales} {A B : ℂ} {FU FU₁ FU₂ Z Z₁ FL FL₁ FL₂ W W₁ : ℂ → ℂ}
    {b : ℝ}
    (DU : Chart q A FU FU₁ FU₂ Z Z₁ 1)
    (DL : Chart q B FL FL₁ FL₂ W W₁ (-1))
    (hA : A.im = b) (hB : B.im = -b) :
    let w : ℝ := d8AxisFixedWidth q;
    let yL : ℝ := (W (-(q.t₀ : ℂ))).im;
    let yU : ℝ := ((d8ConjugateChartFn Z) (-(q.t₀ : ℂ))).im;
    ((-b ≤ yL) ∧ ((Z (-(q.t₀ : ℂ))).im ≤ b) ∧
      (Icc (yL+w) (-(yU+w)) ⊆ Icc (-b+q.my*q.t₀) (b-q.my*q.t₀))) := by
  intro w yL yU
  have ht : q.t₀ ∈ Icc (0:ℝ) q.S :=
    ⟨q.t₀_pos.le, (q.t₀_lt_t₁.trans q.t₁_lt_S).le⟩
  have hLow := DL.axisHeight_inward_from_tip ht
  have hUp := DU.axisHeight_inward_from_tip ht
  simp only [neg_neg, one_mul, hB] at hLow
  simp only [neg_one_mul, hA] at hUp
  have hDepth : 0 ≤ q.my*q.t₀ := mul_nonneg q.my_pos.le q.t₀_pos.le
  have hLower : -b+q.my*q.t₀ ≤ yL := by
    change -b+q.my*q.t₀ ≤ (W (-(q.t₀ : ℂ))).im
    linarith only [hLow]
  have hUpper : (Z (-(q.t₀ : ℂ))).im ≤ b-q.my*q.t₀ := by
    linarith only [hUp]
  have hw : 0 < w := (d8AxisFixedWidth_admissible q).1
  have hConj : yU = -(Z (-(q.t₀ : ℂ))).im := by
    dsimp only [yU]
    rw [d8ConjChart_negativeAxis, Complex.conj_im]
  refine ⟨by linarith only [hLower,hDepth], by linarith only [hUpper,hDepth], ?_⟩
  intro y hy
  have hyL : yL+w ≤ y := hy.1
  have hyU : y ≤ -(yU+w) := hy.2
  exact ⟨by linarith only [hLower,hyL,hw], by linarith only [hUpper,hyU,hw,hConj]⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualFixedWindow_axis_anchors_and_middle_band
