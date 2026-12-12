import Nuttall.DeficitICauchyCommonAxisFixedWidth
import Nuttall.DeficitICauchyJoinedPhysicalDepthGate
import Nuttall.DeficitICauchyJoinedBlendJetCaps

/-! A physically tame pair on one fixed-width inward reference patch.
The reference chart is increasing inward; an upper physical graph
must first be put into that reference coordinate. Old and central
jets are not produced by this composition. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

private theorem d8ChartOldMismatch_of_signedCap {right : Bool} {χ x ρ β : ℝ}
    (hρ : 0 ≤ ρ) (h₀ : 0 ≤ sideSign right*(x-χ)) (hCap : sideSign right*(x-χ) ≤ β*ρ) :
    |χ+sideSign right*ρ-x| ≤ (1+β)*ρ := by
  have hsign : |sideSign right| = 1 := by cases right <;> simp [sideSign]
  have hD : |x-χ| = sideSign right*(x-χ) := by
    cases right
    · change 0 ≤ (-1 : ℝ)*(x-χ) at h₀
      change |x-χ| = (-1 : ℝ)*(x-χ)
      rw [abs_of_nonpos (by linarith only [h₀]),neg_one_mul]
    · change 0 ≤ (1 : ℝ)*(x-χ) at h₀
      change |x-χ| = (1 : ℝ)*(x-χ)
      rw [one_mul] at h₀ ⊢
      exact abs_of_nonneg h₀
  calc
    _ = |sideSign right*ρ+ -(x-χ)| := by congr 1 <;> ring
    _ ≤ |sideSign right*ρ|+|-(x-χ)| := abs_add_le _ _
    _ = ρ+sideSign right*(x-χ) := by
      rw [abs_mul,hsign,abs_of_nonneg hρ,one_mul,abs_neg,hD]
    _ ≤ _ := by nlinarith only [hCap]

/-- On the certified inward-axis guard, compose the fixed width,
literal old horizontal images, and actual source jets. One pair of
caps serves both banks throughout the guard. There is no assumed
equality of old and central jets in the overlap. -/
theorem d8ActualJoinedReference_tamePair
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ (-1))
    {χ xP xM χD xPD xMD χDD xPDD xMDD : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ R B K : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hR : ρ ≤ R) (hB : 0 ≤ B) :
    let w := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀ : ℂ))).im
    let l := y₀+w
    let a := y₀+2*w
    let r := y₀+4*w
    let α := min (q.c₁/q.M) 1
    let β := max (q.c₁/q.m) 1
    let BP := B+(2/w)*((1+β)*R)
    let KP := K+(4/w)*(2*B)+(15/w^2)*((1+β)*R)
    let P := joinedPhysical l r a w ρ true χ xP
    let M := joinedPhysical l r a w ρ false χ xM
    (∀ y ∈ Icc l r, y < r →
      graphPoint xP y ∈ horizontalImage q Z false true ρ ∧
      graphPoint xM y ∈ horizontalImage q Z false false ρ) →
    (∀ y ∈ Icc l r, y < r →
      D8RealJetBoundAt xP xPD (xPDD y) y B K ∧
      D8RealJetBoundAt xM xMD (xMDD y) y B K) →
    (∀ y ∈ Icc l r, l < y → D8RealJetBoundAt χ χD (χDD y) y B K) →
    0 < w ∧ l < a ∧ a+w < r ∧ 0 < α ∧
      (∀ y ∈ Icc l r, (2*α)*ρ ≤ P y-M y ∧ P y-M y ≤ (2*β)*ρ ∧
        |deriv P y| ≤ BP ∧ |deriv M y| ≤ BP ∧
        |deriv (deriv P) y| ≤ KP ∧ |deriv (deriv M) y| ≤ KP) := by
  intro w y₀ l a r α β BP KP P M hImage hOld hCentral
  have hWidth := d8AxisFixedWidth_admissible q
  have hw : 0 < w := hWidth.1
  have hGuard := d8Chart_axisWidthGuard D hWidth.1 hWidth.2
  simp only [neg_neg,one_mul] at hGuard
  have hla : l < a := hGuard.2.1
  have har : a+w < r := hGuard.2.2.1
  have hAxis : ∀ y ∈ Icc l r, y ∈ axisHeights q Z := hGuard.2.2.2.2.2
  have hlr : l < r := by linarith only [hla,har,hw]
  have hM₀ : 0 < q.M := by
    unfold Scales.M
    exact add_pos_of_pos_of_nonneg q.U_pos (div_nonneg q.μ_pos.le (by norm_num))
  have hα : 0 < α := lt_min (div_pos q.c₁_pos hM₀) zero_lt_one
  have hβ : 1 ≤ β := le_max_right _ _
  have hR₀ : 0 ≤ R := hρ.1.le.trans hR
  have hΔ₀ : 0 ≤ (1+β)*R := mul_nonneg (by linarith only [hβ]) hR₀
  have hΔ₁ : 0 ≤ 2*B := mul_nonneg (by norm_num) hB
  refine ⟨hw,hla,har,hα,?_⟩
  intro y hy
  have hImg (hy' : y < r ∨ y ≤ l) := hImage y hy
    (hy'.elim id (fun h => h.trans_lt hlr))
  have hIP : y < r ∨ y ≤ l →
      y ∈ axisHeights q Z ∧ graphPoint xP y ∈ horizontalImage q Z false true ρ :=
    fun hy' => ⟨hAxis y hy,(hImg hy').1⟩
  have hIM : y < r ∨ y ≤ l →
      y ∈ axisHeights q Z ∧ graphPoint xM y ∈ horizontalImage q Z false false ρ :=
    fun hy' => ⟨hAxis y hy,(hImg hy').2⟩
  have hGap := d8JoinedPhysical_gapScale_of_chart (tipUpper := false)
    (a := a) D hχ hw hρ hIP hIM
  have hMismatch (right : Bool) {x : ℝ → ℝ}
      (hx : graphPoint x y ∈ horizontalImage q Z false right ρ) :
      |χ y+sideSign right*ρ-x y| ≤ (1+β)*R := by
    have H := d8ChartHorizontalImage_signedOffset (tipUpper := false) D hχ hρ (hAxis y hy) hx
    have hLo : 0 ≤ sideSign right*(x y-χ y) :=
      (mul_nonneg (div_nonneg q.c₁_pos.le hM₀.le) hρ.1.le).trans H.1
    have hHi : sideSign right*(x y-χ y) ≤ β*ρ :=
      H.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ.1.le)
    exact (d8ChartOldMismatch_of_signedCap hρ.1.le hLo hHi).trans
      (mul_le_mul_of_nonneg_left hR (by linarith only [hβ]))
  have hDiff {xD : ℝ → ℝ} (hDC : |χD y| ≤ B) (hDX : |xD y| ≤ B) :
      |χD y-xD y| ≤ 2*B := calc
    _ ≤ |χD y|+|xD y| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (χD y) (-(xD y))
    _ ≤ B+B := add_le_add hDC hDX
    _ = _ := by ring
  have hP := d8JoinedPhysical_guardedDerivCaps
    (l := l) (r := r) (a := a) (w := w) (ρ := ρ) (y := y)
    (χ := χ) (x := xP) (χD := χD) (xD := xPD) (χDD := χDD y) (xDD := xPDD y)
    true hw hla har hΔ₀ hΔ₁
    (fun hy' => (hOld y hy hy').1) (hCentral y hy)
    (fun _ hy' => hMismatch true (hImage y hy hy').1)
    (fun hl hr => hDiff (hCentral y hy hl).slope_le (hOld y hy hr).1.slope_le)
  have hM := d8JoinedPhysical_guardedDerivCaps
    (l := l) (r := r) (a := a) (w := w) (ρ := ρ) (y := y)
    (χ := χ) (x := xM) (χD := χD) (xD := xMD) (χDD := χDD y) (xDD := xMDD y)
    false hw hla har hΔ₀ hΔ₁
    (fun hy' => (hOld y hy hy').2) (hCentral y hy)
    (fun _ hy' => hMismatch false (hImage y hy hy').2)
    (fun hl hr => hDiff (hCentral y hy hl).slope_le (hOld y hy hr).2.slope_le)
  exact ⟨hGap.2.1,hGap.2.2,hP.1,hM.1,hP.2,hM.2⟩

end Nuttall.DeficitI
