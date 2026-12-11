import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitILensGlobalBlend

/-! Two-sided horizontal separation on the actual common chart overlap
and its guarded physical blend. The left data are points of the checked
horizontal image at their genuine heights, not independent offsets. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

theorem d8ChartHorizontalImage_signedOffset
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tipUpper right : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tipUpper)) {χ x : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {y ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hy : y ∈ axisHeights q Z)
    (hx : graphPoint x y ∈ horizontalImage q Z tipUpper right ρ) :
    (q.c₁/q.M)*ρ ≤ sideSign right*(x y-χ y) ∧
      sideSign right*(x y-χ y) ≤ (q.c₁/q.m)*ρ := by
  rcases hy with ⟨t, ht, rfl⟩
  let y := (Z (-(t : ℂ))).im
  have hy : y ∈ axisHeights q Z := ⟨t,ht,rfl⟩
  have hmatch := D.unique_level_matches_endpoint χ hχ ht hρ right
  obtain ⟨d,hd,_⟩ := hmatch.1
  have hd' : d ∈ Icc (-q.η) q.η ∧
      (F (Z (-(t : ℂ)) + (d : ℂ))).im =
        (-sideSign tipUpper)*(sideSign right*(q.c₁*ρ)) := hd
  have hX : graphPoint x y ∈ {w : ℂ |
      w ∈ horizontalImage q Z tipUpper right ρ ∧ w.im = y} :=
    ⟨hx, by simp [graphPoint,Complex.mul_im]⟩
  rw [hmatch.2.2 d hd] at hX
  have hEq : graphPoint x y = Z (-(t : ℂ)) + (d : ℂ) :=
    Set.mem_singleton_iff.mp hX
  have hBase : graphPoint χ y = Z (-(t : ℂ)) := hχ t ht
  have hReal : x y = χ y+d := by
    rw [← hBase] at hEq
    simpa [graphPoint,Complex.mul_re] using congrArg Complex.re hEq
  have hXD : x y-χ y = d := by linarith only [hReal]
  have hHeight : horizontalHeight F χ y d = (-sideSign tipUpper)*(sideSign right*(q.c₁*ρ)) := by
    unfold horizontalHeight shiftedPoint
    rw [hBase]
    exact hd'.2
  have hB := (horizontal_offset_existsUnique (D.horizontalStrip_of_axis χ hχ)
    hy hρ.1 q.c₁_pos (q.width_of_rho hρ).le right).2 d hd'.1 hHeight
  rw [hXD]
  exact ⟨(show (q.c₁/q.M)*ρ = q.c₁*ρ/q.M by ring).trans_le hB.1,
    hB.2.1.trans_eq (show q.c₁*ρ/q.m = (q.c₁/q.m)*ρ by ring)⟩

/-- The actual guarded cut-off blend keeps both sides of the scale bound.
The active old branch must be in the physical common chart image.
The exact central branch requires no endpoint-chart assumption. -/
theorem d8JoinedPhysical_signedOffset_of_chart
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tipUpper right : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tipUpper)) {χ x : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {l r a w y ρ : ℝ} (hw : 0 < w) (hρ : ρ ∈ Ioc 0 q.ρmax)
    (hOld : y < r ∨ y ≤ l →
      y ∈ axisHeights q Z ∧ graphPoint x y ∈ horizontalImage q Z tipUpper right ρ) :
    let α := min (q.c₁/q.M) 1
    let β := max (q.c₁/q.m) 1
    α*ρ ≤ sideSign right*(joinedPhysical l r a w ρ right χ x y-χ y) ∧
      sideSign right*(joinedPhysical l r a w ρ right χ x y-χ y) ≤ β*ρ := by
  intro α β
  have hα : α*ρ ≤ min ((q.c₁/q.M)*ρ) ρ := le_min
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hρ.1.le)
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_right (q.c₁/q.M) 1) hρ.1.le)
  have hβ : max ((q.c₁/q.m)*ρ) ρ ≤ β*ρ := max_le
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hρ.1.le)
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_right (q.c₁/q.m) 1) hρ.1.le)
  by_cases hl : y ≤ l
  · have hO := hOld (.inr hl)
    have H := d8ChartHorizontalImage_signedOffset (tipUpper := tipUpper) (right := right) D hχ hρ hO.1 hO.2
    simpa only [joinedPhysical,if_pos hl] using
      And.intro (hα.trans ((min_le_left _ _).trans H.1))
        (H.2.trans ((le_max_left _ _).trans hβ))
  · by_cases hr : r ≤ y
    · have he : sideSign right*(joinedPhysical l r a w ρ right χ x y-χ y) = ρ := by
        cases right <;> simp [joinedPhysical,hl,hr,sideSign] <;> ring
      rw [he]
      exact ⟨hα.trans (min_le_right _ _),(le_max_right _ _).trans hβ⟩
    · have hO := hOld (.inl (lt_of_not_ge hr))
      have H := d8ChartHorizontalImage_signedOffset (tipUpper := tipUpper) (right := right) D hχ hρ hO.1 hO.2
      have Hb := horizontalBlend_bounds a w ρ ((q.c₁/q.M)*ρ) ((q.c₁/q.m)*ρ) right
        (fun z => x z-χ z) y hw H.1 H.2
      simpa only [joinedPhysical,if_neg hl,if_neg hr,physicalBlend,add_sub_cancel_left] using
        And.intro (hα.trans Hb.1) (Hb.2.trans hβ)

/-- Same-height gap for the two actual opposite joined banks. This is
the horizontal displacement used by the variable tangent row, not the
Euclidean separation at different heights. -/
theorem d8JoinedPhysical_gapScale_of_chart
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tipUpper : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tipUpper)) {χ xP xM : ℝ → ℝ}
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {l r a w y ρ : ℝ} (hw : 0 < w) (hρ : ρ ∈ Ioc 0 q.ρmax)
    (hP : y < r ∨ y ≤ l →
      y ∈ axisHeights q Z ∧ graphPoint xP y ∈ horizontalImage q Z tipUpper true ρ)
    (hM : y < r ∨ y ≤ l →
      y ∈ axisHeights q Z ∧ graphPoint xM y ∈ horizontalImage q Z tipUpper false ρ) :
    let α := min (q.c₁/q.M) 1
    let β := max (q.c₁/q.m) 1
    let d := joinedPhysical l r a w ρ true χ xP y-joinedPhysical l r a w ρ false χ xM y
    0 < α ∧ (2*α)*ρ ≤ d ∧ d ≤ (2*β)*ρ := by
  intro α β d
  have hP' := d8JoinedPhysical_signedOffset_of_chart (right := true) (x := xP)
    (l := l) (r := r) (a := a) (y := y) D hχ hw hρ hP
  have hM' := d8JoinedPhysical_signedOffset_of_chart (right := false) (x := xM)
    (l := l) (r := r) (a := a) (y := y) D hχ hw hρ hM
  have hM₀ : 0 < q.M := by
    unfold Scales.M
    exact add_pos_of_pos_of_nonneg q.U_pos (div_nonneg q.μ_pos.le (by norm_num))
  have hα : 0 < α := lt_min (div_pos q.c₁_pos hM₀) zero_lt_one
  change α*ρ ≤ sideSign true*(joinedPhysical l r a w ρ true χ xP y-χ y) ∧
    sideSign true*(joinedPhysical l r a w ρ true χ xP y-χ y) ≤ β*ρ at hP'
  change α*ρ ≤ sideSign false*(joinedPhysical l r a w ρ false χ xM y-χ y) ∧
    sideSign false*(joinedPhysical l r a w ρ false χ xM y-χ y) ≤ β*ρ at hM'
  simp only [sideSign,ite_true,ite_false,Bool.false_eq_true,one_mul,neg_one_mul] at hP' hM'
  refine ⟨hα,?_⟩
  dsimp only [d]
  exact ⟨by nlinarith only [hP'.1,hM'.1],by nlinarith only [hP'.2,hM'.2]⟩

end Nuttall.DeficitI
