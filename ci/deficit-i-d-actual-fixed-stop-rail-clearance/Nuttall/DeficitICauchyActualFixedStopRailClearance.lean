import Nuttall.DeficitICauchyActualFixedStopAxisStrip
import Nuttall.DeficitICauchyJoinedEndpointStripLabels

/-! The exact fixed-stop banks have two-sided horizontal chart room.
The previous shared strip guard included its two endpoints only
one-sidedly in the offset interval. At each actual bank the strict
axis strip and the actual forward derivative extend it to a full
ordinary offset neighbourhood. The cut is still excluded. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend
open scoped Topology

set_option autoImplicit false

/-- Literal chart predicates needed on either horizontal side of a
fixed-stop bank. This is not a limit assertion about the H row. -/
def D8FixedStopBankOpen
    (q : Scales) (F : ℂ → ℂ) (χ : ℝ → ℝ) (y ρ a : ℝ) : Prop :=
  a ∈ Ioo (-q.η) q.η ∧
    ∀ᶠ d in 𝓝 a, d ∈ Ioo (-q.η) q.η ∧
      (F (shiftedPoint χ y d)).re < 0 ∧
      2*(q.C₁*ρ) < ‖F (shiftedPoint χ y d)‖ ∧
      (F (shiftedPoint χ y d)).im ≠ 0

/-- The exact signed rail level lies strictly inside the actual
closed strip. The physical chart derivative at this very point,
not a new chart assumption, opens the other three guards. -/
theorem d8Axis_strip_rail_open_analytic_clearance
    {q : Scales} {F F₁ : ℂ → ℂ} {χ : ℝ → ℝ} {Y : Set ℝ} {σ y ρ a : ℝ}
    (B : HorizontalStrip F F₁ χ Y σ q.η q.m q.M)
    (hy : y ∈ Y) (hρ : ρ ∈ Ioc 0 q.ρmax)
    (ha : a ∈ Icc (-q.η) q.η)
    (hLevel : |signedHeight F χ σ y a| = q.c₁*ρ)
    (hRe : (F (shiftedPoint χ y a)).re < 0)
    (hRad : 2*(q.C₁*ρ) < ‖F (shiftedPoint χ y a)‖) :
    D8FixedStopBankOpen q F χ y ρ a := by
  have hZero : (0 : ℝ) ∈ Icc (-q.η) q.η := ⟨neg_nonpos.mpr q.η_pos.le, q.η_pos.le⟩
  let s := signedHeight F χ σ y
  have hs : s 0 = 0 := by simp [s, signedHeight, B.zero_height y hy]
  have H := (horizontalStrip_signedHeight_margin B hy hZero ha).1
  change q.m * |a-0| ≤ |s a-s 0| at H
  have hLevel' : |s a| = q.c₁*ρ := hLevel
  simp only [hs, sub_zero, hLevel'] at H
  have hM := H.trans_lt (q.width_of_rho hρ)
  have hAbs : |a| < q.η := by
    by_contra! ha'
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left ha' q.m_pos.le)) hM
  have hI : a ∈ Ioo (-q.η) q.η := abs_lt.mp hAbs
  let W := fun d => shiftedPoint χ y d
  have hW : Continuous W := by
    change Continuous (fun d : ℝ => graphPoint χ y + (d : ℂ))
    fun_prop
  have hF : ContinuousAt F (W a) := (B.hder y hy a ha).continuousAt
  have hT := hF.tendsto.comp (hW.tendsto a)
  have hn := (continuous_norm.tendsto _).comp hT
  have hr := (Complex.continuous_re.tendsto _).comp hT
  have hi := (Complex.continuous_im.tendsto _).comp hT
  have hIm : (F (W a)).im ≠ 0 := by
    intro hZ
    have hsZ : s a = 0 := by
      change σ * (F (W a)).im = 0
      rw [hZ, mul_zero]
    rw [hsZ, abs_zero] at hLevel'
    exact (mul_pos q.c₁_pos hρ.1).ne' hLevel'
  have hImNear : ∀ᶠ d in 𝓝 a, (F (W d)).im ≠ 0 := by
    rcases lt_or_gt_of_ne hIm with hN | hP
    · exact (hi.eventually (Iio_mem_nhds hN)).mono fun _ h => (mem_Iio.mp h).ne
    · exact (hi.eventually (Ioi_mem_nhds hP)).mono fun _ h => (mem_Ioi.mp h).ne'
  refine ⟨hI, ?_⟩
  filter_upwards [Ioo_mem_nhds hI.1 hI.2, hr.eventually (Iio_mem_nhds hRe),
    hn.eventually (Ioi_mem_nhds hRad), hImNear] with d hD hRe' hRad' hIm'
  exact ⟨hD, hRe', hRad', hIm'⟩

set_option maxHeartbeats 900000 in
private theorem d8FixedStop_rail_open_of_admission
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {tip : Bool}
    (D : Chart q A F F₁ F₂ Z Z₁ (sideSign tip))
    (χ : ℝ → ℝ) (G : Bool → ℝ → ℝ)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ y₀ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax)
    (hNear : ∀ᶠ y in 𝓝 y₀, y ∈ axisHeights q Z ∧
      ∃ a b : ℝ, a ∈ Icc (-q.η) q.η ∧ b ∈ Icc (-q.η) q.η ∧ a < 0 ∧ 0 < b ∧
        G false y = χ y + a ∧ G true y = χ y + b ∧
        signedHeight F χ (-sideSign tip) y a = -(q.c₁*ρ) ∧
        signedHeight F χ (-sideSign tip) y b = q.c₁*ρ ∧
        ∀ e ∈ Icc a b, (F (shiftedPoint χ y e)).re < 0 ∧
          2*(q.C₁*ρ) < ‖F (shiftedPoint χ y e)‖) :
    ∀ᶠ y in 𝓝 y₀, y ∈ axisHeights q Z ∧
      ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ G false y = χ y + a ∧ G true y = χ y + b ∧
        signedHeight F χ (-sideSign tip) y a = -(q.c₁*ρ) ∧
        signedHeight F χ (-sideSign tip) y b = q.c₁*ρ ∧
        D8FixedStopBankOpen q F χ y ρ a ∧ D8FixedStopBankOpen q F χ y ρ b := by
  have B := D.horizontalStrip_of_axis χ hχ
  have hμ : 0 ≤ q.c₁*ρ := (mul_pos q.c₁_pos hρ.1).le
  filter_upwards [hNear] with y hy
  obtain ⟨hy, a, b, ha, hb, ha₀, hb₀, hL, hR, hLA, hLB, hSafe⟩ := hy
  have hab : a ≤ b := le_of_lt (ha₀.trans hb₀)
  have hA := hSafe a ⟨le_rfl, hab⟩
  have hB := hSafe b ⟨hab, le_rfl⟩
  refine ⟨hy, a, b, ha₀, hb₀, hL, hR, hLA, hLB, ?_, ?_⟩
  · exact d8Axis_strip_rail_open_analytic_clearance B hy hρ ha
      (by rw [hLA, abs_neg, abs_of_nonneg hμ]) hA.1 hA.2
  · exact d8Axis_strip_rail_open_analytic_clearance B hy hρ hb
      (by rw [hLB, abs_of_nonneg hμ]) hB.1 hB.2

theorem d8ActualLower_fixedStop_twoSided_rail_clearance
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ (-1))
    (χ : ℝ → ℝ)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) :
    let w := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀ : ℂ))).im
    let l := y₀ + w
    let a := y₀ + 2*w
    let r := y₀ + 4*w
    let G := fun (right : Bool) => joinedPhysical l r a w ρ right χ
      (d8ActualOldHorizontalBank q Z false right ρ)
    ∀ᶠ y in 𝓝 l, y ∈ axisHeights q Z ∧
      ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ G false y = χ y + a ∧ G true y = χ y + b ∧
        signedHeight F χ (-sideSign false) y a = -(q.c₁*ρ) ∧
        signedHeight F χ (-sideSign false) y b = q.c₁*ρ ∧
        D8FixedStopBankOpen q F χ y ρ a ∧ D8FixedStopBankOpen q F χ y ρ b := by
  intro w y₀ l a r G
  exact d8FixedStop_rail_open_of_admission (tip := false) D χ G hχ hρ
    (d8ActualLower_fixedStop_admit_axisStrip D χ hχ hρ)

theorem d8ActualUpper_fixedStop_twoSided_rail_clearance
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A F F₁ F₂ Z Z₁ 1)
    (χ : ℝ → ℝ)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) :
    let Zr := d8ConjugateChartFn Z
    let w := d8AxisFixedWidth q
    let y₀ := (Zr (-(q.t₀ : ℂ))).im
    let l := y₀ + w
    let a := y₀ + 2*w
    let r := y₀ + 4*w
    let χr := fun u => χ (-u)
    let x := fun (right : Bool) u => d8ActualOldHorizontalBank q Z true right ρ (-u)
    let G := fun (right : Bool) y => joinedPhysical l r a w ρ right χr (x right) (-y)
    ∀ᶠ y in 𝓝 (-l), y ∈ axisHeights q Z ∧
      ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ G false y = χ y + a ∧ G true y = χ y + b ∧
        signedHeight F χ (-sideSign true) y a = -(q.c₁*ρ) ∧
        signedHeight F χ (-sideSign true) y b = q.c₁*ρ ∧
        D8FixedStopBankOpen q F χ y ρ a ∧ D8FixedStopBankOpen q F χ y ρ b := by
  intro Zr w y₀ l a r χr x G
  exact d8FixedStop_rail_open_of_admission (tip := true) D χ G hχ hρ
    (d8ActualUpper_fixedStop_admit_axisStrip D χ hχ hρ)

end Nuttall.DeficitI
