import Nuttall.DeficitICauchyActualFixedStopAxisStrip
import Nuttall.DeficitICauchyJoinedEndpointStripLabels

/-! The literal endpoint-profile row and the literal opened-lip row
agree near each of the actual stopped seams, in the open strip between
the two rails and off the cut. The upper splice here is evaluated at
original height after its own reference reflection. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend
open scoped Topology

set_option autoImplicit false

/-- This open-interval consumer needs only the two abscissae at the
tested height. In particular it does not pretend that the reflected
upper splice is itself a lower splice in physical height. -/
private theorem d8EndpointProfile_open_strip_label
    {q : Scales} {F F₁ : ℂ → ℂ} {χ gL gR : ℝ → ℝ} {Y : Set ℝ}
    {y a e b ρ : ℝ} (tip : Bool)
    (B : HorizontalStrip F F₁ χ Y (-sideSign tip) q.η q.m q.M)
    (hy : y ∈ Y) (ha : a ∈ Icc (-q.η) q.η) (hb : b ∈ Icc (-q.η) q.η)
    (he : e ∈ Ioo a b) (he₀ : e ≠ 0)
    (hρ : 0 < ρ) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hLeft : gL y = χ y + a) (hRight : gR y = χ y + b)
    (hA : signedHeight F χ (-sideSign tip) y a = -(q.c₁*ρ))
    (hB : signedHeight F χ (-sideSign tip) y b = q.c₁*ρ)
    (hRe : (F (shiftedPoint χ y e)).re < 0)
    (hRad : 2*(q.C₁*ρ) ≤ ‖F (shiftedPoint χ y e)‖) :
    let w := shiftedPoint χ y e
    endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ q.c₁ q.C₁) (F w) =
      openedGraphLipRegion gL gR χ w := by
  intro w
  let s := signedHeight F χ (-sideSign tip) y
  have hE : e ∈ Icc (-q.η) q.η := ⟨ha.1.trans he.1.le, he.2.le.trans hb.2⟩
  have hZero : (0 : ℝ) ∈ Icc (-q.η) q.η := ⟨neg_nonpos.mpr q.η_pos.le, q.η_pos.le⟩
  have hs₀ : s 0 = 0 := by simp [s, signedHeight, B.zero_height y hy]
  obtain ⟨_, _, hAs⟩ := horizontalStrip_signedHeight_margin B hy ha hE
  obtain ⟨_, hsB, _⟩ := horizontalStrip_signedHeight_margin B hy hb hE
  obtain ⟨_, hNeg, hPos⟩ := horizontalStrip_signedHeight_margin B hy hZero hE
  have hsA : s a = -(q.c₁*ρ) := hA
  have hsB' : s b = q.c₁*ρ := hB
  have hLo₀ : s a < s e := hAs.mpr he.1
  have hHi₀ : s e < s b := hsB.mpr he.2
  have hLo : -(q.c₁*ρ) < s e := by simpa only [hsA] using hLo₀
  have hHi : s e < q.c₁*ρ := by simpa only [hsB'] using hHi₀
  have hsNeg : s e < s 0 ↔ e < 0 := hNeg
  have hsPos : s 0 < s e ↔ 0 < e := hPos
  rw [hs₀] at hsNeg hsPos
  have hIm : (F w).im ≠ 0 := by
    intro h
    have hz : s e = 0 := by
      change (-sideSign tip) * (F w).im = 0
      rw [h, mul_zero]
    rcases lt_or_gt_of_ne he₀ with hn | hp
    · exact (hsNeg.mpr hn).ne hz
    · exact (hsPos.mpr hp).ne' hz
  have hModel := endpointTwoLipAngularRegion_profile_horizontal
    hρ q.c₁_pos hSmall tip hRad hRe hIm
  apply hModel.trans
  have hwR : w.re = χ y + e := by simp [w, shiftedPoint, graphPoint, Complex.mul_re]
  have hwI : w.im = y := by simp [w, shiftedPoint, graphPoint, Complex.mul_im]
  have hnL : ¬ w.re < gL w.im := by
    rw [hwR, hwI, hLeft]
    linarith only [he.1]
  have hnR : ¬ gR w.im < w.re := by
    rw [hwR, hwI, hRight]
    linarith only [he.2]
  have hCut : w.re < χ w.im ↔ e < 0 := by
    rw [hwR, hwI]
    constructor <;> intro H <;> linarith only [H]
  rw [endpointHorizontalStripRegion_eq_signed_height, openedGraphLipRegion]
  change (if -(q.c₁*ρ) < s e ∧ s e < 0 then some true
    else if 0 < s e ∧ s e < q.c₁*ρ then some false else none) = _
  rcases lt_or_gt_of_ne he₀ with hn | hp
  · simp [hnL, hnR, hCut, hn, hLo, hsNeg.mpr hn]
  · simp [hnL, hnR, hCut, not_lt_of_ge hp.le, hHi, hsPos.mpr hp,
      not_lt_of_ge (hsPos.mpr hp).le]

set_option maxHeartbeats 900000 in
private theorem d8ActualFixedStop_rawH_of_admission
    (n p : ℕ) (a₀ b₀ u₀ h R lam d ε : ℝ) (c : Fin p → ℂ) (ell : ℂ)
    {q : Scales} {A : ℂ} {chart F₁ F₂ Z Z₁ : ℂ → ℂ} {tip : Bool}
    (D : Chart q A (fun z => chart (z-A)) F₁ F₂ Z Z₁ (sideSign tip))
    (χ : ℝ → ℝ) (G : Bool → ℝ → ℝ)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ y₀ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hNear : ∀ᶠ y in 𝓝 y₀, y ∈ axisHeights q Z ∧
      ∃ a b : ℝ, a ∈ Icc (-q.η) q.η ∧ b ∈ Icc (-q.η) q.η ∧ a < 0 ∧ 0 < b ∧
        G false y = χ y + a ∧ G true y = χ y + b ∧
        signedHeight (fun z => chart (z-A)) χ (-sideSign tip) y a = -(q.c₁*ρ) ∧
        signedHeight (fun z => chart (z-A)) χ (-sideSign tip) y b = q.c₁*ρ ∧
        ∀ e ∈ Icc a b, (chart (shiftedPoint χ y e - A)).re < 0 ∧
          2*(q.C₁*ρ) < ‖chart (shiftedPoint χ y e - A)‖) :
    let raw := d8ActualMellinLipRawRow n p a₀ b₀ u₀ h R lam d ε χ c ell
    ∀ᶠ y in 𝓝 y₀, ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
      G false y = χ y + a ∧ G true y = χ y + b ∧
      ∀ e ∈ Ioo a b, e ≠ 0 →
        let w := shiftedPoint χ y e
        raw (endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ q.c₁ q.C₁) (chart (w-A))) w =
          raw (openedGraphLipRegion (G false) (G true) χ w) w := by
  intro raw
  have B := D.horizontalStrip_of_axis χ hχ
  filter_upwards [hNear] with y hy
  obtain ⟨hy, a, b, ha, hb, ha₀, hb₀, hL, hR, hLA, hLB, hSafe⟩ := hy
  refine ⟨a, b, ha₀, hb₀, hL, hR, ?_⟩
  intro e he he₀ w
  obtain ⟨hRe, hRad⟩ := hSafe e ⟨he.1.le, he.2.le⟩
  have hLabel := d8EndpointProfile_open_strip_label tip B hy ha hb he he₀
    hρ.1 hSmall hL hR hLA hLB hRe hRad.le
  exact congrArg (fun label => raw label w) hLabel

/-- The exact lower fixed-stop splice, using its original physical
chart. Contact with either rail and with the cut is excluded. -/
theorem d8ActualLower_fixedStop_endpointProfile_rawH
    (n p : ℕ) (a₀ b₀ u₀ h R lam d ε : ℝ) (c : Fin p → ℂ) (ell : ℂ)
    {q : Scales} {A : ℂ} {chart F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A (fun z => chart (z-A)) F₁ F₂ Z Z₁ (-1))
    (χ : ℝ → ℝ)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁) :
    let w₀ := d8AxisFixedWidth q
    let y₀ := (Z (-(q.t₀ : ℂ))).im
    let l := y₀ + w₀
    let a := y₀ + 2*w₀
    let r := y₀ + 4*w₀
    let G := fun (right : Bool) => joinedPhysical l r a w₀ ρ right χ
      (d8ActualOldHorizontalBank q Z false right ρ)
    let raw := d8ActualMellinLipRawRow n p a₀ b₀ u₀ h R lam d ε χ c ell
    ∀ᶠ y in 𝓝 l, ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
      G false y = χ y + a ∧ G true y = χ y + b ∧
      ∀ e ∈ Ioo a b, e ≠ 0 →
        let w := shiftedPoint χ y e
        raw (endpointTwoLipAngularRegion false (lensTurnAngleAtSq ρ q.c₁ q.C₁) (chart (w-A))) w =
          raw (openedGraphLipRegion (G false) (G true) χ w) w := by
  intro w₀ y₀ l a r G raw
  exact d8ActualFixedStop_rawH_of_admission n p a₀ b₀ u₀ h R lam d ε c ell
    (tip := false) D χ G hχ hρ hSmall (d8ActualLower_fixedStop_admit_axisStrip D χ hχ hρ)

/-- The exact upper physical splice at ordinate -l. The tested
points, signed levels and raw row all use the same unreflected
forward chart, while G retains the actual reversed height formula. -/
theorem d8ActualUpper_fixedStop_endpointProfile_rawH
    (n p : ℕ) (a₀ b₀ u₀ h R lam d ε : ℝ) (c : Fin p → ℂ) (ell : ℂ)
    {q : Scales} {A : ℂ} {chart F₁ F₂ Z Z₁ : ℂ → ℂ}
    (D : Chart q A (fun z => chart (z-A)) F₁ F₂ Z Z₁ 1)
    (χ : ℝ → ℝ)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) (hSmall : 2*q.c₁ ≤ q.C₁) :
    let Zr := d8ConjugateChartFn Z
    let w₀ := d8AxisFixedWidth q
    let y₀ := (Zr (-(q.t₀ : ℂ))).im
    let l := y₀ + w₀
    let a := y₀ + 2*w₀
    let r := y₀ + 4*w₀
    let χr := fun u => χ (-u)
    let x := fun (right : Bool) u => d8ActualOldHorizontalBank q Z true right ρ (-u)
    let G := fun (right : Bool) y => joinedPhysical l r a w₀ ρ right χr (x right) (-y)
    let raw := d8ActualMellinLipRawRow n p a₀ b₀ u₀ h R lam d ε χ c ell
    ∀ᶠ y in 𝓝 (-l), ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
      G false y = χ y + a ∧ G true y = χ y + b ∧
      ∀ e ∈ Ioo a b, e ≠ 0 →
        let w := shiftedPoint χ y e
        raw (endpointTwoLipAngularRegion true (lensTurnAngleAtSq ρ q.c₁ q.C₁) (chart (w-A))) w =
          raw (openedGraphLipRegion (G false) (G true) χ w) w := by
  intro Zr w₀ y₀ l a r χr x G raw
  exact d8ActualFixedStop_rawH_of_admission n p a₀ b₀ u₀ h R lam d ε c ell
    (tip := true) D χ G hχ hρ hSmall (d8ActualUpper_fixedStop_admit_axisStrip D χ hχ hρ)

end Nuttall.DeficitI
