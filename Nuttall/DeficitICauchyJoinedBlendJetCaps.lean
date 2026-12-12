import Nuttall.DeficitILensGlobalBlend

/-! Quantitative jets of the literal physical joined graph. The cutoff
is fixed in inward-height coordinates; its width and both actual
mismatches are displayed rather than replaced by asymptotic notation. -/

noncomputable section

open Set Filter
open scoped Topology
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

private theorem d8Abs_convex_le {θ a b C : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (ha : |a| ≤ C) (hb : |b| ≤ C) : |(1-θ)*a+θ*b| ≤ C := calc
  _ ≤ |(1-θ)*a|+|θ*b| := abs_add_le _ _
  _ = (1-θ) * |a|+θ * |b| := by rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hθ₁),abs_of_nonneg hθ₀]
  _ ≤ (1-θ)*C+θ*C := add_le_add
    (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ₁)) (mul_le_mul_of_nonneg_left hb hθ₀)
  _ = _ := by ring

/-- Numeric caps for the already proved formulas of the true blend.
No equality of the old and central jets is needed; their two
mismatches are controlled separately. -/
theorem d8PhysicalBlend_jetCaps
    {a w ρ y B K Δ₀ Δ₁ : ℝ} {χ x χD xD χDD xDD : ℝ → ℝ}
    (right : Bool) (hw : 0 < w)
    (hχ₁ : |χD y| ≤ B) (hx₁ : |xD y| ≤ B) (hχ₂ : |χDD y| ≤ K) (hx₂ : |xDD y| ≤ K)
    (hGap : |χ y+sideSign right*ρ-x y| ≤ Δ₀) (hSlopeGap : |χD y-xD y| ≤ Δ₁) :
    |physicalBlendD a w ρ right χ x χD xD y| ≤ B+(2/w)*Δ₀ ∧
      |physicalBlendDD a w ρ right χ x χD xD χDD xDD y| ≤ K+(4/w)*Δ₁+(15/w^2)*Δ₀ := by
  let θ := overlapCutoff a w y
  let θD := overlapCutoffD a w y
  let θDD := overlapCutoffDD a w y
  let e := χ y+sideSign right*ρ-x y
  have hθ : 0 ≤ θ ∧ θ ≤ 1 := overlapCutoff_range a w y hw
  have H := (lensCutoff_bounds w 1 (y-a+w) (by simpa only [one_mul] using hw)).2
  have hθD : 0 ≤ θD ∧ θD ≤ 2/w := by simpa only [θD,overlapCutoffD,one_mul] using H.1
  have hθDD : |θDD| ≤ 15/w^2 := by simpa only [θDD,overlapCutoffDD,one_mul] using H.2
  have hR₀ : |θD*e| ≤ (2/w)*Δ₀ := by
    rw [abs_mul,abs_of_nonneg hθD.1]
    exact mul_le_mul hθD.2 hGap (abs_nonneg _) (by positivity)
  have hD₂ : 2*θD ≤ 4/w := calc
    _ ≤ 2*(2/w) := mul_le_mul_of_nonneg_left hθD.2 (by norm_num)
    _ = _ := by ring
  have hR₁ : |2*θD*(χD y-xD y)| ≤ (4/w)*Δ₁ := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) hθD.1)]
    exact mul_le_mul hD₂ hSlopeGap (abs_nonneg _) (by positivity)
  have hR₂ : |θDD*e| ≤ (15/w^2)*Δ₀ := by
    rw [abs_mul]
    exact mul_le_mul hθDD hGap (abs_nonneg _) (by positivity)
  have hb₁ : |(1-θ)*xD y+θ*χD y| ≤ B := d8Abs_convex_le hθ.1 hθ.2 hx₁ hχ₁
  have hb₂ : |(1-θ)*xDD y+θ*χDD y| ≤ K := d8Abs_convex_le hθ.1 hθ.2 hx₂ hχ₂
  constructor
  · change |(1-θ)*xD y+θ*χD y+θD*e| ≤ _
    exact (abs_add_le _ _).trans (add_le_add hb₁ hR₀)
  · change |(1-θ)*xDD y+θ*χDD y+2*θD*(χD y-xD y)+θDD*e| ≤ _
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb₂ hR₁)) hR₂)

/-- True first derivative on a neighborhood and second derivative at
the base point. No local bound on the second derivative away from
that point is assumed by this interface. -/
structure D8RealJetBoundAt (f fD : ℝ → ℝ) (fDD y B K : ℝ) : Prop where
  localDerivative : ∀ᶠ t in 𝓝 y, HasDerivAt f (fD t) t
  next : HasDerivAt fD fDD y
  slope_le : |fD y| ≤ B
  second_le : |fDD| ≤ K

private theorem D8RealJetBoundAt.deriv_caps {f fD : ℝ → ℝ} {fDD y B K : ℝ}
    (H : D8RealJetBoundAt f fD fDD y B K) :
    |deriv f y| ≤ B ∧ |deriv (deriv f) y| ≤ K := by
  have he : deriv f =ᶠ[𝓝 y] fD := H.localDerivative.mono fun _ ht => ht.deriv
  rw [he.eq_of_nhds,he.deriv_eq,H.next.deriv]
  exact ⟨H.slope_le,H.second_le⟩

/-- First jet alone: unlike the bundled C theorem, this needs no second
jet at nearby points when identifying the derivative as a function. -/
private theorem d8PhysicalBlend_hasDerivAt
    {a w ρ y : ℝ} {χ x χD xD : ℝ → ℝ} (right : Bool) (hw : 0 < w)
    (hχ : HasDerivAt χ (χD y) y) (hx : HasDerivAt x (xD y) y) :
    HasDerivAt (physicalBlend a w ρ right χ x) (physicalBlendD a w ρ right χ x χD xD y) y := by
  have ht := (overlapCutoff_jet a w y hw).1
  have hOne := (hasDerivAt_const y (1:ℝ)).sub ht
  have hShift := hχ.add_const (sideSign right * ρ)
  rw [show physicalBlend a w ρ right χ x =
    (fun t => (1-overlapCutoff a w t)*x t+overlapCutoff a w t*(χ t+sideSign right*ρ))
    from funext (physicalBlend_convex a w ρ right χ x)]
  convert (hOne.mul hx).add (ht.mul hShift) using 1
  simp only [physicalBlendD,Pi.sub_apply]
  ring

/-- Actual joined graph: even at the two seams use the checked full
neighborhood identity. The old jet is required only when y<r and
the central jet only when l<y. Both mismatches are needed only in
the open active overlap. -/
theorem d8JoinedPhysical_guardedDerivCaps
    {l r a w ρ y B K Δ₀ Δ₁ χDD xDD : ℝ} {χ x χD xD : ℝ → ℝ}
    (right : Bool) (hw : 0 < w) (hla : l < a) (har : a+w < r)
    (hΔ₀ : 0 ≤ Δ₀) (hΔ₁ : 0 ≤ Δ₁)
    (hOld : y < r → D8RealJetBoundAt x xD xDD y B K)
    (hCentral : l < y → D8RealJetBoundAt χ χD χDD y B K)
    (hGap : l < y → y < r → |χ y+sideSign right*ρ-x y| ≤ Δ₀)
    (hSlopeGap : l < y → y < r → |χD y-xD y| ≤ Δ₁) :
    let G := joinedPhysical l r a w ρ right χ x
    |deriv G y| ≤ B+(2/w)*Δ₀ ∧
      |deriv (deriv G) y| ≤ K+(4/w)*Δ₁+(15/w^2)*Δ₀ := by
  intro G
  have hlr : l < r := by linarith only [hla,hw,har]
  have hA : a < r := by linarith only [hw,har]
  have hB : B ≤ B+(2/w)*Δ₀ := le_add_of_nonneg_right (by positivity)
  have hK : K ≤ K+(4/w)*Δ₁+(15/w^2)*Δ₀ := by
    exact (le_add_of_nonneg_right (by positivity : 0 ≤ (4/w)*Δ₁)).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ (15/w^2)*Δ₀))
  by_cases hl : y ≤ l
  · have he : G =ᶠ[𝓝 y] x := by
      filter_upwards [Iio_mem_nhds (hl.trans_lt hla)] with t ht
      exact joinedPhysical_eq_left right hw hA ht.le
    have H := (hOld (hl.trans_lt hlr)).deriv_caps
    rw [he.deriv_eq,he.deriv.deriv_eq]
    exact ⟨H.1.trans hB,H.2.trans hK⟩
  · have hly : l < y := lt_of_not_ge hl
    by_cases hr : r ≤ y
    · have he : G =ᶠ[𝓝 y] (fun t => χ t+sideSign right*ρ) := by
        filter_upwards [Ioi_mem_nhds (har.trans_le hr)] with t ht
        exact joinedPhysical_eq_right right hw hla ht.le
      have H := hCentral hly
      have hD : deriv G =ᶠ[𝓝 y] χD := he.deriv.trans <|
        H.localDerivative.mono fun t ht => (ht.add_const _).deriv
      rw [hD.eq_of_nhds,hD.deriv_eq,H.next.deriv]
      exact ⟨H.slope_le.trans hB,H.second_le.trans hK⟩
    · have hyr : y < r := lt_of_not_ge hr
      have HO := hOld hyr
      have HC := hCentral hly
      have he : G =ᶠ[𝓝 y] physicalBlend a w ρ right χ x := by
        filter_upwards [Ioo_mem_nhds hly hyr] with t ht
        simp [G,joinedPhysical,not_le_of_gt ht.1,not_le_of_gt ht.2]
      have hD : deriv G =ᶠ[𝓝 y] physicalBlendD a w ρ right χ x χD xD := he.deriv.trans <| by
        filter_upwards [HC.localDerivative,HO.localDerivative] with t htC htO
        exact (d8PhysicalBlend_hasDerivAt right hw htC htO).deriv
      have hDD := (physicalBlend_jet (a := a) (ρ := ρ)
        (χDD := fun _ : ℝ => χDD) (xDD := fun _ : ℝ => xDD) right hw
        HC.localDerivative.self_of_nhds HO.localDerivative.self_of_nhds HC.next HO.next).2
      rw [hD.eq_of_nhds,hD.deriv_eq,hDD.deriv]
      exact d8PhysicalBlend_jetCaps right hw HC.slope_le HO.slope_le HC.second_le HO.second_le
        (hGap hly hyr) (hSlopeGap hly hyr)

end Nuttall.DeficitI
