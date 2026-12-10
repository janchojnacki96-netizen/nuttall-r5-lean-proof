import Nuttall.DeficitILensHorizontalOverlap

/-!
Physical Euclidean separation of two lens graphs. One graph's Lipschitz
bound and the ordered gap at equal heights suffice. In particular this
does not identify the model Airy coordinate with the physical coordinate.
-/

namespace Nuttall.DeficitI.LensEuclideanSeparation

open Set
open Nuttall.DeficitI.LensHorizontalOverlap

noncomputable section

/-- A horizontal gap loses at most the factor `√(1 + A²)` when the two
heights are allowed to differ. Only the left graph needs to be Lipschitz.
The set of admissible heights need not itself be an interval. -/
theorem graph_distance_lower
    {Y : Set ℝ} {left right : ℝ → ℝ} {δ A : ℝ}
    (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (hgap : ∀ t ∈ Y, δ ≤ right t - left t)
    (hLip : ∀ t ∈ Y, ∀ u ∈ Y, |left t - left u| ≤ A * |t - u|)
    {y z : ℝ} (hy : y ∈ Y) (hz : z ∈ Y) :
    δ / Real.sqrt (1 + A ^ 2) ≤ dist (graphPoint right y) (graphPoint left z) := by
  let v := graphPoint right y - graphPoint left z
  have hre : v.re = right y - left z := by simp [v, graphPoint, Complex.sub_re, Complex.mul_re]
  have him : v.im = y - z := by simp [v, graphPoint, Complex.sub_im, Complex.mul_im]
  have hlinear : δ ≤ |v.re| + A * |v.im| := by
    calc
      δ ≤ right y - left y := hgap y hy
      _ = v.re + (left z - left y) := by rw [hre]; ring
      _ ≤ |v.re| + A * |v.im| := by
        rw [him]
        apply add_le_add (le_abs_self _)
        rw [abs_sub_comm y z]
        exact (le_abs_self _).trans (hLip z hz y hy)
  have hcauchy : (|v.re| + A * |v.im|)^2 ≤ (1 + A^2) * ‖v‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre2 : v.re * v.re = |v.re| ^ 2 := by rw [sq_abs, pow_two]
    have him2 : v.im * v.im = |v.im| ^ 2 := by rw [sq_abs, pow_two]
    rw [hre2, him2]
    nlinarith only [sq_nonneg (A * |v.re| - |v.im|)]
  have hsqrt : 0 < Real.sqrt (1 + A ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hprod : 0 ≤ Real.sqrt (1 + A ^ 2) * ‖v‖ := by positivity
  have hu : δ ≤ Real.sqrt (1 + A ^ 2) * ‖v‖ := by
    apply (sq_le_sq₀ hδ hprod).1
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + A ^ 2)]
    exact ((sq_le_sq₀ hδ (by positivity : 0 ≤ |v.re| + A * |v.im|)).2 hlinear).trans hcauchy
  rw [dist_eq_norm]
  exact (div_le_iff₀ hsqrt).2 (by simpa only [mul_comm] using hu)

/-- Oppositely signed physical displacements give the gap which is needed
for the Euclidean estimate. Both graphs are over the same base `χ`. -/
theorem shifted_graph_distance_lower
    {Y : Set ℝ} {χ dPlus dMinus : ℝ → ℝ} {s A : ℝ}
    (hs : 0 ≤ s) (hA : 0 ≤ A)
    (hPlus : ∀ t ∈ Y, s ≤ dPlus t) (hMinus : ∀ t ∈ Y, s ≤ -dMinus t)
    (hLip : ∀ t ∈ Y, ∀ u ∈ Y, |(χ t + dMinus t) - (χ u + dMinus u)| ≤ A * |t - u|)
    {y z : ℝ} (hy : y ∈ Y) (hz : z ∈ Y) :
    (2 * s) / Real.sqrt (1 + A^2) ≤ dist (shiftedPoint χ y (dPlus y)) (shiftedPoint χ z (dMinus z)) := by
  have hp (d : ℝ → ℝ) (t : ℝ) : graphPoint (fun u => χ u + d u) t = shiftedPoint χ t (d t) := by
    simp [graphPoint, shiftedPoint, Complex.ofReal_add]
    ring
  rw [← hp dPlus, ← hp dMinus]
  refine graph_distance_lower (by positivity) hA ?_ hLip hy hz
  intro t ht
  linarith only [hPlus t ht, hMinus t ht]

/-- On the fixed-width horizontal blend, the genuine level solutions give
both signs with the same lower magnitude. The estimate uses the upper
transverse derivative bound `M`, not the lower bound `m`. -/
theorem horizontalBlend_opposite_displacements
    {l L : ℂ → ℂ} {χ dPlus dMinus : ℝ → ℝ} {Y : Set ℝ}
    {σ η m M a w ρ c₁ y : ℝ}
    (B : HorizontalStrip l L χ Y σ η m M) (hy : y ∈ Y)
    (hρ : 0 < ρ) (hc₁ : 0 < c₁) (hw : 0 < w) (hwidth : c₁ * ρ ≤ m * η)
    (hSolPlus : dPlus y ∈ Icc (-η) η ∧ horizontalHeight l χ y (dPlus y) = σ * (sideSign true * (c₁ * ρ)))
    (hSolMinus : dMinus y ∈ Icc (-η) η ∧ horizontalHeight l χ y (dMinus y) = σ * (sideSign false * (c₁ * ρ))) :
    min (c₁ * ρ / M) ρ ≤ horizontalBlend a w ρ true dPlus y ∧
    min (c₁ * ρ / M) ρ ≤ -horizontalBlend a w ρ false dMinus y := by
  have hp := (horizontal_offset_existsUnique B hy hρ hc₁ hwidth true).2 _ hSolPlus.1 hSolPlus.2
  have hn := (horizontal_offset_existsUnique B hy hρ hc₁ hwidth false).2 _ hSolMinus.1 hSolMinus.2
  constructor
  · simpa [sideSign] using
      (horizontalBlend_bounds a w ρ _ _ true dPlus y hw hp.1 hp.2.1).1
  · simpa [sideSign] using
      (horizontalBlend_bounds a w ρ _ _ false dMinus y hw hn.1 hn.2.1).1

/-- Direct physical distance estimate for the actual horizontal blend.
The slope bound is for one blended physical graph (base plus offset). -/
theorem horizontalBlend_distance_lower
    {l L : ℂ → ℂ} {χ dPlus dMinus : ℝ → ℝ} {Y : Set ℝ}
    {σ η m M a w ρ c₁ A : ℝ}
    (B : HorizontalStrip l L χ Y σ η m M)
    (hρ : 0 < ρ) (hc₁ : 0 < c₁) (hw : 0 < w) (hwidth : c₁ * ρ ≤ m * η)
    (hSolPlus : ∀ t ∈ Y, dPlus t ∈ Icc (-η) η ∧
      horizontalHeight l χ t (dPlus t) = σ * (sideSign true * (c₁ * ρ)))
    (hSolMinus : ∀ t ∈ Y, dMinus t ∈ Icc (-η) η ∧
      horizontalHeight l χ t (dMinus t) = σ * (sideSign false * (c₁ * ρ)))
    (hA : 0 ≤ A)
    (hLip : ∀ t ∈ Y, ∀ u ∈ Y,
      |(χ t + horizontalBlend a w ρ false dMinus t) - (χ u + horizontalBlend a w ρ false dMinus u)| ≤
        A * |t - u|)
    {y z : ℝ} (hy : y ∈ Y) (hz : z ∈ Y) :
    (2 * min (c₁ * ρ / M) ρ) / Real.sqrt (1 + A^2) ≤
      dist (shiftedPoint χ y (horizontalBlend a w ρ true dPlus y))
        (shiftedPoint χ z (horizontalBlend a w ρ false dMinus z)) := by
  have hM : 0 < M := B.hm.trans_le B.hmM
  have hsign t ht := horizontalBlend_opposite_displacements
    (dPlus := dPlus) (dMinus := dMinus) (a := a) B ht hρ hc₁ hw hwidth (hSolPlus t ht) (hSolMinus t ht)
  exact shifted_graph_distance_lower (by positivity) hA
    (fun t ht => (hsign t ht).1) (fun t ht => (hsign t ht).2) hLip hy hz

/-- Near an endpoint, use actual physical displacements of the regraphed
endpoint pieces rather than constants. A convex interpolation preserves
the common positive order once both inputs have been shown to have it.
This makes no assertion about regraphing or sign in the endpoint chart. -/
theorem endpoint_blend_signed_lower
    (right : Bool) {θ central endpoint s₁ s₂ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hc : s₁ ≤ sideSign right * central)
    (he : s₂ ≤ sideSign right * endpoint) :
    min s₁ s₂ ≤ sideSign right * ((1 - θ) * central + θ * endpoint) := by
  calc
    min s₁ s₂ = (1 - θ) * min s₁ s₂ + θ * min s₁ s₂ := by ring
    _ ≤ (1 - θ) * (sideSign right * central) + θ * (sideSign right * endpoint) :=
      add_le_add
        (mul_le_mul_of_nonneg_left ((min_le_left s₁ s₂).trans hc) (sub_nonneg.mpr hθ₁))
        (mul_le_mul_of_nonneg_left ((min_le_right s₁ s₂).trans he) hθ₀)
    _ = _ := by ring

end
end Nuttall.DeficitI.LensEuclideanSeparation

#print axioms Nuttall.DeficitI.LensEuclideanSeparation.graph_distance_lower
#print axioms Nuttall.DeficitI.LensEuclideanSeparation.shifted_graph_distance_lower
#print axioms Nuttall.DeficitI.LensEuclideanSeparation.horizontalBlend_opposite_displacements
#print axioms Nuttall.DeficitI.LensEuclideanSeparation.horizontalBlend_distance_lower
#print axioms Nuttall.DeficitI.LensEuclideanSeparation.endpoint_blend_signed_lower
