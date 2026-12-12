module

public import Nuttall.DeficitIAiryJumps
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity

/-! Matching on the endpoint circle in §8. The norm is the maximum absolute
row sum. All constants in the pointwise estimate are explicit, so the same
bound applies on a family of circles when the hypotheses hold uniformly. -/

@[expose] public section

namespace Nuttall.DeficitI.Airy

noncomputable section

open scoped Matrix.Norms.Operator

/-- At one trace of a point on the circle: outer model, weight half-power,
leading Airy factor and local exponential, respectively. Units keep track
of the exact inverses, including branch choices. -/
def parametrix (N F B T : Matˣ) (A : Mat) : Mat :=
  (N : Mat) * F * ↑B⁻¹ * A * ↑T⁻¹ * ↑F⁻¹

/-- Cancellation takes place before estimating norms; no norm of the
exponential or its inverse enters the result. -/
theorem matching_identity (N F B T : Matˣ) (A R : Mat)
    (hA : A = (B : Mat) * (1 + R) * T) :
    parametrix N F B T A * ↑N⁻¹ - 1 =
      (N : Mat) * ((F : Mat) * R * ↑F⁻¹) * ↑N⁻¹ := by
  rw [parametrix, hA]
  simp [mul_assoc, add_mul, mul_add]

private theorem norm_three (X Y Z : Mat) :
    ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- Boundary chart condition used for matching: `c * ρ ≤ ‖l‖` at the point.
The scalar Airy expansion is used at `ζ = q^(2/3) l`. -/
theorem scaled_remainder_bound {q ρ c C : ℝ} (hq : 0 < q) (hρ : 0 < ρ)
    (hc : 0 < c) (hC : 0 ≤ C) {l : ℂ} (hl : c * ρ ≤ ‖l‖) {R : Mat}
    (hR : ‖R‖ ≤ C / ‖((q ^ (2 / 3 : ℝ) : ℝ) : ℂ) * l‖ ^ (3 / 2 : ℝ)) :
    ‖R‖ ≤ C / (q * c ^ (3 / 2 : ℝ) * ρ ^ (3 / 2 : ℝ)) := by
  have hscale : (q ^ (2 / 3 : ℝ) * (c * ρ)) ^ (3 / 2 : ℝ) =
      q * c ^ (3 / 2 : ℝ) * ρ ^ (3 / 2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hq.le,
      Real.mul_rpow hc.le hρ.le]
    norm_num
    ring
  rw [← hscale]
  refine hR.trans (div_le_div_of_nonneg_left hC (by positivity) ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ q ^ (2 / 3 : ℝ))]
  gcongr

/-- Uniform auxiliary-ray matching at either boundary trace. The four
bounds are the outer-model estimates and the two bounded weight factors.
No assumption is made on the size of the exponential phase. -/
theorem endpoint_matching_bound (N F B T : Matˣ) (A R : Mat)
    (hA : A = (B : Mat) * (1 + R) * T)
    {q ρ c C K W : ℝ} (hq : 0 < q) (hρ : 0 < ρ) (hc : 0 < c) (hC : 0 ≤ C)
    {l : ℂ} (hl : c * ρ ≤ ‖l‖)
    (hR : ‖R‖ ≤ C / ‖((q ^ (2 / 3 : ℝ) : ℝ) : ℂ) * l‖ ^ (3 / 2 : ℝ))
    (hN : ‖(N : Mat)‖ ≤ K / ρ ^ (1 / 4 : ℝ))
    (hNi : ‖(↑N⁻¹ : Mat)‖ ≤ K / ρ ^ (1 / 4 : ℝ))
    (hF : ‖(F : Mat)‖ ≤ W) (hFi : ‖(↑F⁻¹ : Mat)‖ ≤ W) :
    ‖parametrix N F B T A * ↑N⁻¹ - 1‖ ≤
      (K ^ 2 * W ^ 2 * C / c ^ (3 / 2 : ℝ)) / (q * ρ ^ 2) := by
  have hW₀ := (norm_nonneg (F : Mat)).trans hF
  have hK₀ : 0 ≤ K := by
    have hp : 0 < ρ ^ (1 / 4 : ℝ) := by positivity
    rcases (div_nonneg_iff.mp ((norm_nonneg (N : Mat)).trans hN)) with h | h
    · exact h.1
    · exact False.elim ((not_le_of_gt hp) h.2)
  have hr := scaled_remainder_bound hq hρ hc hC hl hR
  have hp : ρ ^ (1 / 4 : ℝ) * ρ ^ (3 / 2 : ℝ) * ρ ^ (1 / 4 : ℝ) = ρ ^ 2 := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
    norm_num
  rw [matching_identity N F B T A R hA]
  calc
    _ ≤ ‖(N : Mat)‖ * ‖(F : Mat) * R * ↑F⁻¹‖ * ‖(↑N⁻¹ : Mat)‖ := norm_three _ _ _
    _ ≤ (K / ρ ^ (1 / 4 : ℝ)) *
        (W * (C / (q * c ^ (3 / 2 : ℝ) * ρ ^ (3 / 2 : ℝ))) * W) *
        (K / ρ ^ (1 / 4 : ℝ)) := by
      have hweight : ‖(F : Mat) * R * ↑F⁻¹‖ ≤
          W * (C / (q * c ^ (3 / 2 : ℝ) * ρ ^ (3 / 2 : ℝ))) * W :=
        (norm_three _ _ _).trans (by gcongr)
      gcongr
    _ = _ := by
      rw [← hp]
      ring

end

end Nuttall.DeficitI.Airy
