import Nuttall.MomentRadiusDensityFromHeight
import Mathlib.Algebra.Order.Archimedean.Basic

namespace Nuttall

open Filter Set
open scoped Topology

/-- Zero-based coding of the endpoints of equal-radius groups. The
shift in the manuscript is one larger than the array index here. -/
def strictRadiusGap (R : ℕ → ℝ) (i : ℕ) : Prop := R i<R (i+1)

noncomputable def radiusGapRatio (R : ℕ → ℝ) (i : ℕ) : ℝ :=
  (R i/R (i+1))^2

theorem radiusGapRatio_lt_one {R : ℕ → ℝ} {i : ℕ}
    (hR : 0≤R i) (hgap : strictRadiusGap R i) :
    radiusGapRatio R i<1 := by
  have hpos : 0<R (i+1) := hR.trans_lt hgap
  unfold radiusGapRatio
  rw [div_pow]
  exact (div_lt_one (by positivity)).2 (pow_lt_pow_left₀ hgap hR (by decide))

/-- Once the determinant estimate is available for a strict-radius gap,
its finite order threshold gives eventual positivity at that shift.
The analytic Cauchy estimate is an explicit input, not a conclusion
of the counting argument. -/
theorem eventually_positive_at_strictRadiusGap
    (D : ℕ → ℕ → ℝ) (R M : ℕ → ℝ) {i : ℕ}
    (hR : 0≤R i) (hgap : strictRadiusGap R i)
    (hCauchy : ∀ r : ℕ, (12*M i)/(1-radiusGapRatio R i)^2 < (r:ℝ)+1 → 0<D (i+1) r) :
    ∃ r₀ : ℕ, ∀ r≥r₀, 0<D (i+1) r := by
  obtain ⟨r₀,hr₀⟩ := exists_nat_gt ((12*M i)/(1-radiusGapRatio R i)^2)
  refine ⟨r₀,fun r hr => hCauchy r ?_⟩
  have H : (r₀:ℝ)≤r := by exact_mod_cast hr
  linarith only [hr₀,H]

#print axioms radiusGapRatio_lt_one
#print axioms eventually_positive_at_strictRadiusGap

end Nuttall
