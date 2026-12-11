import Nuttall.DeficitIAiryActualPairedCircleTrace
import Nuttall.DeficitIPhysicalUpperExitCommonHTrace
import Mathlib.Topology.Instances.Matrix

/-! Reflect the ordinary upper P germ to the literal lower circle
field. No reflection of S, its coefficients, or H is assumed. -/
namespace Nuttall.DeficitI

open Complex Filter
open Nuttall.DeficitI.OuterReflection Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped ComplexConjugate Topology

noncomputable section

set_option autoImplicit false

/-- The actual lower P is B's pointwise reflection of the same
upper field. Its inverse inherits ordinary continuity at the
paired point from the genuine D7 reflected unit. -/
theorem actualD7LowerCircleValue_continuousAt_of_upper
    {q ρ κ ε c K W M a b d : ℝ} {χ χ' : ℝ→ℝ} {chart φ : ℂ→ℂ} {w : ℂ}
    (T : D7CircleTrace q ρ κ ε c K W M)
    (B : D7CircleBudget q ρ κ ε c K W M)
    (hValue : T.Pl=lowerParametrixReflection
      (actualD7UpperCircleValue q ρ a b d χ χ' chart φ) (conj w))
    (hP : ContinuousAt (actualD7UpperCircleValue q ρ a b d χ χ' chart φ) w) :
    let P := lowerParametrixReflection (actualD7UpperCircleValue q ρ a b d χ χ' chart φ)
    ContinuousAt P (conj w) ∧ ContinuousAt (fun z => (P z)⁻¹) (conj w) := by
  intro P
  let U := actualD7UpperCircleValue q ρ a b d χ χ' chart φ
  have hC : Tendsto (conj : ℂ→ℂ) (𝓝 (conj w)) (𝓝 w) := by
    simpa only [Complex.conj_conj] using Complex.continuous_conj.tendsto (conj w)
  have hUC : Tendsto (fun z => U (conj z)) (𝓝 (conj w)) (𝓝 (U w)) := hP.tendsto.comp hC
  have hMap : Continuous (fun M : Mat => M.map conj) :=
    continuous_id.matrix_map Complex.continuous_conj
  have hPl : ContinuousAt P (conj w) := by
    change Tendsto P (𝓝 (conj w)) (𝓝 (P (conj w)))
    rw [show P (conj w)=(U w).map conj from lowerParametrixReflection_at_conj U w]
    exact (hMap.tendsto _).comp hUC
  obtain ⟨V,hV⟩ := d7CircleUpper_isUnit T B
  have hUnit : IsUnit (P (conj w)) := by
    refine ⟨d7ReflectionUnit false V,?_⟩
    calc
      (d7ReflectionUnit false V : Mat) = d7Reflection false (d7CircleUpper T) := by
        rw [d7ReflectionUnit_val,hV]
      _ = T.Pl := by rw [T.hPl,d7CircleUpper]
      _ = P (conj w) := hValue
  have hdet : (P (conj w)).det≠0 := ((Matrix.isUnit_iff_isUnit_det (P (conj w))).1 hUnit).ne_zero
  exact ⟨hPl,(physical_matrix_inverse_continuousAt hdet).tendsto.comp hPl.tendsto⟩

end

#print axioms Nuttall.DeficitI.actualD7LowerCircleValue_continuousAt_of_upper

end Nuttall.DeficitI
