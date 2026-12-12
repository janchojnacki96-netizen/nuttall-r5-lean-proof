import Nuttall.DeficitIPhysicalY2TipSplit

/-! The finite part of the same literal upward row is the joined-chart
integral, not the difference of two independently estimated banks. -/
namespace Nuttall.DeficitI

open Complex Set MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
open scoped Interval
noncomputable section

theorem physicalY2_local_joined_integrals
    {a b η : ℝ} {χ χ' : ℝ → ℝ} {P : Polynomial ℂ} {ω : ℂ → ℂ}
    {w : ℂ} (ε : Bool) (hη : 0 < η) (hηb : η < b)
    (hf : Integrable (fun y => physicalMomentDensity a b χ χ' P ω y /
      (physicalMomentPoint a b χ y - w))) :
    let c := if ε then b else -b
    let X := if ε then χ else fun _ : ℝ => a
    let Y := if ε then (fun _ : ℝ => a) else χ
    let J := if ε then χ' else fun _ : ℝ => 0
    let K := if ε then (fun _ : ℝ => 0) else χ'
    let F := fun z : ℂ => P.eval z * ω z
    (∫ y in Ioc (c-η) (c+η), physicalMomentDensity a b χ χ' P ω y /
        (physicalMomentPoint a b χ y - w)) =
      (∫ y in c-η..c, ((J y:ℂ)+I)*(F (cartPoint (X y) y)/(cartPoint (X y) y-w))) +
      (∫ y in c..c+η, ((K y:ℂ)+I)*(F (cartPoint (Y y) y)/(cartPoint (Y y) y-w))) := by
  intro c X Y J K F
  let f := fun y => physicalMomentDensity a b χ χ' P ω y /
      (physicalMomentPoint a b χ y - w)
  have hl : c-η ≤ c := by linarith
  have hr : c ≤ c+η := by linarith
  have hw : c-η ≤ c+η := hl.trans hr
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (a := c-η) (b := c))
    (hf.intervalIntegrable (a := c) (b := c+η))
  change (∫ y in Ioc (c-η) (c+η), f y) = _
  rw [← intervalIntegral.integral_of_le hw, ← hsplit]
  congr 1
  · apply intervalIntegral.integral_congr_Ioo_of_le hl
    intro y hy
    rcases hy with ⟨hy₁,hy₂⟩
    cases ε
    · have hy' : y ∉ Ioo (-b) b := fun h => (not_lt_of_ge h.1.le) hy₂
      simp [f,c,X,J,F,physicalMomentDensity,physicalMomentPoint,physicalMomentTangent,hy',mul_div_assoc,mul_assoc]
    · have hy' : y ∈ Ioo (-b) b := ⟨by change b-η < y at hy₁; linarith,
          by simpa [c] using hy₂⟩
      simp [f,c,X,J,F,physicalMomentDensity,physicalMomentPoint,physicalMomentTangent,hy',mul_div_assoc,mul_assoc]
  · apply intervalIntegral.integral_congr_Ioo_of_le hr
    intro y hy
    rcases hy with ⟨hy₁,hy₂⟩
    cases ε
    · have hy' : y ∈ Ioo (-b) b := ⟨by simpa [c] using hy₁,
          by change y < -b+η at hy₂; linarith⟩
      simp [f,c,Y,K,F,physicalMomentDensity,physicalMomentPoint,physicalMomentTangent,hy',mul_div_assoc,mul_assoc]
    · have hy' : y ∉ Ioo (-b) b := fun h => (not_lt_of_ge h.2.le) hy₁
      simp [f,c,Y,K,F,physicalMomentDensity,physicalMomentPoint,physicalMomentTangent,hy',mul_div_assoc,mul_assoc]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalY2_local_joined_integrals
