import Nuttall.DeficitICauchyCircleRayGeometry

/-! One upper regular-angle certificate can be used on the
reflected lower physical circle. The endpoint at angle 0 is
not moved out of the half-open parameter domain. -/
namespace Nuttall.DeficitI

open Complex Set
open scoped ComplexConjugate

noncomputable section

set_option autoImplicit false

/-- The actual D8 lower angular origin is −i, so reflection changes
the sign of the angle and keeps the actual upper angular origin. -/
theorem conj_cauchyD8LowerCircle_eq_upper_neg (a b ρ θ : ℝ) :
    conj (cauchyD8LowerCircle a b ρ θ)=cauchyD8UpperCircle a b ρ (-θ) := by
  have hc : conj (cauchyD8CircleCenter a (-b))=cauchyD8CircleCenter a b := by
    apply Complex.ext <;> simp [cauchyD8CircleCenter]
  simp only [cauchyD8LowerCircle,cauchyD8UpperCircle,cauchyCirclePoint,map_add,map_mul,
    map_neg,Complex.conj_I,neg_neg,hc,conj_circleMap_zero]

/-- Reflection of the true angular representative in one
half-open full turn; no duplicate 2π endpoint is introduced. -/
def d8ReflectCircleAngle (θ : ℝ) : ℝ :=
  if θ=0 then 0 else 2*Real.pi-θ

theorem d8ReflectCircleAngle_mem_turn
    {θ : ℝ} (hθ : θ∈Ico (0:ℝ) (2*Real.pi)) :
    d8ReflectCircleAngle θ∈Ico (0:ℝ) (2*Real.pi) := by
  by_cases hz : θ=0
  · rw [d8ReflectCircleAngle,if_pos hz]
    exact ⟨le_rfl,mul_pos (by norm_num) Real.pi_pos⟩
  have hp : 0<θ := lt_of_le_of_ne hθ.1 (fun H => hz H.symm)
  rw [d8ReflectCircleAngle,if_neg hz]
  exact ⟨by linarith only [hθ.2],by linarith only [hp]⟩

theorem d8ReflectCircleAngle_involutive_on_turn
    {θ : ℝ} (hθ : θ∈Ico (0:ℝ) (2*Real.pi)) :
    d8ReflectCircleAngle (d8ReflectCircleAngle θ)=θ := by
  by_cases hz : θ=0
  · simp [d8ReflectCircleAngle,hz]
  have hp : (2*Real.pi-θ)≠0 := (sub_pos.mpr hθ.2).ne'
  simp only [d8ReflectCircleAngle,if_neg hz,if_neg hp]
  ring

/-- Exact wrapped lower/upper correspondence under the same
actual D8 parameterization. -/
theorem conj_cauchyD8LowerCircle_eq_upper_reflect
    (a b ρ θ : ℝ) :
    conj (cauchyD8LowerCircle a b ρ θ)=cauchyD8UpperCircle a b ρ (d8ReflectCircleAngle θ) := by
  rw [conj_cauchyD8LowerCircle_eq_upper_neg]
  by_cases hz : θ=0
  · simp [d8ReflectCircleAngle,hz]
  rw [d8ReflectCircleAngle,if_neg hz,cauchyD8UpperCircle,cauchyD8UpperCircle,cauchyCirclePoint,cauchyCirclePoint]
  have hP := periodic_circleMap (0:ℂ) ρ (-θ)
  rw [show 2*Real.pi-θ=(-θ)+2*Real.pi by ring,hP]

/-- Reflect one *finite* upper exception set; a lower good angle
then invokes exactly the same upper physical certificate at
the reflected point. The predicate can include the already
checked actual P and paired D7 fields. This does not assert
that an upper exception set is already complete. -/
theorem d8LowerCircle_uses_upper_regular_angles
    {a b ρ : ℝ} {bad : Set ℝ} (hbad : bad.Finite)
    {Reg : ℂ→Prop}
    (hReg : ∀ θ∈Ico (0:ℝ) (2*Real.pi) \ bad, Reg (cauchyD8UpperCircle a b ρ θ)) :
    let lowerBad := d8ReflectCircleAngle '' bad
    lowerBad.Finite ∧
      ∀ θ∈Ico (0:ℝ) (2*Real.pi) \ lowerBad, Reg (conj (cauchyD8LowerCircle a b ρ θ)) := by
  intro lowerBad
  refine ⟨hbad.image _,?_⟩
  intro θ hθ
  rw [conj_cauchyD8LowerCircle_eq_upper_reflect]
  apply hReg
  refine ⟨d8ReflectCircleAngle_mem_turn hθ.1,?_⟩
  intro H
  exact hθ.2 ⟨d8ReflectCircleAngle θ,H,d8ReflectCircleAngle_involutive_on_turn hθ.1⟩

end

#print axioms Nuttall.DeficitI.conj_cauchyD8LowerCircle_eq_upper_reflect
#print axioms Nuttall.DeficitI.d8LowerCircle_uses_upper_regular_angles

end Nuttall.DeficitI
