import Nuttall.DeficitICauchyRegularNodeAmbientFlux
import Nuttall.DeficitIActualCutCircleFiniteAngles

namespace Nuttall.DeficitI
open Set Metric Filter MeasureTheory
open scoped Topology
noncomputable section

/-- Ambient bank choice by the true physical Airy disk. Values at
original source contacts are omitted by zero totalization. -/
def actualRegularNodeBank {E : Type*} [Zero E]
    (S : Set ℂ) (A : ℂ) (ρ : ℝ) (Hi Ho : ℂ → E) (z : ℂ) : E := by
  classical
  exact if z ∈ S then 0 else if ‖z-A‖ < ρ then Hi z else Ho z

theorem actualRegularNodeBank_eq_inner_outer {E : Type*} [Zero E]
    {S : Set ℂ} {A z : ℂ} {ρ : ℝ} (Hi Ho : ℂ → E) (hOff : z ∉ S) :
    (‖z-A‖ < ρ → actualRegularNodeBank S A ρ Hi Ho z = Hi z) ∧
    (ρ < ‖z-A‖ → actualRegularNodeBank S A ρ Hi Ho z = Ho z) := by
  constructor
  · intro H
    simp only [actualRegularNodeBank,if_neg hOff,if_pos H]
  · intro H
    simp only [actualRegularNodeBank,if_neg hOff,if_neg (not_lt_of_ge H.le)]

/-- Small arc contribution for the actual radius-selected bank,
even on a full arc crossing the original source finitely often.
The zero totalization will be invisible after finite-angle excision. -/
theorem closingArcIntegral_actual_radius_bank_tends_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} {l : Filter ι} {Hi Ho : ℂ → E} {S : Set ℂ}
    {c w A : ℂ} {ρ : ℝ} {R α β : ι → ℝ} {L B : ℝ}
    (hc : c ≠ w) (hR : Tendsto R l (𝓝 0)) (hr : ∀ᶠ i in l, 0 < R i)
    (hSpan : ∀ᶠ i in l, |β i-α i| ≤ L)
    (hH : ∀ᶠ z in 𝓝 c, z ∉ S → ‖Hi z‖ ≤ B ∧ ‖Ho z‖ ≤ B) :
    Tendsto (fun i => closingArcIntegral (actualRegularNodeBank S A ρ Hi Ho)
      c w (R i) (α i) (β i)) l (𝓝 0) := by
  let H := actualRegularNodeBank S A ρ Hi Ho
  have hb : ∀ᶠ z in 𝓝 c, z ∉ (∅ : Set ℂ) → ‖H z‖ ≤ max B 0 ∧ ‖H z‖ ≤ max B 0 := by
    filter_upwards [hH] with z hz
    intro _
    suffices h : ‖H z‖ ≤ max B 0 by exact ⟨h,h⟩
    by_cases hS : z ∈ S
    · simp only [H,actualRegularNodeBank,if_pos hS,norm_zero]
      exact le_max_right _ _
    · by_cases hI : ‖z-A‖ < ρ
      · change ‖actualRegularNodeBank S A ρ Hi Ho z‖ ≤ max B 0
        rw [(actualRegularNodeBank_eq_inner_outer Hi Ho hS).1 hI]
        exact (hz hS).1.trans (le_max_left _ _)
      · have hO : H z=Ho z := by simp only [H,actualRegularNodeBank,if_neg hS,if_neg hI]
        rw [hO]
        exact (hz hS).2.trans (le_max_left _ _)
  simpa only [if_true] using
    (closingArcIntegral_regular_node_of_ambient_bank_bounds (Hinside := H) (Houtside := H)
      (S := (∅ : Set ℂ)) (fun _ => true) hc hR hr hSpan
      (Eventually.of_forall fun _ _ _ => not_mem_empty _) hb)

/-- Exact finite angular exceptional set for the two physical contacts:
both the original oriented source and the Airy boundary are removed.
No straight-ray or angular approximation is used. -/
theorem actual_regular_node_finite_bad_angles
    {S : Set ℂ} {c A : ℂ} {ρ r : ℝ}
    (hr : 0 < r) (hSource : (S ∩ sphere c r).Finite)
    (hCircle : (sphere c r ∩ sphere A ρ).Finite) :
    (Ico 0 (2*Real.pi) ∩ (cauchyCirclePoint c 1 r) ⁻¹' (S ∪ sphere A ρ)).Finite := by
  apply cauchyCircle_finite_contact_angles (by simp : ‖(1:ℂ)‖=1) hr
  have hS : {z : ℂ | ‖z-c‖=r} = sphere c r := by
    ext z
    simp only [mem_setOf_eq,mem_sphere,dist_eq_norm]
  rw [hS,union_inter_distrib_right,inter_comm (sphere A ρ)]
  exact hSource.union hCircle

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actualRegularNodeBank_eq_inner_outer
#print axioms Nuttall.DeficitI.closingArcIntegral_actual_radius_bank_tends_zero
#print axioms Nuttall.DeficitI.actual_regular_node_finite_bad_angles
