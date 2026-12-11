import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic

/-! Exact ordinary radial restrictions of the piecewise H row.
No operator normal limit is used. -/
namespace Nuttall.DeficitI

open Filter Set
open scoped Matrix Topology

noncomputable section

set_option autoImplicit false

/-- Multiply the common ordinary S germ by its actual pointwise
inside and outside inverse fields. This gives the two respective
side limits, not continuity of H across the circle and not a
statement that the two values agree. The inputs are the existing
ordinary S and P/N-inverse continuity, not an assumed jump. -/
theorem physical_circle_H_radial_side_limits
    {S : ℂ→Fin 2→ℂ} {P N : ℂ→Matrix (Fin 2) (Fin 2) ℂ}
    {A w : ℂ} {ρ : ℝ}
    (hS : ContinuousAt S w)
    (hP : ContinuousAt (fun z => (P z)⁻¹) w)
    (hN : ContinuousAt (fun z => (N z)⁻¹) w) :
    let H (z : ℂ) := if ‖z-A‖<ρ then S z ᵥ* (P z)⁻¹ else S z ᵥ* (N z)⁻¹
    Tendsto H (𝓝[{z : ℂ | ‖z-A‖<ρ}] w) (𝓝 (S w ᵥ* (P w)⁻¹)) ∧
      Tendsto H (𝓝[{z : ℂ | ρ<‖z-A‖}] w) (𝓝 (S w ᵥ* (N w)⁻¹)) := by
  intro H
  let op := fun x : (Fin 2→ℂ)×Matrix (Fin 2) (Fin 2) ℂ => x.1 ᵥ* x.2
  have hOp : Continuous op := continuous_fst.matrix_vecMul continuous_snd
  have hPairP : Tendsto (fun z => (S z,(P z)⁻¹)) (𝓝 w) (𝓝 (S w,(P w)⁻¹)) :=
    hS.tendsto.prodMk_nhds hP.tendsto
  have hPairN : Tendsto (fun z => (S z,(N z)⁻¹)) (𝓝 w) (𝓝 (S w,(N w)⁻¹)) :=
    hS.tendsto.prodMk_nhds hN.tendsto
  have hInner : Tendsto (fun z => S z ᵥ* (P z)⁻¹) (𝓝 w) (𝓝 (S w ᵥ* (P w)⁻¹)) :=
    (hOp.tendsto _).comp hPairP
  have hOuter : Tendsto (fun z => S z ᵥ* (N z)⁻¹) (𝓝 w) (𝓝 (S w ᵥ* (N w)⁻¹)) :=
    (hOp.tendsto _).comp hPairN
  have hin : ∀ᶠ z in 𝓝[{z : ℂ | ‖z-A‖<ρ}] w, ‖z-A‖<ρ := self_mem_nhdsWithin
  have hout : ∀ᶠ z in 𝓝[{z : ℂ | ρ<‖z-A‖}] w, ρ<‖z-A‖ := self_mem_nhdsWithin
  have hEqP : (fun z => S z ᵥ* (P z)⁻¹) =ᶠ[𝓝[{z : ℂ | ‖z-A‖<ρ}] w] H := by
    filter_upwards [hin] with z hz
    simp only [H,if_pos hz]
  have hEqN : (fun z => S z ᵥ* (N z)⁻¹) =ᶠ[𝓝[{z : ℂ | ρ<‖z-A‖}] w] H := by
    filter_upwards [hout] with z hz
    simp only [H,if_neg hz.not_gt]
  exact ⟨(hInner.mono_left nhdsWithin_le_nhds).congr' hEqP,
    (hOuter.mono_left nhdsWithin_le_nhds).congr' hEqN⟩

end

#print axioms Nuttall.DeficitI.physical_circle_H_radial_side_limits

end Nuttall.DeficitI
