import Nuttall.DeficitIAiryExitShift
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Complex.Basic

/-! Translating the actual upper jump into a common H trace requires
ordinary continuity of matrix inversion only at the two invertible
boundary values. The right shear order is kept throughout. -/
namespace Nuttall.DeficitI
open Complex Filter
open Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix
noncomputable section

private theorem physical_matrix_inverse_continuousAt
    {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N.det ≠ 0) :
    ContinuousAt (fun M : Matrix (Fin 2) (Fin 2) ℂ => M⁻¹) N := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  change ContinuousAt (fun z : ℂ => z⁻¹) N.det
  exact continuousAt_id.inv₀ hN

set_option maxHeartbeats 900000 in
theorem physical_upper_exit_common_H_trace
    {α : Type*} {west east : Filter α}
    {S : α → Matrix (Fin 1) (Fin 2) ℂ}
    {P : α → Matrix (Fin 2) (Fin 2) ℂ}
    {S₀ : Matrix (Fin 1) (Fin 2) ℂ} {P₀ : Matrix (Fin 2) (Fin 2) ℂ}
    {v : ℂ}
    (hdet : P₀.det ≠ 0)
    (hSplus : Tendsto S west (𝓝 (S₀*d7ExitShear v)))
    (hSminus : Tendsto S east (𝓝 S₀))
    (hPplus : Tendsto P west (𝓝 (P₀*d7ExitShear v)))
    (hPminus : Tendsto P east (𝓝 P₀)) :
    Tendsto (fun x => S x*(P x)⁻¹) west (𝓝 (S₀*P₀⁻¹)) ∧
    Tendsto (fun x => S x*(P x)⁻¹) east (𝓝 (S₀*P₀⁻¹)) := by
  let J := d7ExitShear v
  have hJ : J.det=1 := d7ExitShear_det v
  have hJD : IsUnit J.det := by rw [hJ]; exact isUnit_one
  have hp : (P₀*J).det ≠ 0 := by rw [Matrix.det_mul,hJ,mul_one]; exact hdet
  let inv : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun M => M⁻¹
  have hIw : Tendsto inv (𝓝 (P₀*J)) (𝓝 (P₀*J)⁻¹) :=
    physical_matrix_inverse_continuousAt hp
  have hIe : Tendsto inv (𝓝 P₀) (𝓝 P₀⁻¹) :=
    physical_matrix_inverse_continuousAt hdet
  have hJJ : J*J⁻¹=1 := Matrix.mul_nonsing_inv J hJD
  have hProduct : (S₀*J)*(P₀*J)⁻¹=S₀*P₀⁻¹ := by
    rw [Matrix.mul_inv_rev,← Matrix.mul_assoc,Matrix.mul_assoc S₀ J J⁻¹,hJJ,Matrix.mul_one]
  let op : Matrix (Fin 1) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ →
      Matrix (Fin 1) (Fin 2) ℂ := fun p => p.1*p.2
  have hop : Continuous op := continuous_fst.matrix_mul continuous_snd
  have hopw : Tendsto op (𝓝 (S₀*J,(P₀*J)⁻¹)) (𝓝 ((S₀*J)*(P₀*J)⁻¹)) :=
    hop.continuousAt
  have hope : Tendsto op (𝓝 (S₀,P₀⁻¹)) (𝓝 (S₀*P₀⁻¹)) := hop.continuousAt
  have hInvw : Tendsto (fun x => (P x)⁻¹) west (𝓝 (P₀*J)⁻¹) := hIw.comp hPplus
  have hInve : Tendsto (fun x => (P x)⁻¹) east (𝓝 P₀⁻¹) := hIe.comp hPminus
  have hPairw : Tendsto (fun x => (S x,(P x)⁻¹)) west (𝓝 (S₀*J,(P₀*J)⁻¹)) :=
    hSplus.prodMk_nhds hInvw
  have hPaire : Tendsto (fun x => (S x,(P x)⁻¹)) east (𝓝 (S₀,P₀⁻¹)) :=
    hSminus.prodMk_nhds hInve
  have hw : Tendsto (op ∘ fun x => (S x,(P x)⁻¹)) west (𝓝 ((S₀*J)*(P₀*J)⁻¹)) :=
    hopw.comp hPairw
  have he : Tendsto (op ∘ fun x => (S x,(P x)⁻¹)) east (𝓝 (S₀*P₀⁻¹)) :=
    hope.comp hPaire
  rw [hProduct] at hw
  exact ⟨hw,he⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_exit_common_H_trace
