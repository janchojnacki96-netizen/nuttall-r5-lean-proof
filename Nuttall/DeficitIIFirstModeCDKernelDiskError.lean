import Nuttall.DeficitIICDDiagonal
import Nuttall.DeficitIIKernelJetError
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Complex Metric Set
open scoped Matrix
noncomputable section

/-- Two physical CD columns compared on the same pair of source-free
disks. Center errors alone suffice off diagonal; Cauchy's estimate on
the actual disks supplies the missing diagonal derivatives. -/
theorem c91_cd_kernel_error_of_two_disks
    (z : Fin 2 → ℂ) (U V : ℂ → Fin 2 → ℂ)
    {r C δ : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hgap : ∀ i j, i ≠ j → 1 ≤ ‖z j-z i‖)
    (hU : ∀ i k, DiffContOnCl ℂ (fun w => U w k) (ball (z i) r))
    (hV : ∀ i k, DiffContOnCl ℂ (fun w => V w k) (ball (z i) r))
    (hcen : ∀ i k, ‖U (z i) k‖ ≤ C ∧ ‖V (z i) k‖ ≤ C ∧
      ‖U (z i) k-V (z i) k‖ ≤ δ)
    (hbd : ∀ i k w, w ∈ sphere (z i) r → ‖U w k‖ ≤ C ∧ ‖V w k‖ ≤ C ∧
      ‖U w k-V w k‖ ≤ δ) :
    ∀ i j, ‖cdColumnKernel U (z i) (z j) - cdColumnKernel V (z i) (z j)‖ ≤
      4*(max C (C/r))*(max δ (δ/r)) := by
  let du (i k : Fin 2) := deriv (fun w => U w k) (z i)
  let dv (i k : Fin 2) := deriv (fun w => V w k) (z i)
  let J := max C (C/r)
  let η := max δ (δ/r)
  have hdu (i k : Fin 2) : ‖du i k‖ ≤ J :=
    (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hU i k)
      (fun w hw => (hbd i k w hw).1)).trans (le_max_right _ _)
  have hdv (i k : Fin 2) : ‖dv i k‖ ≤ J :=
    (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hV i k)
      (fun w hw => (hbd i k w hw).2.1)).trans (le_max_right _ _)
  have he (i k : Fin 2) : ‖du i k-dv i k‖ ≤ η := by
    have hu := (hU i k).differentiableOn.differentiableAt (ball_mem_nhds _ hr)
    have hv := (hV i k).differentiableOn.differentiableAt (ball_mem_nhds _ hr)
    change ‖deriv (fun w => U w k) (z i) - deriv (fun w => V w k) (z i)‖ ≤ η
    rw [← deriv_sub hu hv]
    exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr ((hU i k).sub (hV i k))
      (fun w hw => (hbd i k w hw).2.2)).trans (le_max_right _ _)
  have hJet := c11_kernel_jet_error z (U ∘ z) du (V ∘ z) dv J η
    (hC.trans (le_max_left _ _)) (hδ.trans (le_max_left _ _))
    (fun i k => (hcen i k).1.trans (le_max_left _ _)) hdu
    (fun i k => (hcen i k).2.1.trans (le_max_left _ _)) hdv
    (fun i k => (hcen i k).2.2.trans (le_max_left _ _)) he hgap
  intro i j
  have hdet (a b : Fin 2 → ℂ) : (c11Columns a b).det = cdColumnDet a b := by
    simp [c11Columns,cdColumnDet,Matrix.det_fin_two,Matrix.of_apply,mul_comm]
  by_cases hij : i = j
  · subst j
    simpa [c11JetMatrix,cdColumnKernel,hdet,du,dv,J,η] using hJet i i
  · have hne : z i ≠ z j := by
      intro hh
      have hh' := hgap i j hij
      rw [hh,sub_self,norm_zero] at hh'
      norm_num at hh'
    simpa [c11JetMatrix,cdColumnKernel,hdet,hij,hne,du,dv,J,η] using hJet i j

end
end Nuttall.DeficitII
