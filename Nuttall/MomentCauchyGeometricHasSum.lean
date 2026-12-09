import Nuttall.MomentCauchyGeometricBoxes
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum

namespace Nuttall

open scoped BigOperators Topology
open Filter

def cauchyExponentEmbedding {ι : Type*} (N : ℕ) : (ι → Fin N) ↪ (ι → ℕ) :=
  ⟨fun e i => (e i).val,by
    intro e f H
    funext i
    exact Fin.ext (congrFun H i)⟩

def cauchyExponentBox (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    Finset (ι → ℕ) := Finset.univ.map (cauchyExponentEmbedding N)

theorem mem_cauchyExponentBox {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (e : ι → ℕ) :
    e ∈ cauchyExponentBox ι N ↔ ∀ i, e i<N := by
  classical
  constructor
  · intro H i
    obtain ⟨e',_,rfl⟩ := Finset.mem_map.mp H
    exact (e' i).isLt
  · intro H
    exact Finset.mem_map.mpr ⟨fun i => ⟨e i,H i⟩,Finset.mem_univ _,rfl⟩

theorem tendsto_cauchyExponentBox (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Tendsto (cauchyExponentBox ι) atTop atTop := by
  classical
  apply tendsto_atTop.2
  intro s
  refine eventually_atTop.2 ⟨s.sup (fun e => Finset.univ.sup e)+1,?_⟩
  intro N hN e he
  apply (mem_cauchyExponentBox e).mpr
  intro i
  have H := Finset.le_sup (f:=e) (Finset.mem_univ i)
  have J := Finset.le_sup (f:=fun a => Finset.univ.sup a) he
  omega

theorem cauchyExponentBox_sum {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (z : ι → R) (N : ℕ) :
    (∑ e ∈ cauchyExponentBox ι N, ∏ i, z i ^ e i) =
      ∑ e : ι → Fin N, ∏ i, z i ^ (e i).val := by
  rw [cauchyExponentBox,Finset.sum_map] <;> rfl

/-- Summing the matrix monomials is absolutely convergent whenever
each factor lies inside the unit disc. This analytic side of the
Cauchy identity does not require the matrix/tableau correspondence. -/
theorem cauchy_matrix_summable_norm {ι K : Type*} [Fintype ι]
    [NormedField K] (z : ι → K) (hz : ∀ i, ‖z i‖ < 1) :
    Summable (fun e : ι → ℕ => ‖∏ i, z i ^ e i‖) := by
  classical
  refine summable_of_sum_le (c := ∏ i, (1-‖z i‖)⁻¹) (fun _ => norm_nonneg _) ?_
  intro s
  let N := s.sup (fun e => Finset.univ.sup e)+1
  have H : s ⊆ cauchyExponentBox ι N := by
    intro e he
    apply (mem_cauchyExponentBox e).mpr
    intro i
    exact (Finset.le_sup (f:=e) (Finset.mem_univ i)).trans_lt
      (Nat.lt_succ_of_le (Finset.le_sup (f:=fun a => Finset.univ.sup a) he))
  calc
    _ ≤ ∑ e ∈ cauchyExponentBox ι N, ‖∏ i, z i ^ e i‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg H (fun _ _ _ => norm_nonneg _)
    _ = ∑ e : ι → Fin N, ∏ i, ‖z i‖ ^ (e i).val := by
      simp only [norm_prod,norm_pow,cauchyExponentBox_sum]
    _ ≤ _ := cauchy_geometric_box_le (fun i => ‖z i‖) (fun i => norm_nonneg _) hz N

theorem cauchy_matrix_hasSum {ι K : Type*} [Fintype ι] [NormedField K] [CompleteSpace K]
    (z : ι → K) (hz : ∀ i, ‖z i‖ < 1) :
    HasSum (fun e : ι → ℕ => ∏ i, z i ^ e i) (∏ i, (1-z i)⁻¹) := by
  classical
  refine hasSum_of_subseq_of_summable (cauchy_matrix_summable_norm z hz)
    (tendsto_cauchyExponentBox ι) ?_
  simpa only [cauchyExponentBox_sum] using tendsto_cauchy_geometric_boxes z hz

#print axioms cauchy_matrix_summable_norm
#print axioms cauchy_matrix_hasSum

end Nuttall
