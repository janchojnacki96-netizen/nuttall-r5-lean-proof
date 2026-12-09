import Nuttall.LimitTwoForwardMatrix
import Nuttall.WronskianReduction
import Mathlib.Topology.Instances.Matrix

/-! Irrespective of node signs, a family Wronskian is the limit of
a row-normalized determinant of consecutive evaluations. -/
namespace Nuttall.LimitTwo
open Filter Matrix Set
open scoped fwdDiff Topology

noncomputable def familySample {p : ℕ} (f : Fin p → ℝ → ℝ) (u : Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j => f j (u i)

def equallySpaced (p : ℕ) (u h : ℝ) : Fin p → ℝ := fun i => u + i.val • h

theorem familySample_forward_entry {p : ℕ} (f : Fin p → ℝ → ℝ) (u h : ℝ) (i j : Fin p) :
    (forwardRowMatrix p h * familySample f (equallySpaced p u h)) i j =
      ((Δ_[h])^[i.val] (f j)) u / h^i.val := by
  rw [← forwardRowMatrix_mulVec p h u (f j) i]
  rfl

theorem tendsto_familySample_forward_det {p : ℕ} (f : Fin p → ℝ → ℝ) (u : ℝ)
    (hf : ∀ j (n : ℕ), ContDiff ℝ n (f j)) :
    Tendsto (fun h => (forwardRowMatrix p h * familySample f (equallySpaced p u h)).det)
      (𝓝[Ioi 0] 0) (𝓝 (familyWronskian f u)) := by
  let A : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j => iteratedDeriv i.val (f j) u
  have hmat : Tendsto (fun h => forwardRowMatrix p h * familySample f (equallySpaced p u h))
      (𝓝[Ioi 0] 0) (𝓝 A) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    simp only [A, Matrix.of_apply, familySample_forward_entry]
    exact tendsto_normalized_fwdDiff i.val (hf j _) u
  exact continuous_id.matrix_det.continuousAt.tendsto.comp hmat

theorem tendsto_equallySpaced (p : ℕ) (u : ℝ) :
    Tendsto (equallySpaced p u) (𝓝[Ioi 0] 0) (𝓝 (fun _ : Fin p => u)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have H : ContinuousAt (fun h : ℝ => u + (i.val:ℝ)*h) 0 :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
  simpa [equallySpaced, nsmul_eq_mul] using H.tendsto.mono_left nhdsWithin_le_nhds

#print axioms tendsto_familySample_forward_det
end Nuttall.LimitTwo
