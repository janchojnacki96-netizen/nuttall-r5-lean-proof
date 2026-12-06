import Nuttall.LimitTwoDeterminantConfluence
import Nuttall.LimitTwoForwardMatrix

/-! Weak signed Hankel minors from equal-step ordered sample matrices. -/

namespace Nuttall.LimitTwo

open Filter Set
open scoped Topology
open Function

theorem signed_hankel_nonneg_of_sampled {f : ℝ → ℝ} (n : ℕ) (a s : ℝ)
    (hf : ∀ k : ℕ, ContDiff ℝ k f)
    (hs : ∀ᶠ h : ℝ in 𝓝[Ioi 0] 0,
      0 ≤ s * (Matrix.of fun i j : Fin n => f (a + i.val • h + j.val • h)).det) :
    0 ≤ s * (Matrix.of fun i j : Fin n => iteratedDeriv (i.val+j.val) f a).det := by
  let T (h : ℝ) := forwardRowMatrix n h
  let M (h : ℝ) := Matrix.of fun i j : Fin n => f (a + i.val • h + j.val • h)
  let A := Matrix.of fun i j : Fin n => iteratedDeriv (i.val+j.val) f a
  change 0 ≤ s * A.det
  have hp : ∀ᶠ h : ℝ in 𝓝[Ioi 0] 0, 0 < h := self_mem_nhdsWithin
  have hL : ∀ᶠ h : ℝ in 𝓝[Ioi 0] 0, 0 < (T h).det :=
    hp.mono fun _ hh => forwardRowMatrix_det_pos n hh
  have hR : ∀ᶠ h : ℝ in 𝓝[Ioi 0] 0, 0 < ((T h).transpose).det :=
    hL.mono fun h hh => by rwa [Matrix.det_transpose]
  refine signed_det_nonneg_of_entrywise_confluence (M := M) (L := T)
    (R := fun h => (T h).transpose) ?_ hs hL hR
  intro i j
  have he (h : ℝ) : (T h * M h * (T h).transpose) i j =
      ((fwdDiff h)^[i.val+j.val] f) a / h^(i.val+j.val) :=
    double_forwardRowMatrix n h a f i j
  simp_rw [he]
  exact tendsto_normalized_fwdDiff (i.val+j.val) (hf _) a

/-- For a smooth additive kernel the weak sign on positive increasing
nodes implies the weak sign of its Hankel jet at any positive point. Only
equal row and column nodes are needed for this pure minor. -/
theorem signed_hankel_nonneg_of_ordered_nodes {f : ℝ → ℝ} (n : ℕ) {a : ℝ}
    (ha : 0 < a) (s : ℝ) (hf : ∀ k : ℕ, ContDiff ℝ k f)
    (hs : ∀ x : Fin n → ℝ, StrictMono x → (∀ i, 0 < x i) →
      0 ≤ s * (Matrix.of fun i j : Fin n => f (x i + x j)).det) :
    0 ≤ s * (Matrix.of fun i j : Fin n => iteratedDeriv (i.val+j.val) f a).det := by
  apply signed_hankel_nonneg_of_sampled n a s hf
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with h hh
  have hh' : 0 < h := hh
  let x (i : Fin n) : ℝ := a/2 + i.val • h
  have hx : StrictMono x := by
    intro i j hij
    change i.val < j.val at hij
    have hc : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    simpa [x, nsmul_eq_mul] using mul_lt_mul_of_pos_right hc hh'
  have hx0 (i : Fin n) : 0 < x i := by
    exact add_pos_of_pos_of_nonneg (by positivity) (nsmul_nonneg hh'.le _)
  have he : (Matrix.of fun i j : Fin n => f (a + i.val • h + j.val • h)) =
      (Matrix.of fun i j : Fin n => f (x i + x j)) := by
    ext i j
    simp only [Matrix.of_apply, x]
    congr 1
    ring
  rw [he]
  exact hs x hx hx0

#print axioms signed_hankel_nonneg_of_sampled
#print axioms signed_hankel_nonneg_of_ordered_nodes

end Nuttall.LimitTwo
