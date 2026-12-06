import Nuttall.LimitTwoForwardMatrix
import Nuttall.LimitTwoDeterminantConfluence

/-! Block confluence with stationary rows and columns. -/
namespace Nuttall.LimitTwo

open Filter Set Matrix Function
open scoped Topology fwdDiff

noncomputable def borderedSamples {n m u v : ℕ} (f : ℝ → ℝ) (a h : ℝ)
    (x : Fin u → ℝ) (y : Fin v → ℝ) :
    Matrix (Fin n ⊕ Fin u) (Fin m ⊕ Fin v) ℝ :=
  fromBlocks
    (Matrix.of fun i j => f (a + i.val • h + j.val • h))
    (Matrix.of fun i j => f (a + y j + i.val • h))
    (Matrix.of fun i j => f (a + x i + j.val • h))
    (Matrix.of fun i j => f (a + x i + y j))

noncomputable def borderedJets {n m u v : ℕ} (f : ℝ → ℝ) (a : ℝ)
    (x : Fin u → ℝ) (y : Fin v → ℝ) :
    Matrix (Fin n ⊕ Fin u) (Fin m ⊕ Fin v) ℝ :=
  fromBlocks
    (Matrix.of fun i j => iteratedDeriv (i.val+j.val) f a)
    (Matrix.of fun i j => iteratedDeriv i.val f (a + y j))
    (Matrix.of fun i j => iteratedDeriv j.val f (a + x i))
    (Matrix.of fun i j => f (a + x i + y j))

noncomputable def borderNormalize (n u : ℕ) (h : ℝ) :
    Matrix (Fin n ⊕ Fin u) (Fin n ⊕ Fin u) ℝ :=
  fromBlocks (forwardRowMatrix n h) 0 0 1

theorem borderNormalize_det_pos (n u : ℕ) {h : ℝ} (hh : 0 < h) :
    0 < (borderNormalize n u h).det := by
  simpa [borderNormalize, Matrix.det_fromBlocks_zero₁₂] using forwardRowMatrix_det_pos n hh

/-- Each block converges at the appropriate derivative order, with
stationary offsets contributing no derivative in their direction. -/
theorem tendsto_borderedNormalize_entries {n m u v : ℕ} {f : ℝ → ℝ}
    (hf : ∀ k : ℕ, ContDiff ℝ k f) (a : ℝ)
    (x : Fin u → ℝ) (y : Fin v → ℝ)
    (i : Fin n ⊕ Fin u) (j : Fin m ⊕ Fin v) :
    Tendsto (fun h : ℝ => (borderNormalize n u h * borderedSamples (n := n) (m := m) f a h x y *
      (borderNormalize m v h).transpose) i j) (𝓝[Ioi 0] 0)
      (𝓝 (borderedJets f a x y i j)) := by
  have he (h : ℝ) : borderNormalize n u h * borderedSamples (n := n) (m := m) f a h x y *
      (borderNormalize m v h).transpose =
      fromBlocks
        (Matrix.of fun i : Fin n => fun j : Fin m =>
          ((Δ_[h])^[i.val+j.val] f) a / h^(i.val+j.val))
        (Matrix.of fun i j => ((Δ_[h])^[i.val] f) (a + y j) / h^i.val)
        (Matrix.of fun i j => ((Δ_[h])^[j.val] f) (a + x i) / h^j.val)
        (Matrix.of fun i j => f (a + x i + y j)) := by
    simp only [borderNormalize, borderedSamples, fromBlocks_transpose, transpose_zero,
      transpose_one, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
    ext (i | i) (j | j)
    · simpa only [fromBlocks_apply₁₁, Matrix.of_apply] using rectangular_forwardRowMatrix n m h a f i j
    · simp only [fromBlocks_apply₁₂, Matrix.of_apply]
      rw [← forwardRowMatrix_mulVec n h (a + y j) f i]
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    · simp only [fromBlocks_apply₂₁, Matrix.of_apply]
      rw [← forwardRowMatrix_mulVec m h (a + x i) f j]
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      simp only [transpose_apply, Matrix.of_apply, mul_comm]
    · rfl
  simp_rw [he]
  cases i <;> cases j
  · exact tendsto_normalized_fwdDiff _ (hf _) _
  · exact tendsto_normalized_fwdDiff _ (hf _) _
  · exact tendsto_normalized_fwdDiff _ (hf _) _
  · exact tendsto_const_nhds

/-- With any fixed row and column order, the weak sign of the sampled
determinants passes to the bordered jet determinant. Equal lengths are
expressed by the two equivalences, not by an index cast in the entries. -/
theorem signed_borderedJets_nonneg {n m u v p : ℕ} {f : ℝ → ℝ}
    (hf : ∀ k : ℕ, ContDiff ℝ k f) (a s : ℝ)
    (x : Fin u → ℝ) (y : Fin v → ℝ)
    (er : Fin p ≃ Fin n ⊕ Fin u) (ec : Fin p ≃ Fin m ⊕ Fin v)
    (hs : ∀ᶠ h : ℝ in 𝓝[Ioi 0] 0,
      0 ≤ s * ((borderedSamples f a h x y).submatrix er ec).det) :
    0 ≤ s * ((borderedJets f a x y).submatrix er ec).det := by
  let L (h : ℝ) := (borderNormalize n u h).submatrix er er
  let R (h : ℝ) := (borderNormalize m v h).transpose.submatrix ec ec
  let M (h : ℝ) := (borderedSamples f a h x y).submatrix er ec
  have hp : ∀ᶠ h : ℝ in 𝓝[Ioi 0] 0, 0 < h := self_mem_nhdsWithin
  have hL : ∀ᶠ h : ℝ in 𝓝[Ioi 0] 0, 0 < (L h).det :=
    hp.mono fun _ hh => by
      change 0 < ((borderNormalize n u _).submatrix er er).det
      rw [Matrix.det_submatrix_equiv_self]
      exact borderNormalize_det_pos n u hh
  have hR : ∀ᶠ h : ℝ in 𝓝[Ioi 0] 0, 0 < (R h).det :=
    hp.mono fun h hh => by
      change 0 < ((borderNormalize m v h).transpose.submatrix ec ec).det
      rw [Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
      exact borderNormalize_det_pos m v hh
  refine signed_det_nonneg_of_entrywise_confluence (M := M) (L := L) (R := R)
    ?_ hs hL hR
  intro i j
  have he (h : ℝ) : (L h * M h * R h) i j =
      (borderNormalize n u h * borderedSamples (n:=n) (m:=m) f a h x y *
        (borderNormalize m v h).transpose) (er i) (ec j) := by
    simp only [L, M, R, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply]
  simp_rw [he, Matrix.submatrix_apply]
  exact tendsto_borderedNormalize_entries hf a x y (er i) (ec j)

noncomputable def borderNode {n u : ℕ} (a h : ℝ) (x : Fin u → ℝ) :
    Fin n ⊕ Fin u → ℝ :=
  Sum.elim (fun i => a/2 + i.val • h) (fun j => a/2 + x j)

/-- The order-independent identity between block samples and actual
positive-axis nodes (once those nodes are checked to be positive). -/
theorem borderedSamples_submatrix_nodes {n m u v p : ℕ} (f : ℝ → ℝ)
    (a h : ℝ) (x : Fin u → ℝ) (y : Fin v → ℝ)
    (er : Fin p ≃ Fin n ⊕ Fin u) (ec : Fin p ≃ Fin m ⊕ Fin v) :
    (borderedSamples f a h x y).submatrix er ec =
      Matrix.of (fun i j : Fin p =>
        f (borderNode a h x (er i) + borderNode a h y (ec j))) := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  cases er i <;> cases ec j <;>
    simp only [borderedSamples, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.of_apply, borderNode,
      Sum.elim_inl, Sum.elim_inr] <;> congr 1 <;> ring

/-- Sufficient hypotheses for applying a regularity inequality directly
to the mixed stationary/moving jet. They refer only to eventual order
and positivity of the original nodes. -/
theorem signed_borderedJets_nonneg_of_ordered_nodes {n m u v p : ℕ} {f : ℝ → ℝ}
    (hf : ∀ k : ℕ, ContDiff ℝ k f) (a s : ℝ)
    (x₀ : Fin u → ℝ) (y₀ : Fin v → ℝ)
    (er : Fin p ≃ Fin n ⊕ Fin u) (ec : Fin p ≃ Fin m ⊕ Fin v)
    (horder : ∀ᶠ h : ℝ in 𝓝[Ioi 0] 0,
      StrictMono (fun i => borderNode a h x₀ (er i)) ∧
      StrictMono (fun j => borderNode a h y₀ (ec j)) ∧
      (∀ i, 0 < borderNode a h x₀ (er i)) ∧
      (∀ j, 0 < borderNode a h y₀ (ec j)))
    (hs : ∀ x y : Fin p → ℝ, StrictMono x → StrictMono y →
      (∀ i, 0 < x i) → (∀ j, 0 < y j) →
      0 ≤ s * (Matrix.of fun i j : Fin p => f (x i + y j)).det) :
    0 ≤ s * ((borderedJets f a x₀ y₀).submatrix er ec).det := by
  apply signed_borderedJets_nonneg hf a s x₀ y₀ er ec
  filter_upwards [horder] with h hh
  rw [borderedSamples_submatrix_nodes]
  exact hs _ _ hh.1 hh.2.1 hh.2.2.1 hh.2.2.2

#print axioms borderNormalize_det_pos
#print axioms tendsto_borderedNormalize_entries
#print axioms signed_borderedJets_nonneg
#print axioms signed_borderedJets_nonneg_of_ordered_nodes

end Nuttall.LimitTwo
