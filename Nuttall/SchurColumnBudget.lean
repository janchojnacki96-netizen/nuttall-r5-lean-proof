import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace Nuttall

open scoped BigOperators

/-- A bound for the squared norm of a weighted sum of coupling columns,
after bounding each contributing mode separately. -/
theorem sum_sq_weighted_schur_columns {ι κ : Type*} [Fintype κ]
    (I : Finset ι) (G : κ → ℝ) (V : ι → κ → ℝ) (w B : ι → ℝ)
    {g : ℝ} (hg : 0 ≤ g) (hG : (∑ i, (G i)^2) ≤ g^2)
    (hw : ∀ n ∈ I, 0 ≤ w n) (hB : ∀ n ∈ I, 0 ≤ B n)
    (hV : ∀ n ∈ I, (∑ i, (V n i)^2) ≤ (B n)^2) :
    (∑ i, (G i+∑ n ∈ I, w n*V n i)^2) ≤ (g+∑ n ∈ I, w n*B n)^2 := by
  let G' : EuclideanSpace ℝ κ := WithLp.toLp 2 G
  let V' (n : ι) : EuclideanSpace ℝ κ := WithLp.toLp 2 (V n)
  let T := G'+∑ n ∈ I, w n • V' n
  have hG' : ‖G'‖ ≤ g := by
    apply (sq_le_sq₀ (norm_nonneg _) hg).mp
    simpa [EuclideanSpace.real_norm_sq_eq,G'] using hG
  have hV' (n : ι) (hn : n ∈ I) : ‖V' n‖ ≤ B n := by
    apply (sq_le_sq₀ (norm_nonneg _) (hB n hn)).mp
    simpa [EuclideanSpace.real_norm_sq_eq,V'] using hV n hn
  have hT : ‖T‖ ≤ g+∑ n ∈ I, w n*B n := by
    refine (norm_add_le _ _).trans (add_le_add hG' ((norm_sum_le _ _).trans ?_))
    apply Finset.sum_le_sum
    intro n hn
    rw [norm_smul,Real.norm_of_nonneg (hw n hn)]
    exact mul_le_mul_of_nonneg_left (hV' n hn) (hw n hn)
  have he (i : κ) : T i = G i+∑ n ∈ I, w n*V n i := by
    simp [T,G',V',WithLp.ofLp_sum,Finset.sum_apply,smul_eq_mul]
  simpa only [EuclideanSpace.real_norm_sq_eq,he] using
    pow_le_pow_left₀ (norm_nonneg _) hT 2

theorem sum_sq_schur_restrict {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (f : κ → ℝ) :
    (∑ i : ι, (f (e i))^2) ≤ ∑ j : κ, (f j)^2 := by
  classical
  exact Finset.sum_le_sum_of_injOn e e.injective.injOn
    (Finset.image_subset_iff.mpr fun _ _ => Finset.mem_univ _)
    (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)

#print axioms sum_sq_weighted_schur_columns

end Nuttall
