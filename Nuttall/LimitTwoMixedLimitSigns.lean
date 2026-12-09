import Nuttall.LimitTwoBorderOrder

/-! The three mixed limits used by the strictness argument in §2, in
increasing-node order. -/
namespace Nuttall.LimitTwo

open Filter Set Matrix
open scoped Topology

/-- At one order, the weak sign of samples on positive increasing nodes. -/
def weakSampleSign (f : ℝ → ℝ) (s : ℝ) (p : ℕ) : Prop :=
  ∀ x y : Fin p → ℝ, StrictMono x → StrictMono y →
    (∀ i, 0 < x i) → (∀ j, 0 < y j) →
    0 ≤ s * (Matrix.of fun i j : Fin p => f (x i + y j)).det

private theorem eventually_positive_step : ∀ᶠ h : ℝ in 𝓝[Ioi 0] 0, 0 < h :=
  self_mem_nhdsWithin

private theorem eventually_grid_short (n : ℕ) {y : ℝ} (hy : 0 < y) :
    ∀ᶠ h : ℝ in 𝓝[Ioi 0] 0, (n : ℝ)*h < y := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have he : ∀ᶠ h : ℝ in 𝓝[Ioi 0] 0, h < y/((n : ℝ)+1) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hy hn))
  filter_upwards [eventually_positive_step, he] with h hh hhy
  have hp := (lt_div_iff₀ hn).mp hhy
  nlinarith

theorem signed_left_border_nonneg {f : ℝ → ℝ} (n : ℕ) {a x s : ℝ}
    (hf : ∀ k : ℕ, ContDiff ℝ k f) (ha : 0 < a) (hx : x < 0) (hax : -a/2 < x)
    (hs : weakSampleSign f s (n+1)) :
    0 ≤ s * ((borderedJets f a (fun _ => x) Fin.elim0).submatrix
      (fixedFirst n) (movingOnly (n+1))).det := by
  apply signed_borderedJets_nonneg_of_ordered_nodes hf a s _ _ (fixedFirst n) (movingOnly (n+1)) _ hs
  filter_upwards [eventually_positive_step] with h hh
  have hl := ordered_fixedFirst ha hh hx hax n
  have hr := ordered_movingOnly ha hh (n+1)
  exact ⟨hl.1, hr.1, hl.2, hr.2⟩

theorem signed_right_border_nonneg {f : ℝ → ℝ} (n : ℕ) {a y s : ℝ}
    (hf : ∀ k : ℕ, ContDiff ℝ k f) (ha : 0 < a) (hy : 0 < y)
    (hs : weakSampleSign f s (n+1)) :
    0 ≤ s * ((borderedJets f a (fun _ => y) Fin.elim0).submatrix
      (fixedLast n) (movingOnly (n+1))).det := by
  apply signed_borderedJets_nonneg_of_ordered_nodes hf a s _ _ (fixedLast n) (movingOnly (n+1)) _ hs
  filter_upwards [eventually_positive_step, eventually_grid_short n hy] with h hh hh'
  have hl := ordered_fixedLast ha hh hy hh'
  have hr := ordered_movingOnly ha hh (n+1)
  exact ⟨hl.1, hr.1, hl.2, hr.2⟩

theorem signed_cross_border_nonneg {f : ℝ → ℝ} (n : ℕ) {a x y s : ℝ}
    (hf : ∀ k : ℕ, ContDiff ℝ k f) (ha : 0 < a) (hx : x < 0) (hax : -a/2 < x)
    (hy : 0 < y) (hs : weakSampleSign f s (n+1)) :
    0 ≤ s * ((borderedJets f a (fun _ => x) (fun _ => y)).submatrix
      (fixedFirst n) (fixedLast n)).det := by
  apply signed_borderedJets_nonneg_of_ordered_nodes hf a s _ _ (fixedFirst n) (fixedLast n) _ hs
  filter_upwards [eventually_positive_step, eventually_grid_short n hy] with h hh hh'
  have hl := ordered_fixedFirst ha hh hx hax n
  have hr := ordered_fixedLast ha hh hy hh'
  exact ⟨hl.1, hr.1, hl.2, hr.2⟩

#print axioms signed_left_border_nonneg
#print axioms signed_right_border_nonneg
#print axioms signed_cross_border_nonneg

end Nuttall.LimitTwo
