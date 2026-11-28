import Nuttall.FiniteSignVariationLimit
import Nuttall.Literature.VariationDiminishing
import Nuttall.ReverseKernelGridMinors

namespace Nuttall

open Filter Set
open scoped Topology ContDiff BigOperators Matrix

private theorem signVariations_le_length_sub_one (l : List ℝ) :
    l.signVariations ≤ l.length - 1 := by
  unfold List.signVariations
  apply Nat.sub_le_sub_right
  exact (List.destutter_sublist _ _).length_le.trans
    ((List.length_filter_le _ _).trans_eq (List.length_map _))

private theorem forwardDifference_eq_reversedKernel_mulVec {f : ℝ → ℝ} {m p : ℕ}
    (ts : Fin m → ℝ) (h : ℝ) :
    let A : Matrix (Fin m) (Fin (p+1)) ℝ :=
      Matrix.of (fun i j => f (ts i + (Fin.rev j).val • h))
    let v (j : Fin (p+1)) : ℝ := (((-1 : ℤ) ^ (p-(Fin.rev j).val) *
      (p.choose (Fin.rev j).val : ℤ)) : ℝ)
    A *ᵥ v = fun i => (fwdDiff h)^[p] f (ts i) := by
  funext i
  rw [Matrix.mulVec, dotProduct, fwdDiff_iter_eq_sum_shift]
  rw [← Fin.sum_univ_eq_sum_range]
  let g (j : Fin (p+1)) := ((-1 : ℤ) ^ (p-j.val) * (p.choose j.val : ℤ)) •
    f (ts i+j.val • h)
  calc
    _ = ∑ j : Fin (p+1), g (Fin.revPerm j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [g, zsmul_eq_mul, Fin.revPerm_apply, Matrix.of_apply, Int.cast_mul, Int.cast_pow, mul_comm]
    _ = ∑ j : Fin (p+1), g j := Equiv.sum_comp Fin.revPerm g

/-- Weak reverse sign regularity bounds the number of strict sign changes
of the derivative on every increasing positive sample of nonzero values. -/
theorem reverseSignRegular.derivative_signVariations_le {f : ℝ → ℝ} {r p m : ℕ}
    (hRR : reverseSignRegular f r) (hp : p < r) (hf : ContDiff ℝ p f)
    (ts : Fin m → ℝ) (ht : StrictMono ts) (ht₀ : ∀ i, 0 < ts i)
    (hnz : ∀ i, iteratedDeriv p f (ts i) ≠ 0) :
    (List.ofFn (fun i => iteratedDeriv p f (ts i))).signVariations ≤ p := by
  cases m with
  | zero => simp
  | succ m =>
    rw [List.ofFn_comp']
    apply derivative_signVariations_le_of_forwardDifference hf
    · intro t ht'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht'
      exact hnz i
    have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, h < ts i :=
      eventually_all.2 (fun i => (eventually_lt_nhds (ht₀ i)).filter_mono nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, hsmall] with h hh hts
    have hh₀ : 0 < h := hh
    let x (i : Fin (m+1)) := ts i - h
    let y (j : Fin (p+1)) := (j.val : ℝ) * h + h
    let A : Matrix (Fin (m+1)) (Fin (p+1)) ℝ :=
      Matrix.of (fun i j => f (ts i + (Fin.rev j).val • h))
    have hx : StrictMono x := fun _ _ h => sub_lt_sub_right (ht h) _
    have hy : StrictMono y := by
      intro i j hij
      simpa only [y, add_comm h] using add_lt_add_right (mul_lt_mul_of_pos_right (show (i.val : ℝ) < j.val by exact_mod_cast hij) hh₀) h
    have hA : Literature.RectangularTotallyNonnegative A := by
      intro q hq hmin rows cols hr hc
      have hmat : A.submatrix rows cols =
          Matrix.of (fun i j => f (x (rows i) + y (Fin.rev (cols j)))) := by
        ext i j
        change f (ts (rows i) + (Fin.rev (cols j)).val • h) = _
        have he : ts (rows i) + (Fin.rev (cols j)).val • h =
            x (rows i) + y (Fin.rev (cols j)) := by
          simp only [x, y, nsmul_eq_mul]
          ring
        rw [he, Matrix.of_apply]
      rw [hmat]
      exact reversedKernelGrid_minor_nonneg hRR hq
        (hmin.trans ((min_le_right _ _).trans (Nat.succ_le_of_lt hp)))
        x y hx hy (fun i => sub_pos.mpr (hts i))
        (fun j => add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hh₀.le) hh₀)
        rows cols hr hc
    let v (j : Fin (p+1)) : ℝ := (((-1 : ℤ) ^ (p-(Fin.rev j).val) *
      (p.choose (Fin.rev j).val : ℤ)) : ℝ)
    have he : A *ᵥ v = fun i => (fwdDiff h)^[p] f (ts i) :=
      forwardDifference_eq_reversedKernel_mulVec ts h
    rw [← List.ofFn_comp']
    rw [← he]
    exact (Literature.variationDiminishing (by omega) (by omega) hA v).trans
      (by simpa using signVariations_le_length_sub_one (List.ofFn v))

#print axioms reverseSignRegular.derivative_signVariations_le

end Nuttall
