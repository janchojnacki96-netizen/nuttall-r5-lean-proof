import Nuttall.ConfluentEvaluationLimit
import Nuttall.DeterminantRowIntegral
import Nuttall.PsiDerivativeTailIntegral
import Nuttall.SignedKernelCriterion

namespace Nuttall

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff Topology

private noncomputable def signedPsiJet (m j : ℕ) (s : ℝ) : ℝ :=
  (-1:ℝ)^j * iteratedDeriv j (psi m) s

private theorem signedPsiJet_contDiff (m j d : ℕ) : ContDiff ℝ d (signedPsiJet m j) := by
  unfold signedPsiJet
  apply contDiff_const.mul
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv' d j ((contDiff_psi m).of_le (by simp))

private theorem iteratedDeriv_signedPsiJet (m i j : ℕ) (s : ℝ) :
    iteratedDeriv i (signedPsiJet m j) s = (-1:ℝ)^j * iteratedDeriv (i+j) (psi m) s := by
  unfold signedPsiJet
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    iteratedDeriv_eq_iterate, Function.iterate_add_apply]

private theorem signedPsiJet_familyWronskian (m p : ℕ) (s : ℝ) :
    familyWronskian (fun j : Fin p => signedPsiJet m j.val) s =
      kernelMinorSign p * wronskian (psi m) p s := by
  let A : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun i j => iteratedDeriv (i.val+j.val) (psi m) s
  have h : (Matrix.of fun i j : Fin p => iteratedDeriv i.val (signedPsiJet m j.val) s) =
      Matrix.of (fun i j => (-1:ℝ)^j.val * A i j) := by
    ext i j
    exact iteratedDeriv_signedPsiJet m i.val j.val s
  rw [familyWronskian, h, Matrix.det_mul_row, kernelMinorSign, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => i), Finset.sum_range_id]
  all_goals rfl

private theorem signedPsiJet_eval_det_pos (m n : ℕ) {a : ℝ}
    (hW : ∀ p ≤ n+1, ∀ s > a, 0 < kernelMinorSign p * wronskian (psi m) p s)
    (u : Fin (n+1) → ℝ) (hu : StrictMono u) (hu₀ : ∀ i, a < u i) :
    0 < (Matrix.of (fun i j => signedPsiJet m j.val (u i))).det := by
  let B := u (Fin.last n) + 1
  have huB (i : Fin (n+1)) : u i ∈ Ioo a B := by
    refine ⟨hu₀ i, ?_⟩
    have hi := hu.monotone (Fin.le_last i)
    dsimp [B]
    linarith only [hi]
  refine det_eval_pos_of_familyWronskians (S := ∅) countable_empty
    (fun j => signedPsiJet m j.val) ?_ ?_ ?_ ?_ u hu huB (by simp)
  · intro j d _
    exact (signedPsiJet_contDiff m j.val d).contDiffOn
  · intro j d _
    have hd : ContDiff ℝ 1 (iteratedDeriv d (signedPsiJet m j.val)) := by
      rw [iteratedDeriv_eq_iterate]
      exact ContDiff.iterate_deriv' 1 d (signedPsiJet_contDiff m j.val (1+d))
    exact hd.contDiffOn.locallyLipschitzOn (convex_Ioo _ _)
  · intro j s _ _
    exact (signedPsiJet_contDiff m j.val n).contDiffAt
  · intro k hk s hs _
    change 0 < familyWronskian (fun j : Fin (k+1) => signedPsiJet m j.val) s
    rw [signedPsiJet_familyWronskian]
    exact hW (k+1) (by omega) s hs.1

/-- Strict Wronskian signs survive one integration, including at the
left endpoint of the interval. -/
theorem psi_succ_signed_wronskian_pos_on_closed_tail (m n : ℕ) {a t : ℝ} (ht : a ≤ t)
    (hW : ∀ p ≤ n+1, ∀ s ≥ a, 0 < kernelMinorSign p * wronskian (psi m) p s) :
    0 < kernelMinorSign (n+1) * wronskian (psi (m+1)) (n+1) t := by
  let f (j : Fin (n+1)) := signedPsiJet m j.val
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j =>
     Fin.lastCases 0 (fun k : Fin n => iteratedDeriv k.val (f j) t) i
  let z (s : ℝ) := (A.updateRow (Fin.last n) (fun j => f j s)).det
  have hupdate (row : Fin (n+1) → ℝ) :
      A.updateRow (Fin.last n) row =
        Matrix.of (fun i j => Fin.lastCases (row j) (fun k : Fin n => iteratedDeriv k.val (f j) t) i) := by
    ext i j
    refine Fin.lastCases ?_ (fun k : Fin n => ?_) i
    · simp
    · simp [A]
  have hf : ∀ j, ContDiff ℝ n (f j) := fun j => signedPsiJet_contDiff m j.val n
  have hnonneg (s : ℝ) (hs : t < s) : 0 ≤ z s := by
    dsimp [z]
    rw [hupdate]
    refine det_firstJets_lastValue_nonneg n f hf hs ?_
    intro u hu hu₀
    let g (δ : ℝ) := (Matrix.of fun i j => f j (u i+δ)).det
    have hcont : Continuous g := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      exact (hf j).continuous.comp (continuous_const.add continuous_id)
    have hpos : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 ≤ g δ := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ' : 0 < δ := hδ
      exact (signedPsiJet_eval_det_pos m n (fun p hp x hx => hW p hp x hx.le)
        (fun i => u i+δ) (fun i j hij => add_lt_add_of_lt_of_le (hu hij) le_rfl)
        (fun i => (ht.trans (hu₀ i)).trans_lt (lt_add_of_pos_right _ hδ'))).le
    have hlim : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (g 0)) :=
      hcont.continuousAt.continuousWithinAt
    simpa only [g, add_zero] using ge_of_tendsto hlim hpos
  have hjet : iteratedDeriv n z t = kernelMinorSign (n+1) * wronskian (psi m) (n+1) t := by
    dsimp [z]
    rw [iteratedDeriv_det_updateRow A (Fin.last n) f hf, hupdate, ← signedPsiJet_familyWronskian,
      familyWronskian]
    congr 1
    ext i j
    refine Fin.lastCases ?_ (fun k : Fin n => ?_) i <;> simp [f]
  have hI : ∀ j, IntegrableOn (f j) (Ioi t) := by
    intro j
    exact (integrableOn_iteratedDeriv_psi_Ioi m j.val t).const_mul _
  have hzpos : 0 < ∫ s in Ioi t, z s :=
    integral_Ioi_pos_of_iteratedDeriv_ne_zero (contDiff_det_updateRow A _ f hf)
      (integrable_det_updateRow A _ f hI) hnonneg (by rw [hjet]; exact (hW _ le_rfl _ ht).ne')
  change 0 < ∫ s in Ioi t, (A.updateRow (Fin.last n) (fun j => f j s)).det at hzpos
  rw [← det_updateRow_integral A (Fin.last n) f hI, hupdate] at hzpos
  let C : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j =>
    (-1:ℝ)^j.val * iteratedDeriv (i.val+j.val) (psi (m+1)) t
  have hm : (Matrix.of fun i j : Fin (n+1) =>
      Fin.lastCases (motive := fun _ => ℝ) (∫ s in Ioi t, f j s)
        (fun k : Fin n => iteratedDeriv k.val (f j) t) i) =
      Matrix.of (fun i j => Fin.lastCases (motive := fun _ => ℝ) (C 0 j)
        (fun k : Fin n => -C k.succ j) i) := by
    ext i j
    refine Fin.lastCases ?_ (fun k : Fin n => ?_) i
    · simp only [Matrix.of_apply, Fin.lastCases_last, f, signedPsiJet, C, Fin.val_zero, zero_add,
        integral_const_mul, iteratedDeriv_psi_succ_eq_integral_Ioi]
    · simp only [Matrix.of_apply, Fin.lastCases_castSucc, f, iteratedDeriv_signedPsiJet, C, Fin.val_succ]
      rw [show k.val+1+j.val = (k.val+j.val)+1 by omega, iteratedDeriv_succ_psi_succ]
      ring
  rw [hm, det_rotate_negated_rows] at hzpos
  rw [← signedPsiJet_familyWronskian]
  have hC : (Matrix.of fun i j : Fin (n+1) => iteratedDeriv i.val (signedPsiJet (m+1) j.val) t) = C := by
    ext i j
    exact iteratedDeriv_signedPsiJet (m+1) i.val j.val t
  rwa [familyWronskian, hC]

/-- Strict signs of the Wronskians on an open tail survive one integration. -/
theorem psi_succ_signed_wronskian_pos_on_tail (m n : ℕ) {a t : ℝ} (ht : a < t)
    (hW : ∀ p ≤ n+1, ∀ s > a, 0 < kernelMinorSign p * wronskian (psi m) p s) :
    0 < kernelMinorSign (n+1) * wronskian (psi (m+1)) (n+1) t :=
  psi_succ_signed_wronskian_pos_on_closed_tail m n (a := t) le_rfl
    (fun p hp s hs => hW p hp s (ht.trans_le hs))

theorem signRegularWronskians.succ_level {m r : ℕ} (h : signRegularWronskians m r) :
    signRegularWronskians (m+1) r := by
  intro p hp hpr t ht
  cases p with
  | zero => omega
  | succ n =>
    exact psi_succ_signed_wronskian_pos_on_closed_tail m n ht fun q hq s hs => by
      rcases Nat.eq_zero_or_pos q with rfl | hq₀
      · simp [kernelMinorSign, wronskian]
      · exact h q hq₀ (hq.trans hpr) s hs

theorem signRegularWronskians.mono_level {m n r : ℕ}
    (h : signRegularWronskians m r) (hmn : m ≤ n) : signRegularWronskians n r := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    simpa only [hm] using h
  | succ n ih =>
    by_cases hm : m = n+1
    · simpa only [hm] using h
    · exact (ih (by omega)).succ_level

#print axioms psi_succ_signed_wronskian_pos_on_closed_tail
#print axioms psi_succ_signed_wronskian_pos_on_tail

end Nuttall
