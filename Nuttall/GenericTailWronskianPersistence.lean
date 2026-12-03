import Nuttall.ConfluentEvaluationLimit
import Nuttall.DeterminantRowIntegral
import Nuttall.GenericTailJets
import Nuttall.SignedKernelCriterion

namespace Nuttall

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff Topology

private noncomputable def signedGenericJet (g : ℝ → ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  (-1:ℝ)^j * iteratedDeriv j g s

private theorem signedGenericJet_contDiff (g : ℝ → ℝ) (j d : ℕ)
    (hg : ContDiff ℝ ((d+j : ℕ) : ℕ∞ω) g) : ContDiff ℝ d (signedGenericJet g j) := by
  unfold signedGenericJet
  apply contDiff_const.mul
  rw [iteratedDeriv_eq_iterate]
  exact ContDiff.iterate_deriv' d j hg

private theorem iteratedDeriv_signedGenericJet (g : ℝ → ℝ) (i j : ℕ) (s : ℝ) :
    iteratedDeriv i (signedGenericJet g j) s = (-1:ℝ)^j * iteratedDeriv (i+j) g s := by
  unfold signedGenericJet
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    iteratedDeriv_eq_iterate, Function.iterate_add_apply]

private theorem signedGenericJet_familyWronskian (g : ℝ → ℝ) (p : ℕ) (s : ℝ) :
    familyWronskian (fun j : Fin p => signedGenericJet g j.val) s =
      kernelMinorSign p * wronskian g p s := by
  let A : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.of fun i j => iteratedDeriv (i.val+j.val) g s
  have h : (Matrix.of fun i j : Fin p => iteratedDeriv i.val (signedGenericJet g j.val) s) =
      Matrix.of (fun i j => (-1:ℝ)^j.val * A i j) := by
    ext i j
    exact iteratedDeriv_signedGenericJet g i.val j.val s
  rw [familyWronskian, h, Matrix.det_mul_row, kernelMinorSign, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => i), Finset.sum_range_id]
  all_goals rfl

private theorem signedGenericJet_eval_det_pos (g : ℝ → ℝ) (n : ℕ) {a : ℝ}
    (hg : ContDiff ℝ ((2*n : ℕ) : ℕ∞ω) g)
    (hW : ∀ p ≤ n+1, ∀ s > a, 0 < kernelMinorSign p * wronskian g p s)
    (u : Fin (n+1) → ℝ) (hu : StrictMono u) (hu₀ : ∀ i, a < u i) :
    0 < (Matrix.of (fun i j => signedGenericJet g j.val (u i))).det := by
  have hC (j d : ℕ) (hj : j ≤ n) (hd : d ≤ n) :
      ContDiff ℝ d (signedGenericJet g j) :=
    signedGenericJet_contDiff g j d (hg.of_le (by exact_mod_cast (show d+j ≤ 2*n by omega)))
  let B := u (Fin.last n) + 1
  have huB (i : Fin (n+1)) : u i ∈ Ioo a B := by
    refine ⟨hu₀ i, ?_⟩
    have hi := hu.monotone (Fin.le_last i)
    dsimp [B]
    linarith only [hi]
  refine det_eval_pos_of_familyWronskians (S := ∅) countable_empty
    (fun j => signedGenericJet g j.val) ?_ ?_ ?_ ?_ u hu huB (by simp)
  · intro j d hd
    exact (hC j.val d (by omega) (by omega)).contDiffOn
  · intro j d hd
    have hd' : ContDiff ℝ 1 (iteratedDeriv d (signedGenericJet g j.val)) := by
      rw [iteratedDeriv_eq_iterate]
      exact ContDiff.iterate_deriv' 1 d (hC j.val (1+d) (by omega) (by omega))
    exact hd'.contDiffOn.locallyLipschitzOn (convex_Ioo _ _)
  · intro j s _ _
    exact (hC j.val n (by omega) le_rfl).contDiffAt
  · intro k hk s hs _
    change 0 < familyWronskian (fun j : Fin (k+1) => signedGenericJet g j.val) s
    rw [signedGenericJet_familyWronskian]
    exact hW (k+1) (by omega) s hs.1

/-- Strict Wronskian signs survive one integration, including at the
left endpoint of the interval. -/
theorem genericTail_signed_wronskian_pos_on_closed_tail (g : ℝ → ℝ)
    (n : ℕ) {a t : ℝ} (ht : a ≤ t)
    (hg : ContDiff ℝ ((2*n : ℕ) : ℕ∞ω) g)
    (hIntegrable : ∀ j ≤ 2*n, IntegrableOn (iteratedDeriv j g) (Ici a))
    (hlim : ∀ j < 2*n, Tendsto (iteratedDeriv j g) atTop (𝓝 0))
    (hW : ∀ p ≤ n+1, ∀ s ≥ a, 0 < kernelMinorSign p * wronskian g p s) :
    0 < kernelMinorSign (n+1) * wronskian (genericTail g) (n+1) t := by
  have h0 : IntegrableOn g (Ici a) := by
    simpa only [iteratedDeriv_zero] using hIntegrable 0 (Nat.zero_le _)
  let f (j : Fin (n+1)) := signedGenericJet g j.val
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
  have hf : ∀ j, ContDiff ℝ n (f j) := fun j =>
    signedGenericJet_contDiff g j.val n
      (hg.of_le (by exact_mod_cast (show n+j.val ≤ 2*n by omega)))
  have hnonneg (s : ℝ) (hs : t < s) : 0 ≤ z s := by
    dsimp [z]
    rw [hupdate]
    refine det_firstJets_lastValue_nonneg n f hf hs ?_
    intro u hu hu₀
    let evalShift (δ : ℝ) := (Matrix.of fun i j => f j (u i+δ)).det
    have hcont : Continuous evalShift := by
      apply Continuous.matrix_det
      apply continuous_matrix
      intro i j
      exact (hf j).continuous.comp (continuous_const.add continuous_id)
    have hpos : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0 ≤ evalShift δ := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ' : 0 < δ := hδ
      exact (signedGenericJet_eval_det_pos g n hg (fun p hp x hx => hW p hp x hx.le)
        (fun i => u i+δ) (fun i j hij => add_lt_add_of_lt_of_le (hu hij) le_rfl)
        (fun i => (ht.trans (hu₀ i)).trans_lt (lt_add_of_pos_right _ hδ'))).le
    have hlim : Tendsto evalShift (𝓝[>] (0:ℝ)) (𝓝 (evalShift 0)) :=
      hcont.continuousAt.continuousWithinAt
    simpa only [evalShift, add_zero] using ge_of_tendsto hlim hpos
  have hjet : iteratedDeriv n z t = kernelMinorSign (n+1) * wronskian g (n+1) t := by
    dsimp [z]
    rw [iteratedDeriv_det_updateRow A (Fin.last n) f hf, hupdate, ← signedGenericJet_familyWronskian,
      familyWronskian]
    congr 1
    ext i j
    refine Fin.lastCases ?_ (fun k : Fin n => ?_) i <;> simp [f]
  have hI : ∀ j, IntegrableOn (f j) (Ioi t) := by
    intro j
    exact ((hIntegrable j.val (by omega)).mono_set
      (fun _ hx => ht.trans hx.le)).const_mul _
  have hzpos : 0 < ∫ s in Ioi t, z s :=
    integral_Ioi_pos_of_iteratedDeriv_ne_zero (contDiff_det_updateRow A _ f hf)
      (integrable_det_updateRow A _ f hI) hnonneg (by rw [hjet]; exact (hW _ le_rfl _ ht).ne')
  change 0 < ∫ s in Ioi t, (A.updateRow (Fin.last n) (fun j => f j s)).det at hzpos
  rw [← det_updateRow_integral A (Fin.last n) f hI, hupdate] at hzpos
  let C : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j =>
    (-1:ℝ)^j.val * iteratedDeriv (i.val+j.val) (genericTail g) t
  have hm : (Matrix.of fun i j : Fin (n+1) =>
      Fin.lastCases (motive := fun _ => ℝ) (∫ s in Ioi t, f j s)
        (fun k : Fin n => iteratedDeriv k.val (f j) t) i) =
      Matrix.of (fun i j => Fin.lastCases (motive := fun _ => ℝ) (C 0 j)
        (fun k : Fin n => -C k.succ j) i) := by
    ext i j
    refine Fin.lastCases ?_ (fun k : Fin n => ?_) i
    · simp only [Matrix.of_apply, Fin.lastCases_last, f, signedGenericJet, C, Fin.val_zero, zero_add,
        integral_const_mul, iteratedDeriv_genericTail_eq_integral ht hg.continuous h0 j.val
          (hg.of_le (by exact_mod_cast (show j.val ≤ 2*n by omega)))
          (hIntegrable j.val (by omega)) (fun k hk => hlim k (by omega))]
    · simp only [Matrix.of_apply, Fin.lastCases_castSucc, f, iteratedDeriv_signedGenericJet, C, Fin.val_succ]
      rw [show k.val+1+j.val = (k.val+j.val)+1 by omega, iteratedDeriv_genericTail_succ hg.continuous h0]
      ring
  rw [hm, det_rotate_negated_rows] at hzpos
  rw [← signedGenericJet_familyWronskian]
  have hC : (Matrix.of fun i j : Fin (n+1) => iteratedDeriv i.val (signedGenericJet (genericTail g) j.val) t) = C := by
    ext i j
    exact iteratedDeriv_signedGenericJet (genericTail g) i.val j.val t
  rwa [familyWronskian, hC]

#print axioms genericTail_signed_wronskian_pos_on_closed_tail

/-- Finite-rank strict-sign persistence of an absolutely integrable tail. -/
theorem genericTail_preserves_strict_wronskian_signs (g : ℝ → ℝ)
    (r : ℕ) (a : ℝ)
    (hg : ContDiff ℝ ((2*(r-1) : ℕ) : ℕ∞ω) g)
    (hIntegrable : ∀ j ≤ 2*(r-1), IntegrableOn (iteratedDeriv j g) (Ici a))
    (hlim : ∀ j < 2*(r-1), Tendsto (iteratedDeriv j g) atTop (𝓝 0))
    (hW : ∀ p, 1 ≤ p → p ≤ r → ∀ t ≥ a, 0 < kernelMinorSign p * wronskian g p t) :
    ∀ p, 1 ≤ p → p ≤ r → ∀ t ≥ a, 0 < kernelMinorSign p * wronskian (genericTail g) p t := by
  intro p hp hpr t ht
  cases p with
  | zero => omega
  | succ n =>
    have hn : 2*n ≤ 2*(r-1) := by omega
    refine genericTail_signed_wronskian_pos_on_closed_tail g n ht
      (hg.of_le (by exact_mod_cast hn)) (fun j hj => hIntegrable j (hj.trans hn))
      (fun j hj => hlim j (hj.trans_le hn)) ?_
    intro q hq s hs
    rcases Nat.eq_zero_or_pos q with rfl | hq'
    · simp [kernelMinorSign,wronskian]
    · exact hW q hq' (hq.trans hpr) s hs

#print axioms genericTail_preserves_strict_wronskian_signs


end Nuttall
