import Nuttall.EvaluationDeterminant
import Nuttall.ShiftCentralSlicePolynomial

/-! The missing branch of canonical reduction for an evaluation minor:
the lowest column was not selected. No sign inequality is used here. -/

namespace Nuttall.LimitTwo

open Set Matrix MeasureTheory Filter
open scoped BigOperators Topology

/-- The extra row and leading column leave an anchored determinant
unchanged. This is purely algebraic and works regardless of signs. -/
theorem det_eval_eq_anchor_matrix {n : ℕ} (a : ℝ)
    (g : Fin n → ℝ → ℝ) (u : Fin n → ℝ) (hzero : ∀ j, g j a = 0) :
    (Matrix.of fun (i j : Fin n) => g j (u i)).det =
      (Matrix.of fun (i j : Fin (n+1)) =>
        (Fin.cons (α := fun _ => ℝ → ℝ) (fun _ => 1) g) j
          ((Fin.cons (α := fun _ => ℝ) a u) i)).det := by
  let w : Fin (n+1) → ℝ := Fin.cons a u
  let f : Fin (n+1) → ℝ → ℝ := Fin.cons (fun _ => 1) g
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j => f j (w i)
  change _ = A.det
  symm
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hrow (j : Fin n) : A 0 j.succ = 0 := by
    simp only [A, Matrix.of_apply, f, w, Fin.cons_zero, Fin.cons_succ, hzero]
  have hsub : A.submatrix Fin.succ Fin.succ = Matrix.of (fun (i j : Fin n) => g j (u i)) := by
    ext i j
    simp only [A, Matrix.submatrix_apply, Matrix.of_apply, f, Fin.cons_succ, w]
  simp only [hrow, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero,
    pow_zero, one_mul, Fin.succAbove_zero, hsub]
  simp only [A, Matrix.of_apply, f, Fin.cons_zero, one_mul]

/-- Primitive version of the anchored step. The inner integrand
can be any family with the stipulated interval difference formula. -/
theorem det_eval_eq_integral_after_primitiveAnchor {n : ℕ} (a : ℝ)
    (g h : Fin n → ℝ → ℝ) (u : Fin n → ℝ)
    (hzero : ∀ j, g j a = 0)
    (horder : Monotone (Fin.cons (α := fun _ => ℝ) a u))
    (hI : ∀ (i j : Fin n), IntervalIntegrable (h j) volume
      ((Fin.cons (α := fun _ => ℝ) a u) i.castSucc)
      ((Fin.cons (α := fun _ => ℝ) a u) i.succ))
    (hFTC : ∀ (i j : Fin n), ∫ x in
      ((Fin.cons (α := fun _ => ℝ) a u) i.castSucc)..
      ((Fin.cons (α := fun _ => ℝ) a u) i.succ), h j x =
        g j ((Fin.cons (α := fun _ => ℝ) a u) i.succ) -
        g j ((Fin.cons (α := fun _ => ℝ) a u) i.castSucc)) :
    (Matrix.of fun (i j : Fin n) => g j (u i)).det =
      ∫ x : Fin n → ℝ, (Matrix.of fun (i j : Fin n) => h j (x i)).det
        ∂Measure.pi (fun i => volume.restrict
          (Ioc ((Fin.cons (α := fun _ => ℝ) a u) i.castSucc)
            ((Fin.cons (α := fun _ => ℝ) a u) i.succ))) := by
  let w : Fin (n+1) → ℝ := Fin.cons a u
  let f : Fin (n+1) → ℝ → ℝ := Fin.cons (fun _ => 1) g
  rw [det_eval_eq_anchor_matrix a g u hzero]
  change (Matrix.of fun (i j : Fin (n+1)) => f j (w i)).det = _
  simpa only [f, w, Fin.cons_zero, Finset.prod_const_one, one_mul] using
    (det_eval_eq_prod_mul_integral f w h horder (fun i => by simp [f]) hI
      (fun i j => by simpa only [f, w, Fin.cons_succ, Fin.cons_zero, div_one] using hFTC i j))

/-- Adjoining the normalized leading column 1 and an anchor row
preserves the evaluation minor because every selected function
is zero at the anchor. The consecutive-difference reduction then
uses as many free variables as the original minor. -/
theorem det_eval_eq_integral_after_anchor {n : ℕ} (a : ℝ)
    (g : Fin n → ℝ → ℝ) (u : Fin n → ℝ)
    (hzero : ∀ j, g j a = 0)
    (horder : Monotone (Fin.cons (α := fun _ => ℝ) a u))
    (hac : ∀ (i j : Fin n), AbsolutelyContinuousOnInterval (g j)
      ((Fin.cons (α := fun _ => ℝ) a u) i.castSucc)
      ((Fin.cons (α := fun _ => ℝ) a u) i.succ)) :
    (Matrix.of fun (i j : Fin n) => g j (u i)).det =
      ∫ x : Fin n → ℝ, (Matrix.of fun (i j : Fin n) => deriv (g j) (x i)).det
        ∂Measure.pi (fun i => volume.restrict
          (Ioc ((Fin.cons (α := fun _ => ℝ) a u) i.castSucc)
            ((Fin.cons (α := fun _ => ℝ) a u) i.succ))) :=
  det_eval_eq_integral_after_primitiveAnchor a g (fun j => deriv (g j)) u hzero horder
    (fun i j => (hac i j).intervalIntegrable_deriv)
    (fun i j => (hac i j).integral_deriv_eq_sub)

/-- The extension of the first-stage model quotient to u=0. Unlike the
raw ratio, the common vanishing power is already canceled. -/
noncomputable def canonicalInitialQuotient (n j : ℕ) (u : ℝ) : ℝ :=
  ((n.factorial:ℝ)/((n+j).factorial:ℝ))*u^j *
    (1-u/((n+j+1:ℕ):ℝ))/(1-u/((n+1:ℕ):ℝ))

theorem normalized_tailMomentWeight_eq_initialQuotient (n j : ℕ) {u : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1/3) :
    tailMomentWeight (n+j) u / tailMomentWeight n u = canonicalInitialQuotient n j u := by
  have H (k : ℕ) : tailMomentWeight k u =
      u^k/(k.factorial:ℝ)*(1-u/((k+1:ℕ):ℝ)) := by
    unfold tailMomentWeight
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    field_simp
    <;> ring
  have hN : 0 < 1-u/((n+1:ℕ):ℝ) := by
    have HN : 1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  rw [H, H, pow_add]
  unfold canonicalInitialQuotient
  field_simp [hu.ne', hN.ne']
  <;> ring

/-- On the common interval before the first positive theta knot, the
true and first-model normalized quotients have the same continuous
extension. Positive-index quotients vanish at zero, making the first
anchor reduction legitimate for the actual full and model families. -/
theorem canonical_initial_quotients_tendsto_zero (n j : ℕ) (hj : 0 < j) :
    Tendsto (fun u => tailMomentWeight (n+j) u / tailMomentWeight n u) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun u => shiftedMoment (n+j) u / shiftedMoment n u) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (canonicalInitialQuotient n j) 0 := by
    unfold canonicalInitialQuotient
    fun_prop (discharger := simp)
  have hc₀ : canonicalInitialQuotient n j 0 = 0 := by
    simp [canonicalInitialQuotient, zero_pow hj.ne']
  have ht : Tendsto (canonicalInitialQuotient n j) (𝓝[>] 0)
      (𝓝 (canonicalInitialQuotient n j 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
  rw [hc₀] at ht
  have hm : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ u ≤ 1/3 := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ) < 1/3 by norm_num)).filter_mono nhdsWithin_le_nhds] with u hu hu'
    exact ⟨hu,hu'.le⟩
  constructor
  · apply ht.congr'
    filter_upwards [hm] with u hu
    exact (normalized_tailMomentWeight_eq_initialQuotient n j hu.1 hu.2).symm
  · apply ht.congr'
    filter_upwards [hm] with u hu
    rw [shiftedMoment_eq_tailMomentWeight_on_small_interval _ hu.1 hu.2,
      shiftedMoment_eq_tailMomentWeight_on_small_interval _ hu.1 hu.2,
      normalized_tailMomentWeight_eq_initialQuotient _ _ hu.1 hu.2]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.det_eval_eq_integral_after_anchor

#print axioms Nuttall.LimitTwo.canonical_initial_quotients_tendsto_zero

#print axioms Nuttall.LimitTwo.det_eval_eq_integral_after_primitiveAnchor
