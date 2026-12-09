import Nuttall.LimitTwoCanonicalAnchor
import Mathlib.Order.Fin.Tuple
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A consecutive family and a family with exactly one omitted column
are sufficient for the two §7 Cramer expressions. No arbitrary-subset
induction or reordering of the selected columns is needed. -/

namespace Nuttall.LimitTwo

open Set MeasureTheory Matrix
open scoped BigOperators

/-- Only the signed evaluation determinant is compared. -/
noncomputable def canonicalEval {n : ℕ} (f : Fin n → ℝ → ℝ) (u : Fin n → ℝ) : ℝ :=
  (Matrix.of fun i j => f j (u i)).det

/-- The levels of an anchored canonical family satisfy a one-step
primitive identity on the common interval. The integrability is
required only for actual columns that occur within the given width. -/
def CanonicalPrimitiveData (f : ℕ → ℕ → ℝ → ℝ) (p : ℕ) (a b : ℝ) : Prop :=
  ∀ i j, i+(j+1) < p →
    IntervalIntegrable (f (i+1) j) volume a b ∧
    ∀ x ∈ Ioc a b, f i (j+1) x = f i 0 x * ∫ t in a..x, f (i+1) j t

noncomputable def canonicalPrimitiveBudget (p : ℕ) (E : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range p, ((p-i:ℕ):ℝ)*E i

private theorem canonicalPrimitiveBudget_succ (p : ℕ) (E : ℕ → ℝ) :
    canonicalPrimitiveBudget (p+1) E =
      ((p:ℝ)+1)*E 0 + canonicalPrimitiveBudget p (fun i => E (i+1)) := by
  unfold canonicalPrimitiveBudget
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.cast_add, Nat.cast_one, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show p+1-(i+1) = p-i by omega]

private theorem canonical_primitive_diff {a b x y : ℝ} {h : ℝ → ℝ}
    (hI : IntervalIntegrable h volume a b) (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    IntervalIntegrable h volume x y ∧
      (∫ t in x..y, h t) = (∫ t in a..y, h t)-(∫ t in a..x, h t) := by
  have hab := hax.trans (hxy.trans hyb)
  have hxy' : IntervalIntegrable h volume x y := by
    apply hI.mono_set
    simp only [uIcc_of_le hab, uIcc_of_le hxy]
    exact Icc_subset_Icc hax hyb
  have hax' : IntervalIntegrable h volume a x := by
    apply hI.mono_set
    simp only [uIcc_of_le hab, uIcc_of_le hax]
    exact Icc_subset_Icc le_rfl (hxy.trans hyb)
  refine ⟨hxy', ?_⟩
  have H := intervalIntegral.integral_add_adjacent_intervals hax' hxy'
  linarith only [H]

private theorem canonical_eval_present {n : ℕ} {a b : ℝ}
    (w : ℝ → ℝ) (next : Fin n → ℝ → ℝ)
    (u : Fin (n+1) → ℝ) (hmono : Monotone u) (hu : ∀ i, u i ∈ Ioc a b)
    (hw : ∀ i, w (u i) ≠ 0) (hI : ∀ j, IntervalIntegrable (next j) volume a b) :
    canonicalEval (Fin.cons (α := fun _ => ℝ → ℝ) w
      (fun j x => w x * ∫ t in a..x, next j t)) u =
      (∏ i, w (u i)) * ∫ x : Fin n → ℝ, canonicalEval next x
        ∂Measure.pi (fun i => volume.restrict (Ioc (u i.castSucc) (u i.succ))) := by
  let f : Fin (n+1) → ℝ → ℝ := Fin.cons w (fun j x => w x * ∫ t in a..x, next j t)
  have H (i j : Fin n) := canonical_primitive_diff (hI j) (hu i.castSucc).1.le
    (hmono (by simp [Fin.le_def])) (hu i.succ).2
  change (Matrix.of fun i j => f j (u i)).det = _
  apply det_eval_eq_prod_mul_integral f u next hmono (fun i => by simpa [f] using hw i)
  · exact fun i j => (H i j).1
  · intro i j
    simpa only [f, Fin.cons_succ, Fin.cons_zero, mul_div_cancel_left₀ _ (hw _)] using (H i j).2

private theorem canonical_eval_omitted_zero {n : ℕ} {a b : ℝ}
    (w : ℝ → ℝ) (next : Fin n → ℝ → ℝ)
    (u : Fin n → ℝ) (hmono : Monotone (Fin.cons (α := fun _ => ℝ) a u))
    (hu : ∀ i, u i ∈ Ioc a b)
    (hI : ∀ j, IntervalIntegrable (next j) volume a b) :
    canonicalEval (fun j x => w x * ∫ t in a..x, next j t) u =
      (∏ i, w (u i)) * ∫ x : Fin n → ℝ, canonicalEval next x
        ∂Measure.pi (fun i => volume.restrict
          (Ioc ((Fin.cons (α := fun _ => ℝ) a u) i.castSucc)
            ((Fin.cons (α := fun _ => ℝ) a u) i.succ))) := by
  let v : Fin (n+1) → ℝ := Fin.cons a u
  let g (j : Fin n) (x : ℝ) := ∫ t in a..x, next j t
  have hva (i : Fin (n+1)) : a ≤ v i := by
    refine Fin.cases (by simp [v]) (fun j => ?_) i
    simpa only [v, Fin.cons_succ] using (hu j).1.le
  have H (i j : Fin n) := canonical_primitive_diff (hI j) (hva i.castSucc)
    (hmono (show i.castSucc ≤ i.succ by simp [Fin.le_def]))
    (show v i.succ ≤ b by simpa only [v, Fin.cons_succ] using (hu i).2)
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => g j (u i)
  change (Matrix.of fun i j => w (u i)*A i j).det = _
  rw [Matrix.det_mul_column (fun i => w (u i)) A]
  congr 1
  exact det_eval_eq_integral_after_primitiveAnchor a g next u (by simp [g]) hmono
    (fun i j => (H i j).1) (fun i j => (H i j).2)

/-- The exact zero-based omitted-column step: inserting the anchor
keeps the number of free variables and eliminates the omission from
the next-level family. The sign of the determinant is unchanged. -/
theorem canonicalEval_drop_zero {n : ℕ} {a b : ℝ}
    (f : ℕ → ℝ → ℝ) (next : Fin n → ℝ → ℝ) (u : Fin n → ℝ)
    (hmono : Monotone (Fin.cons (α := fun _ => ℝ) a u))
    (hu : ∀ i, u i ∈ Ioc a b) (hI : ∀ j, IntervalIntegrable (next j) volume a b)
    (hP : ∀ j : Fin n, ∀ x ∈ Ioc a b,
      f ((0 : Fin (n+1)).succAbove j).val x = f 0 x * ∫ t in a..x, next j t) :
    canonicalEval (fun j : Fin n => f ((0 : Fin (n+1)).succAbove j).val) u =
      (∏ i, f 0 (u i)) * ∫ x : Fin n → ℝ, canonicalEval next x
        ∂Measure.pi (fun i => volume.restrict
          (Ioc ((Fin.cons (α := fun _ => ℝ) a u) i.castSucc)
            ((Fin.cons (α := fun _ => ℝ) a u) i.succ))) := by
  rw [show canonicalEval (fun j : Fin n => f ((0 : Fin (n+1)).succAbove j).val) u =
    canonicalEval (fun j x => f 0 x * ∫ t in a..x, next j t) u by
      unfold canonicalEval
      congr 1
      ext i j
      exact hP j _ (hu i)]
  exact canonical_eval_omitted_zero (f 0) next u hmono hu hI

/-- For a strictly positive omitted index, the leading column remains.
The smaller inner determinant omits the predecessor of that index. -/
theorem canonicalEval_drop_succ {n : ℕ} {a b : ℝ}
    (f : ℕ → ℝ → ℝ) (next : ℕ → ℝ → ℝ) (p : Fin (n+1))
    (u : Fin (n+1) → ℝ) (hmono : Monotone u)
    (hu : ∀ i, u i ∈ Ioc a b) (hf₀ : ∀ i, f 0 (u i) ≠ 0)
    (hI : ∀ j < n+1, IntervalIntegrable (next j) volume a b)
    (hP : ∀ j < n+1, ∀ x ∈ Ioc a b, f (j+1) x = f 0 x * ∫ t in a..x, next j t) :
    canonicalEval (fun j : Fin (n+1) => f (p.succ.succAbove j).val) u =
      (∏ i, f 0 (u i)) * ∫ x : Fin n → ℝ,
        canonicalEval (fun j : Fin n => next (p.succAbove j).val) x
        ∂Measure.pi (fun i => volume.restrict (Ioc (u i.castSucc) (u i.succ))) := by
  let g (j : Fin n) := next (p.succAbove j).val
  rw [show canonicalEval (fun j : Fin (n+1) => f (p.succ.succAbove j).val) u =
    canonicalEval (Fin.cons (α := fun _ => ℝ → ℝ) (f 0)
      (fun j x => f 0 x * ∫ t in a..x, g j t)) u by
      unfold canonicalEval
      congr 1
      ext i j
      refine Fin.cases (by simp) (fun k => ?_) j
      simpa only [Matrix.of_apply, Fin.succ_succAbove_succ, Fin.val_succ, Fin.cons_succ, g] using
        hP _ (p.succAbove k).isLt _ (hu i)]
  exact canonical_eval_present (f 0) g u hmono hu hf₀ (fun j => hI _ (p.succAbove j).isLt)

/-- One unomitted evaluation step, used after the omitted index
has reached zero. -/
theorem canonicalEval_full_succ {n : ℕ} {a b : ℝ}
    (f : ℕ → ℝ → ℝ) (next : ℕ → ℝ → ℝ) (u : Fin (n+1) → ℝ)
    (hmono : Monotone u) (hu : ∀ i, u i ∈ Ioc a b)
    (hf₀ : ∀ i, f 0 (u i) ≠ 0) (hI : ∀ j < n, IntervalIntegrable (next j) volume a b)
    (hP : ∀ j < n, ∀ x ∈ Ioc a b, f (j+1) x = f 0 x * ∫ t in a..x, next j t) :
    canonicalEval (fun j : Fin (n+1) => f j.val) u =
      (∏ i, f 0 (u i)) * ∫ x : Fin n → ℝ,
        canonicalEval (fun j : Fin n => next j.val) x
        ∂Measure.pi (fun i => volume.restrict (Ioc (u i.castSucc) (u i.succ))) := by
  rw [show canonicalEval (fun j : Fin (n+1) => f j.val) u =
    canonicalEval (Fin.cons (α := fun _ => ℝ → ℝ) (f 0)
      (fun (j : Fin n) x => f 0 x * ∫ t in a..x, next j.val t)) u by
      unfold canonicalEval
      congr 1
      ext i j
      refine Fin.cases (by simp) (fun k => ?_) j
      simpa only [Matrix.of_apply, Fin.val_succ, Fin.cons_succ] using hP k.val k.isLt _ (hu i)]
  exact canonical_eval_present (f 0) (fun j : Fin n => next j.val) u hmono hu hf₀
    (fun j => hI j.val j.isLt)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.canonicalEval_drop_zero
#print axioms Nuttall.LimitTwo.canonicalEval_drop_succ
#print axioms Nuttall.LimitTwo.canonicalEval_full_succ
