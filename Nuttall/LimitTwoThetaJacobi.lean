import Nuttall.LimitTwoNumericalRange
import Nuttall.LimitTwoTodaThetaBound
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! The actual Jacobi matrix of §9, with its eigenvalue strip and
Euclidean resolvent. Identification of the differential symbol with
the characteristic polynomial is kept as a separate obligation. -/
namespace Nuttall.LimitTwo
open Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator

noncomputable def jacobiRealDiagonal {q : ℕ} (β : ℕ → ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  diagonal (fun i => ((β i.val:ℝ):ℂ))

noncomputable def jacobiOffDiagonal {q : ℕ} (a : ℕ → ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j => if i.val+1=j.val then ((a j.val:ℝ):ℂ)
    else if j.val+1=i.val then ((a i.val:ℝ):ℂ) else 0

noncomputable def imaginaryJacobi {q : ℕ} (β a : ℕ → ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  jacobiRealDiagonal β+Complex.I • jacobiOffDiagonal a

private theorem sum_le_of_nearest_support {q : ℕ} (i : Fin q) (f : Fin q → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hf : ∀ j, 0 ≤ f j) (h : ∀ j, f j ≤ R)
    (hz : ∀ j, i.val+1 ≠ j.val → j.val+1 ≠ i.val → f j=0) :
    ∑ j, f j ≤ 2*R := by
  let S := (Finset.univ : Finset (Fin q)).filter (fun j => i.val+1=j.val)
  let T := (Finset.univ : Finset (Fin q)).filter (fun j => j.val+1=i.val)
  have hS : S.card ≤ 1 := Finset.card_le_one.2 (by
    intro a ha b hb
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    exact Fin.ext (by omega))
  have hT : T.card ≤ 1 := Finset.card_le_one.2 (by
    intro a ha b hb
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    exact Fin.ext (by omega))
  have hSum (U : Finset (Fin q)) (hU : U.card ≤ 1) : (∑ j ∈ U, f j) ≤ R := calc
    _ ≤ ∑ _ ∈ U, R := Finset.sum_le_sum fun j _ => h j
    _ = (U.card:ℝ)*R := by simp
    _ ≤ R := by
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hU) hR).trans_eq (one_mul _)
  have hTotal : (∑ j, f j) ≤ (∑ j ∈ S, f j)+(∑ j ∈ T, f j) := by
    simp only [S,T,Finset.sum_filter,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h₁ : i.val+1=j.val <;> by_cases h₂ : j.val+1=i.val
    · simp only [if_pos h₁,if_pos h₂]
      linarith only [hf j]
    · simp [h₁,h₂]
    · simp [h₁,h₂]
    · simp [h₁,h₂,hz j h₁ h₂]
  linarith only [hTotal,hSum S hS,hSum T hT]

/-- Each direction contributes at most one entry in a row and a column,
with no cyclic wraparound or edge assumptions. -/
theorem jacobiOffDiagonal_norm_le {q : ℕ} (a : ℕ → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ j : ℕ, 1 ≤ j → j < q → |a j| ≤ R) :
    ‖(jacobiOffDiagonal (q := q) a)‖ ≤ 2*R := by
  let B := jacobiOffDiagonal (q := q) a
  have h (i j : Fin q) : ‖B i j‖ ≤ R := by
    unfold B jacobiOffDiagonal
    simp only [Matrix.of_apply]
    split
    · rename_i hE
      simpa only [Complex.norm_real,Real.norm_eq_abs] using ha j.val (by omega) j.isLt
    · split
      · rename_i hE
        simpa only [Complex.norm_real,Real.norm_eq_abs] using ha i.val (by omega) i.isLt
      · simpa only [norm_zero] using hR
  have hz (i j : Fin q) (h₁ : i.val+1 ≠ j.val) (h₂ : j.val+1 ≠ i.val) :
      ‖B i j‖=0 := by simp [B,jacobiOffDiagonal,h₁,h₂]
  refine matrix_l2_opNorm_le_of_row_and_column_sums B (by linarith) ?_ ?_
  · intro i
    exact sum_le_of_nearest_support i (fun j => ‖B i j‖) hR
      (fun _ => norm_nonneg _) (h i) (hz i)
  · intro j
    exact sum_le_of_nearest_support j (fun i => ‖B i j‖) hR
      (fun _ => norm_nonneg _) (fun i => h i j) (fun i h₁ h₂ => hz i j h₂ h₁)

private theorem scalar_eq_complex_smul_one {q : ℕ} (z : ℂ) :
    Matrix.scalar (Fin q) z = z • (1 : Matrix (Fin q) (Fin q) ℂ) := by
  ext i j
  by_cases h : i=j <;> simp [Matrix.scalar,Matrix.diagonal_apply,h]

/-- The actual matrix characteristic roots satisfy the strip in (9.1);
arbitrarily large real diagonal entries do not affect this bound. -/
theorem imaginaryJacobi_charpoly_strip_resolvent {q : ℕ} (β a : ℕ → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (ha : ∀ j : ℕ, 1 ≤ j → j < q → |a j| ≤ R) :
    let J := imaginaryJacobi (q := q) β a
    (∀ z : ℂ, J.charpoly.eval z=0 → |z.im| ≤ 2*R) ∧
      (∀ z : ℂ, 2*R < |z.im| → IsUnit (z • 1-J).det ∧ ‖(z • 1-J)⁻¹‖ ≤ 1/(|z.im|-2*R)) := by
  intro J
  have hh : (jacobiRealDiagonal (q := q) β).IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    simp [IsSelfAdjoint]
  have H (z : ℂ) (hz : 2*R < |z.im|) : IsUnit (z • 1-J).det ∧
      ‖(z • 1-J)⁻¹‖ ≤ 1/(|z.im|-2*R) := by
    change IsUnit (z • 1-(jacobiRealDiagonal (q := q) β+Complex.I • jacobiOffDiagonal a)).det ∧ _
    simpa only [J,imaginaryJacobi, sub_add_eq_sub_sub] using
      matrix_resolvent_le_of_hermitian_realPart (jacobiRealDiagonal (q := q) β)
        (jacobiOffDiagonal a) hh (jacobiOffDiagonal_norm_le a hR ha) hz
  refine ⟨?_,H⟩
  intro z hz
  by_contra! h
  have U := (H z h).1
  rw [Matrix.eval_charpoly,scalar_eq_complex_smul_one] at hz
  exact U.ne_zero hz

/-- The leading k by k matrix of the level-2q Toda recurrence.
In particular k=q−1 retains the same full physical kernel, not
the kernel at level 2(q−1). -/
noncomputable def thetaJacobiPrefix (q k : ℕ) (t : ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  imaginaryJacobi
    (fun j => deriv (fun x => Real.log
      (signedThetaHankel (j+1) (2*q) x / signedThetaHankel j (2*q) x)) t)
    (fun j => Real.sqrt (signedThetaHankel (j-1) (2*q) t*signedThetaHankel (j+1) (2*q) t/
      (signedThetaHankel j (2*q) t)^2))

/-- The physical coefficients of the level-2q Toda recurrence. -/
noncomputable def thetaJacobi (q : ℕ) (t : ℝ) : Matrix (Fin q) (Fin q) ℂ :=
  thetaJacobiPrefix q q t

/-- Actual §9.1 for the matrix built from the genuine Toda coefficients,
under RR at the original level. This assertion refers to its charpoly
and does not identify that polynomial with the differential symbol. -/
theorem eventually_thetaJacobi_strip_resolvent_of_RR (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r > q+1, reverseSignRegular (psi (2*q)) r → ∀ t ∈ Ioc (0:ℝ) T,
        let R := C*(q:ℝ)/Real.log q
        let J := thetaJacobi q t
        (∀ z : ℂ, J.charpoly.eval z=0 → |z.im| ≤ 2*R) ∧
          (∀ z : ℂ, 2*R < |z.im| → IsUnit (z • 1-J).det ∧
            ‖(z • 1-J)⁻¹‖ ≤ 1/(|z.im|-2*R)) := by
  obtain ⟨C,hC,H⟩ := eventually_theta_todaRatios_le_of_RR T
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (2:ℕ)] with q Hq hq r hr hRR t ht R J
  have hq' : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlog : 0 < Real.log (q:ℝ) := Real.log_pos hq'
  have hR : 0 ≤ R := by unfold R; positivity
  have hR2 : R^2=C*(q:ℝ)^2/(Real.log q)^2 := by
    unfold R
    rw [div_pow,mul_pow,Real.sq_sqrt hC.le]
  unfold J thetaJacobi thetaJacobiPrefix
  apply imaginaryJacobi_charpoly_strip_resolvent _ _ hR
  intro j hj hjq
  rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_left hR,hR2]
  exact (Hq r hr hRR j hj hjq.le t ht).2

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.jacobiOffDiagonal_norm_le
#print axioms Nuttall.LimitTwo.imaginaryJacobi_charpoly_strip_resolvent
#print axioms Nuttall.LimitTwo.eventually_thetaJacobi_strip_resolvent_of_RR
