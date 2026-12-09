import Nuttall.LimitTwoModeCofactorBudgetAsymptotic

/-! Signs of the first actual cofactor needed for the scalar in §7. -/

namespace Nuttall.LimitTwo

open Set Filter MeasureTheory Matrix
open scoped BigOperators

private theorem modeInverseElementary_one {P : ℕ} (u : Fin P → ℝ) :
    modeInverseElementary u 1 = ∑ i : Fin P, (u i)⁻¹ := by
  unfold modeInverseElementary
  rw [Finset.powersetCard_one, Finset.sum_map]
  simp

private theorem modeInverseElementary_zero {P : ℕ} (u : Fin P → ℝ) :
    modeInverseElementary u 0 = 1 := by simp [modeInverseElementary]

/-- On the cube the first nonconstant signed cofactor dominates the base.
The recurrence is used before ever dividing by a cofactor. -/
theorem modeCofactorSignedDensity_one_ge_base {P n : ℕ} (hP : 0 < P) (hn : 0 < n)
    {X B : ℝ} (hB : 0 < B) (hcut : B ≤ ((n+P+1:ℕ):ℝ)/4*Real.exp (-2))
    (hLB : 2*B ≤ ((n:ℝ)+1)*(P:ℝ)) (u : Fin P → ℝ)
    (hu₀ : ∀ i, 0 ≤ u i) (huB : ∀ i, u i ≤ B) :
    modeCofactorSignedDensity X n (0 : Fin (P+1)) u ≤
      modeCofactorSignedDensity X n (⟨0,hP⟩ : Fin P).succ u := by
  by_cases hu : ∀ i, u i ≠ 0
  · obtain ⟨hA, hH, _⟩ := fullGammaInverseMoment_ratio u hB.le hu₀ huB n hcut
    let α := polyGammaIntegral 0 (nodePolynomial u) n / polyGammaIntegral 0 (nodePolynomial u) (n+1)
    let j : Fin P := ⟨0,hP⟩
    let V := (vandermonde fun i => Real.exp (4*u i)).det *
      ∏ i : Fin P, Real.exp (5*u i-X*Real.exp (4*u i))
    have hj : j.castSucc = (0 : Fin (P+1)) := by ext; rfl
    have H := physicalOmittedModeMinor_adjacent_sum u n hu hA.ne' j
    simp only [j, Fin.val_mk, add_zero, hj, modeInverseElementary_zero, mul_one] at H
    change physicalOmittedModeMinor u n j.succ + physicalOmittedModeMinor u n 0 =
      physicalOmittedModeMinor u n 0 * ((n+1).factorial : ℝ) / (n.factorial:ℝ) *
        (modeInverseElementary u 1 + α) at H
    have heq : ((n+1).factorial:ℝ)/(n.factorial:ℝ) = (n:ℝ)+1 := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        mul_div_cancel_right₀ _ (by positivity : (n.factorial:ℝ) ≠ 0)]
    rw [mul_div_assoc, heq] at H
    have hz : 0 ≤ modeCofactorSignedDensity X n (0 : Fin (P+1)) u :=
      modeCofactorSignedDensity_zero_nonneg hB.le hcut u hu₀ huB
    have H' : modeCofactorSignedDensity X n j.succ u +
        modeCofactorSignedDensity X n 0 u =
      ((n:ℝ)+1)*(modeInverseElementary u 1 + α) * modeCofactorSignedDensity X n 0 u := by
      change physicalOmittedModeMinor u n j.succ * V + physicalOmittedModeMinor u n 0 * V =
        _ * (physicalOmittedModeMinor u n 0 * V)
      rw [← add_mul, H]
      ring
    have he : (P:ℝ)/B ≤ modeInverseElementary u 1 := by
      rw [modeInverseElementary_one, div_eq_mul_inv]
      calc
        _ = ∑ _i : Fin P, B⁻¹ := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i _ => inv_anti₀ ((hu₀ i).lt_of_ne (hu i).symm) (huB i))
    have hg : 2 ≤ ((n:ℝ)+1)*(modeInverseElementary u 1 + α) := by
      calc
        _ ≤ ((n:ℝ)+1)*((P:ℝ)/B) := by
          rw [← mul_div_assoc]
          exact (le_div_iff₀ hB).mpr hLB
        _ ≤ _ := by
          have hα : 0 ≤ α := (div_pos hH hA).le
          exact mul_le_mul_of_nonneg_left (he.trans (le_add_of_nonneg_right hα)) (by positivity)
    have H'' := mul_le_mul_of_nonneg_right hg hz
    change modeCofactorSignedDensity X n 0 u ≤ modeCofactorSignedDensity X n j.succ u
    linarith
  · push_neg at hu
    obtain ⟨i, hi⟩ := hu
    have H (l : Fin (P+1)) : physicalOmittedModeMinor u n l = 0 := by
      unfold physicalOmittedModeMinor
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro k
      simp only [Matrix.of_apply, modeCorrected, modeMonomial, hi,
        zero_pow (show n+(l.succAbove k).val ≠ 0 by omega), zero_div, zero_mul]
    simp [modeCofactorSignedDensity, H]

/-- Signed first numerator positivity proved against the independently
controlled *absolute* tail. The inequality includes cube ties and zeros. -/
theorem modeCofactorIntegral_one_pos {P n : ℕ} {q X B : ℝ}
    (h : ModeCofactorBudgetHyp P n q X B) (hLB : 2*B ≤ ((n:ℝ)+1)*(P:ℝ)) :
    0 < modeCofactorIntegral X n (⟨0,h.nodes_pos⟩ : Fin P).succ := by
  let j : Fin (P+1) := (⟨0,h.nodes_pos⟩ : Fin P).succ
  let μ := Measure.pi (fun _ : Fin P => volume.restrict (Ioi (0:ℝ)))
  let C := Iic (fun _ : Fin P => B)
  let T := {u : Fin P → ℝ | ∃ i, B < u i}
  let Cube := Icc (fun _ : Fin P => (0:ℝ)) (fun _ => B)
  have hc : μ.restrict C = (volume : Measure (Fin P → ℝ)).restrict Cube :=
    modeCofactor_restrict_cube P B
  have hT : Cᶜ = T := by ext u; simp [C, T, Pi.le_def, not_forall, not_le]
  let S := fun k : Fin (P+1) => modeCofactorSignedDensity X n k
  have hs (k : Fin (P+1)) : Integrable (S k) μ := modeCofactorSignedDensity_integrable h.X_ge k
  have hsC (k : Fin (P+1)) : IntegrableOn (S k) Cube volume := by
    have H := (hs k).integrableOn (s := C)
    rw [IntegrableOn, hc] at H
    exact H
  have hsplit : modeCofactorIntegral X n j =
      (∫ u in Cube, S j u) + (∫ u in T, S j u ∂μ) := by
    have H := integral_add_compl (s := C) measurableSet_Iic (hs j)
    rw [hT, hc] at H
    exact H.symm
  have hpos : 0 < B := by linarith [h.B_ge]
  have hC : modeCofactorCompactMass X B n (0 : Fin (P+1)) ≤ ∫ u in Cube, S j u := by
    have H := setIntegral_mono_on (hsC 0) (hsC j) measurableSet_Icc
      (fun u hu => modeCofactorSignedDensity_one_ge_base h.nodes_pos h.level_pos hpos h.B_cut hLB
        u (fun i => hu.1 i) (fun i => hu.2 i))
    have He : (∫ u in Cube, S 0 u) = modeCofactorCompactMass X B n (0 : Fin (P+1)) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      change modeCofactorSignedDensity X n 0 u = _
      rw [← abs_modeCofactorSignedDensity, abs_of_nonneg
        (modeCofactorSignedDensity_zero_nonneg hpos.le h.B_cut u (fun i => hu.1 i) (fun i => hu.2 i))]
    exact He ▸ H
  have hTail : |(∫ u in T, S j u ∂μ)| ≤ modeCofactorExteriorMass X B n j := by
    unfold modeCofactorExteriorMass
    simpa only [Real.norm_eq_abs, S, abs_modeCofactorSignedDensity] using
      (norm_integral_le_integral_norm (f := S j) (μ := μ.restrict T))
  obtain ⟨hc₀, ht⟩ := modeCofactorDensity_relative_tail_le h.nodes_pos j h.X_ge h.B_ge h.B_cut h.B_start
  change 0 < modeCofactorCompactMass X B n (0 : Fin (P+1)) at hc₀
  change modeCofactorExteriorMass X B n j / modeCofactorCompactMass X B n (0 : Fin (P+1)) ≤
    modeCofactorRelativeTailBudget P n X B at ht
  have ht' := (div_le_iff₀ hc₀).mp ht
  have hlt : modeCofactorExteriorMass X B n j < modeCofactorCompactMass X B n (0 : Fin (P+1)) :=
    ht'.trans_lt (by conv_rhs => rw [← one_mul (modeCofactorCompactMass X B n (0 : Fin (P+1)))];
                     exact mul_lt_mul_of_pos_right h.tail_lt hc₀)
  change 0 < modeCofactorIntegral X n j
  rw [hsplit]
  linarith [(abs_le.mp hTail).1]

private theorem cofactor_first_LB_of_budget {P n : ℕ} {q X B : ℝ}
    (h : ModeCofactorBudgetHyp P n q X B) :
    2*B ≤ ((n:ℝ)+1)*(P:ℝ) := by
  have P₁ : 1 ≤ (P:ℝ) := by exact_mod_cast h.nodes_pos
  have H := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+2)).mp h.B_half
  calc
    _ ≤ (n:ℝ)+1 := by linarith
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left P₁ (by positivity : 0 ≤ (n:ℝ)+1)

/-- The shifted model matrix itself has the required signed determinant
when the compact reference mass dominates its exterior. -/
theorem firstModeShiftedMoment_det_signed_pos {P : ℕ} (hP : 2 ≤ P) {t q B : ℝ} (ht : 0 ≤ t)
    (h : ModeCofactorBudgetHyp P (P-2) q (Real.pi*Real.exp (4*t)) B) :
    0 < (-1:ℝ)^(P*(P-1)/2) * (shiftedMomentMatrix (firstModeMoment t) P).det := by
  have hI := (modeCofactorIntegral_ratio_le_finiteBudget h (0 : Fin (P+1))).1
  have Eq := (firstModeBorder_cmp_augmented hP (⟨0, by omega⟩ : Fin P) t).1
  have E := firstModeAugmentedMinor_det_eq_signed_integral (p := P) (n := P-2) (by omega)
    (0 : Fin (P+1)) ht
  change _ = modeCofactorShiftScale P t * modeCofactorIntegral _ (P-2) (0 : Fin (P+1)) at E
  rw [← Eq] at E
  have hK := modeCofactorShiftScale_pos P t
  have H := mul_pos hK hI
  rw [← E, ← mul_assoc] at H
  exact (mul_pos_iff_of_pos_left (by positivity)).mp H

/-- The first border coordinate is strictly positive in the model.
Nonsingularity here follows from the same signed reference argument. -/
theorem firstModeBorderVector_zero_pos {P : ℕ} (hP : 2 ≤ P) {t q B : ℝ} (ht : 0 ≤ t)
    (h : ModeCofactorBudgetHyp P (P-2) q (Real.pi*Real.exp (4*t)) B) :
    0 < borderVector (firstModeMoment t) P (⟨0, by omega⟩ : Fin P) := by
  have hdet := firstModeShiftedMoment_det_signed_pos hP ht h
  have hne := (mul_ne_zero_iff.mp hdet.ne').2
  have hI₀ := (modeCofactorIntegral_ratio_le_finiteBudget h (0 : Fin (P+1))).1
  have hI₁ := modeCofactorIntegral_one_pos h (cofactor_first_LB_of_budget h)
  rw [firstModeBorderVector_eq_signed_integral_ratio hP (⟨0, by omega⟩ : Fin P) ht hne, pow_zero, one_mul]
  exact div_pos hI₁ hI₀

/-- First nonconstant coordinate of the normalized inverse column has
strict negative sign, for the actual signed integral. -/
theorem firstModeFirstInverseColumn_normalized_one_neg {P : ℕ} {t q B : ℝ} (ht : 0 ≤ t)
    (h : ModeCofactorBudgetHyp P P q (Real.pi*Real.exp (4*t)) B)
    (hdet : (shiftedMomentMatrix (firstModeMoment t) (P+1)).det ≠ 0) :
    firstInverseColumn (firstModeMoment t) (P+1) (⟨0,h.nodes_pos⟩ : Fin P).succ /
      firstInverseColumn (firstModeMoment t) (P+1) 0 < 0 := by
  have hI₀ := (modeCofactorIntegral_ratio_le_finiteBudget h (0 : Fin (P+1))).1
  have hI₁ := modeCofactorIntegral_one_pos h (cofactor_first_LB_of_budget h)
  rw [firstModeFirstInverseColumn_ratio_eq_signed_integrals h.nodes_pos _ ht hdet hI₀.ne']
  simp only [Fin.val_succ, Fin.val_mk, zero_add, pow_one, neg_one_mul]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hI₁) hI₀

/-- Genuine nonvanishing and the first signed model numerators on
compact t intervals, with the same model-only cutoff log Q. -/
theorem firstMode_matrix_initial_signs_eventually_compact (T : ℝ) :
    ∀ᶠ Q : ℕ in atTop, ∀ (hQ₀ : 0 < Q), ∀ t ∈ Icc (0:ℝ) T,
      (shiftedMomentMatrix (firstModeMoment t) Q).det ≠ 0 ∧
        0 < borderVector (firstModeMoment t) Q (⟨0,hQ₀⟩ : Fin Q) ∧
        firstInverseColumn (firstModeMoment t) ((Q-1)+1) (1 : Fin ((Q-1)+1)) /
          firstInverseColumn (firstModeMoment t) ((Q-1)+1) 0 < 0 := by
  filter_upwards [eventually_ge_atTop (3:ℕ),
    modeCofactorBudgetHyp_eventually_logCut (Real.pi*Real.exp (4*T))] with Q hQ H
  intro hQ₀ t ht
  have hX : 1 ≤ Real.pi*Real.exp (4*t) := one_le_mul_of_one_le_of_one_le
    (by linarith [Real.pi_gt_three]) (Real.one_le_exp_iff.mpr (by linarith [ht.1]))
  have hXT : Real.pi*Real.exp (4*t) ≤ Real.pi*Real.exp (4*T) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) Real.pi_pos.le
  obtain ⟨hC, _⟩ := H (Q-1) (Q-1) (by omega) (by omega) (by omega) (by omega) _ hX hXT
  obtain ⟨hD, _⟩ := H Q (Q-2) (by omega) (by omega) (by omega) (by omega) _ hX hXT
  have hDet := firstModeShiftedMoment_det_signed_pos (by omega) ht.1 hD
  have hne := (mul_ne_zero_iff.mp hDet.ne').2
  refine ⟨hne, firstModeBorderVector_zero_pos (by omega) ht.1 hD, ?_⟩
  have hne' : (shiftedMomentMatrix (firstModeMoment t) ((Q-1)+1)).det ≠ 0 := by
    rwa [show (Q-1)+1 = Q by omega]
  have hneg := firstModeFirstInverseColumn_normalized_one_neg ht.1 hC hne'
  have hj : (⟨0,hC.nodes_pos⟩ : Fin (Q-1)).succ = (1 : Fin ((Q-1)+1)) := by
    apply Fin.ext
    have H' : 1 < (Q-1)+1 := by omega
    simpa [Fin.val_succ] using (Nat.mod_eq_of_lt H').symm
  simpa only [hj] using hneg

/-- There is no assumed model determinant nonvanishing in the eventual
magnitude estimates: positivity of the real signed base certifies it. -/
theorem firstMode_matrix_unconditional_magnitude_eventually_compact (T : ℝ) :
    ∀ᶠ Q : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T,
      (∀ j : Fin ((Q-1)+1),
        |firstInverseColumn (firstModeMoment t) ((Q-1)+1) j /
          firstInverseColumn (firstModeMoment t) ((Q-1)+1) 0| ≤
          42*(Q:ℝ) * (modeCofactorShapeConst*(Q:ℝ)^2/Real.log Q)^j.val / (j.val.factorial:ℝ)) ∧
      (∀ j : Fin Q,
        |borderVector (firstModeMoment t) Q j| ≤
          42*(Q:ℝ) * (modeCofactorShapeConst*(Q:ℝ)^2/Real.log Q)^(j.val+1) /
            ((j.val+1).factorial:ℝ)) := by
  filter_upwards [eventually_ge_atTop (3:ℕ), firstMode_matrix_initial_signs_eventually_compact T,
    firstMode_matrix_bounds_eventually_compact T] with Q hQ Hpos Hbound
  intro t ht
  have hn := (Hpos (by omega) t ht).1
  have hn' : (shiftedMomentMatrix (firstModeMoment t) ((Q-1)+1)).det ≠ 0 := by
    rwa [show (Q-1)+1 = Q by omega]
  exact ⟨fun j => (Hbound t ht).1 j hn', fun j => (Hbound t ht).2 j hn⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.modeCofactorIntegral_one_pos

#print axioms Nuttall.LimitTwo.firstMode_matrix_initial_signs_eventually_compact

#print axioms Nuttall.LimitTwo.firstMode_matrix_unconditional_magnitude_eventually_compact
