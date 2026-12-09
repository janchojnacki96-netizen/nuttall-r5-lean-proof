import Nuttall.LimitTwoFirstModeHankel
import Nuttall.LimitTwoModeCofactorCube
import Nuttall.LimitTwoModeCofactorTail
import Nuttall.LimitTwoGeronimusMatrix
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
Physical first-model matrix cofactors and their signed Andréief integrals.
The common positive prefactor is retained, and cancels in ratios only when
the actual base cofactor is nonzero.
-/

namespace Nuttall.LimitTwo

open MeasureTheory Set Matrix
open scoped BigOperators

/-- The signed counterpart of the absolute density controlled in §5. -/
noncomputable def modeCofactorSignedDensity {p : ℕ} (X : ℝ) (n : ℕ)
    (j : Fin (p+1)) (u : Fin p → ℝ) : ℝ :=
  physicalOmittedModeMinor u n j *
    ((vandermonde (fun i => Real.exp (4*u i))).det *
      ∏ i : Fin p, Real.exp (5*u i-X*Real.exp (4*u i)))

theorem abs_modeCofactorSignedDensity {p : ℕ} (X : ℝ) (n : ℕ)
    (j : Fin (p+1)) (u : Fin p → ℝ) :
    |modeCofactorSignedDensity X n j u| = modeCofactorDensity X n j u := by
  unfold modeCofactorSignedDensity modeCofactorDensity
  simp only [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)]

/-- The physical first-mode deleted-column matrix, after arranging the
remaining columns in their natural order. The lowest available level is
n+2−(p−1). For inverse columns of size p+1 use n=p; for the augmented
border system of size p use n=p−2. -/
noncomputable def firstModeAugmentedMinorMatrix {p : ℕ} (n : ℕ) (j : Fin (p+1))
    (t : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i k =>
    psiFirstMode (n+2-(p-1)+i.val+(j.succAbove k).val) t

/-- The positive scale left after the translation s=u+t in Andréief. -/
noncomputable def modeCofactorShiftScale (p : ℕ) (t : ℝ) : ℝ :=
  ((4:ℝ)^(∑ i : Fin p, i.val) * Real.pi^(p+∑ i : Fin p, i.val)) *
    Real.exp (4*t*(∑ i : Fin p, (i.val:ℕ))) * (Real.exp (5*t))^p

theorem modeCofactorShiftScale_pos (p : ℕ) (t : ℝ) :
    0 < modeCofactorShiftScale p t := by unfold modeCofactorShiftScale; positivity

private theorem cofactor_auxiliary_det_shift {p : ℕ} (u : Fin p → ℝ) (t : ℝ) :
    (Matrix.of fun (i k : Fin p) => firstModeSignedAuxJet k.val (u i+t)).det =
      modeCofactorShiftScale p t *
        ((vandermonde (fun i => Real.exp (4*u i))).det *
          ∏ i : Fin p, Real.exp (5*u i-(Real.pi*Real.exp (4*t))*Real.exp (4*u i))) := by
  unfold firstModeSignedAuxJet auxiliaryWeightedSummand
  rw [firstMode_auxiliary_det, vandermonde_exp_shift]
  have h (i : Fin p) : Real.exp (5*(u i+t)-Real.pi*Real.exp (4*(u i+t))) =
      Real.exp (5*t) * Real.exp (5*u i-(Real.pi*Real.exp (4*t))*Real.exp (4*u i)) := by
    calc
      _ = Real.exp (5*t+(5*u i-(Real.pi*Real.exp (4*t))*Real.exp (4*u i))) := by
        apply congrArg Real.exp
        rw [show 4*(u i+t) = 4*u i+4*t by ring, Real.exp_add]
        ring
      _ = _ := Real.exp_add _ _
  simp_rw [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold modeCofactorShiftScale
  ring

/-- Signed Andréief identity for the separated entries, before choosing their physical tail levels. -/
theorem firstMode_omitted_entry_det_eq_signed_integral {p : ℕ} (n : ℕ)
    (j : Fin (p+1)) {t : ℝ} (ht : 0 ≤ t) :
    (p.factorial : ℝ) *
      (Matrix.of (fun (i k : Fin p) => firstModeSeparatedEntry (n+(j.succAbove i).val) k.val t)).det =
    modeCofactorShiftScale p t *
      ∫ u, modeCofactorSignedDensity (Real.pi*Real.exp (4*t)) n j u
        ∂(Measure.pi (fun _ : Fin p => volume.restrict (Ioi (0:ℝ)))) := by
  let μ := (volume : Measure ℝ).restrict (Ici t)
  let f (i : Fin p) (s : ℝ) := tailMomentWeight (n+(j.succAbove i).val) (s-t)
  let g (i : Fin p) (s : ℝ) := firstModeSignedAuxJet i.val s
  let G (s : Fin p → ℝ) :=
    (Matrix.of fun i k => f k (s i)).det * (Matrix.of fun i k => g k (s i)).det
  have H := Literature.andreief μ f g (fun i k => firstMode_weight_pair_integrable _ _ ht)
  let D := Ici (fun _ : Fin p => t)
  let U := Ici (fun _ : Fin p => (0:ℝ))
  have hμ : (Measure.pi (fun _ : Fin p => μ)) = volume.restrict D := by
    dsimp [μ]
    rw [← Measure.restrict_pi_pi (μ := fun _ : Fin p => (volume : Measure ℝ))]
    congr 1
    ext s
    simp [D, Pi.le_def]
  have hG (s : Fin p → ℝ) :
      (Matrix.of fun i k => f i (s k)).det * (Matrix.of fun i k => g i (s k)).det = G s :=
    congrArg₂ (· * ·) (Matrix.det_transpose _) (Matrix.det_transpose _)
  simp_rw [hG] at H
  rw [hμ] at H
  change (p.factorial : ℝ) *
    (Matrix.of (fun (i k : Fin p) => firstModeSeparatedEntry
      (n+(j.succAbove i).val) k.val t)).det = _ at H
  rw [H]
  let e := MeasurableEquiv.addRight (fun _ : Fin p => t)
  have he : MeasurePreserving e volume volume := ⟨e.measurable, map_add_right_eq_self volume _⟩
  have hpre : e ⁻¹' D = U := by
    ext u
    change (∀ i, t ≤ u i+t) ↔ (∀ i, 0 ≤ u i)
    simp
  have htr := he.restrict_preimage (s := D) measurableSet_Ici
  rw [hpre] at htr
  rw [← htr.integral_comp' G, ← integral_const_mul]
  have hν :
      (Measure.pi (fun _ : Fin p => volume.restrict (Ioi (0:ℝ)))) = volume.restrict U := by
    simp_rw [restrict_Ioi_eq_restrict_Ici]
    rw [← Measure.restrict_pi_pi (μ := fun _ : Fin p => (volume : Measure ℝ))]
    congr 1
    ext s
    simp [U, Pi.le_def]
  rw [hν]
  apply setIntegral_congr_fun measurableSet_Ici
  intro u _
  unfold G f g
  change (Matrix.of (fun (i k : Fin p) => tailMomentWeight (n+(j.succAbove k).val)
    ((u i+t)-t))).det * (Matrix.of (fun (i k : Fin p) =>
      firstModeSignedAuxJet k.val (u i+t))).det = _
  simp only [add_sub_cancel_right, ← modeCorrected_eq_tailMomentWeight]
  rw [cofactor_auxiliary_det_shift]
  unfold modeCofactorSignedDensity physicalOmittedModeMinor
  ring

/-- Exact signed integral of each matrix minor, without a nonvanishing
hypothesis. This covers the critical square inverse block and the fixed
deficit needed for its border-vector column deletion. -/
theorem firstModeAugmentedMinor_det_eq_signed_integral {p n : ℕ}
    (hn : p-1 ≤ n+2) (j : Fin (p+1)) {t : ℝ} (ht : 0 ≤ t) :
    (p.factorial : ℝ) * ((2 : ℝ)^p *
      ((-1 : ℝ)^(p*(p-1)/2) * (firstModeAugmentedMinorMatrix n j t).det)) =
      modeCofactorShiftScale p t *
        ∫ u, modeCofactorSignedDensity (Real.pi*Real.exp (4*t)) n j u
          ∂(Measure.pi (fun _ : Fin p => volume.restrict (Ioi (0:ℝ)))) := by
  let A := firstModeAugmentedMinorMatrix n j t
  let R := Aᵀ.submatrix id Fin.revPerm
  let M := Matrix.of (fun (i k : Fin p) => firstModeSeparatedEntry (n+(j.succAbove i).val) k.val t)
  have hs : (((Equiv.Perm.sign (@Fin.revPerm p) : ℤˣ) : ℤ) : ℝ) = (-1 : ℝ)^(p*(p-1)/2) := by
    rw [sign_revPerm]
    norm_num [Units.val_pow_eq_pow_val]
  have hdet : R.det = (-1 : ℝ)^(p*(p-1)/2) * A.det := by
    unfold R
    rw [Matrix.det_permute', Matrix.det_transpose, hs]
  have hM : M = (2 : ℝ) • R := by
    ext i k
    have hk := k.isLt
    have hindex : n+(j.succAbove i).val+2-k.val =
        n+2-(p-1)+(k.rev).val+(j.succAbove i).val := by rw [Fin.val_rev]; omega
    have havail : k.val ≤ n+(j.succAbove i).val+2 := by omega
    simp only [M, A, R, Matrix.of_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply, firstModeAugmentedMinorMatrix, Fin.revPerm_apply, id_eq, smul_eq_mul]
    rw [firstModeSeparatedEntry_eq_twice_tail havail ht, hindex]
  have H := firstMode_omitted_entry_det_eq_signed_integral n j ht
  change (p.factorial : ℝ) * M.det = _ at H
  rw [hM, Matrix.det_smul, Fintype.card_fin, hdet] at H
  exact H

/-- Model moment sequence in the notation of the inverse-column matrix. -/
noncomputable def firstModeMoment (t : ℝ) (k : ℕ) : ℝ := psiFirstMode (k+1) t

theorem firstModeShiftedMoment_minor_eq_augmented {p : ℕ} (hp : 0 < p)
    (j : Fin (p+1)) (t : ℝ) :
    (shiftedMomentMatrix (firstModeMoment t) (p+1)).submatrix Fin.succ j.succAbove =
      firstModeAugmentedMinorMatrix p j t := by
  ext i k
  change psiFirstMode (i.val+1+1+(j.succAbove k).val+1) t =
    psiFirstMode (p+2-(p-1)+i.val+(j.succAbove k).val) t
  exact congrArg (fun m => psiFirstMode m t) (by omega)

/-- Cramer's formula for any shifted moment matrix. A zero numerator
is allowed; the determinant of the matrix itself must be nonzero. -/
theorem firstInverseColumn_eq_cofactor {p : ℕ} (j : Fin (p+1)) (h : ℕ → ℝ)
    (hdet : (shiftedMomentMatrix h (p+1)).det ≠ 0) :
    firstInverseColumn h (p+1) j =
      (-1 : ℝ)^j.val *
        ((shiftedMomentMatrix h (p+1)).submatrix Fin.succ j.succAbove).det /
        (shiftedMomentMatrix h (p+1)).det := by
  let A := shiftedMomentMatrix h (p+1)
  let e : Fin (p+1) → ℝ := fun z => if z.val = 0 then 1 else 0
  let U := A.updateCol j e
  have hU : U.submatrix Fin.succ j.succAbove = A.submatrix Fin.succ j.succAbove := by
    ext i k
    simp [U]
  have hUD : U.det = (-1 : ℝ)^j.val * (A.submatrix Fin.succ j.succAbove).det := by
    rw [Matrix.det_succ_column U j, Fin.sum_univ_succ]
    have hz (i : Fin p) : U i.succ j = 0 := by simp [U, e]
    simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, zero_add,
      Fin.succAbove_zero, hU]
    simp [U,e]
  have E := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer A e (isUnit_iff_ne_zero.mpr hdet)) j
  change A.det * firstInverseColumn h (p+1) j = Matrix.cramer A e j at E
  rw [Matrix.cramer_apply] at E
  change _ = U.det at E
  rw [hUD] at E
  exact (eq_div_iff hdet).mpr (by simpa only [mul_comm] using E)

/-- Cramer's formula for the physical first inverse column. Zero numerator
is allowed; the inverse matrix hypothesis is explicit. -/
theorem firstModeFirstInverseColumn_eq_cofactor {p : ℕ} (j : Fin (p+1)) (t : ℝ)
    (hdet : (shiftedMomentMatrix (firstModeMoment t) (p+1)).det ≠ 0) :
    firstInverseColumn (firstModeMoment t) (p+1) j =
      (-1 : ℝ)^j.val *
        ((shiftedMomentMatrix (firstModeMoment t) (p+1)).submatrix Fin.succ j.succAbove).det /
        (shiftedMomentMatrix (firstModeMoment t) (p+1)).det :=
  firstInverseColumn_eq_cofactor j (firstModeMoment t) hdet

/-- Finite-dimensional functional used for both the inverse column and the
border vector. The integral is signed even when an individual cofactor
vanishes; the compact and tail estimates control its absolute density. -/
noncomputable def modeCofactorIntegral {p : ℕ} (X : ℝ) (n : ℕ) (j : Fin (p+1)) : ℝ :=
  ∫ u, modeCofactorSignedDensity X n j u
    ∂(Measure.pi (fun _ : Fin p => volume.restrict (Ioi (0:ℝ))))

private theorem firstModeAugmentedMinor_det_eq_scaled_integral {p n : ℕ}
    (hn : p-1 ≤ n+2) (j : Fin (p+1)) {t : ℝ} (ht : 0 ≤ t) :
    (firstModeAugmentedMinorMatrix n j t).det =
      (modeCofactorShiftScale p t /
        ((p.factorial : ℝ) * (2 : ℝ)^p * (-1 : ℝ)^(p*(p-1)/2))) *
          modeCofactorIntegral (Real.pi*Real.exp (4*t)) n j := by
  have H := firstModeAugmentedMinor_det_eq_signed_integral hn j ht
  change _ = modeCofactorShiftScale p t * modeCofactorIntegral _ n j at H
  rw [div_mul_eq_mul_div]
  refine (eq_div_iff (by positivity : (p.factorial : ℝ) * (2 : ℝ)^p *
       (-1 : ℝ)^(p*(p-1)/2) ≠ 0)).mpr ?_
  convert H using 1
  ring

/-- At the critical matrix size p+1, the exactly signed integral vanishes
if and only if the corresponding inverse-column coordinate vanishes. The
matrix itself must be nonsingular, but its deleted minors need not be. -/
theorem firstModeFirstInverseColumn_eq_zero_iff {p : ℕ} (hp : 0 < p) (j : Fin (p+1))
    {t : ℝ} (ht : 0 ≤ t) (hdet : (shiftedMomentMatrix (firstModeMoment t) (p+1)).det ≠ 0) :
    firstInverseColumn (firstModeMoment t) (p+1) j = 0 ↔
      modeCofactorIntegral (Real.pi*Real.exp (4*t)) p j = 0 := by
  rw [firstModeFirstInverseColumn_eq_cofactor j t hdet,
    firstModeShiftedMoment_minor_eq_augmented hp,
    firstModeAugmentedMinor_det_eq_scaled_integral (by omega) j ht]
  have hscale := modeCofactorShiftScale_pos p t
  simp [div_eq_zero_iff, mul_eq_zero, hdet, hscale.ne', Nat.factorial_ne_zero,
    show (2:ℝ) ≠ 0 by norm_num]

/-- At the critical matrix size p+1, the normalized inverse-column
coordinate is exactly the ratio of *signed* Andréief integrals, up to the
Cramer sign. The base integral must be nonzero. -/
theorem firstModeFirstInverseColumn_ratio_eq_signed_integrals {p : ℕ} (hp : 0 < p)
    (j : Fin (p+1)) {t : ℝ} (ht : 0 ≤ t)
    (hdet : (shiftedMomentMatrix (firstModeMoment t) (p+1)).det ≠ 0)
    (hbase : modeCofactorIntegral (Real.pi*Real.exp (4*t)) p (0 : Fin (p+1)) ≠ 0) :
    firstInverseColumn (firstModeMoment t) (p+1) j /
      firstInverseColumn (firstModeMoment t) (p+1) 0 =
      (-1 : ℝ)^j.val * modeCofactorIntegral (Real.pi*Real.exp (4*t)) p j /
        modeCofactorIntegral (Real.pi*Real.exp (4*t)) p (0 : Fin (p+1)) := by
  let c := modeCofactorShiftScale p t /
        ((p.factorial : ℝ) * (2 : ℝ)^p * (-1 : ℝ)^(p*(p-1)/2))
  have hc : c ≠ 0 := by
    unfold c
    have H := modeCofactorShiftScale_pos p t
    positivity
  simp_rw [firstModeFirstInverseColumn_eq_cofactor _ t hdet,
    firstModeShiftedMoment_minor_eq_augmented hp,
    firstModeAugmentedMinor_det_eq_scaled_integral (p := p) (n := p) (by omega) _ ht]
  simp only [Fin.val_zero, pow_zero, one_mul]
  change ((-1 : ℝ)^j.val * (c * modeCofactorIntegral _ p j) /
    (shiftedMomentMatrix (firstModeMoment t) (p+1)).det) /
      (c * modeCofactorIntegral _ p 0 / (shiftedMomentMatrix (firstModeMoment t) (p+1)).det) = _
  field_simp [hc, hdet, hbase]

theorem modeCofactorSignedDensity_continuous {p : ℕ} (X : ℝ) (n : ℕ) (j : Fin (p+1)) :
    Continuous (modeCofactorSignedDensity X n j) := by
  unfold modeCofactorSignedDensity physicalOmittedModeMinor modeCorrected modeMonomial
  simp only [Matrix.det_vandermonde]
  fun_prop

theorem modeCofactorSignedDensity_integrable {p n : ℕ} {X : ℝ} (hX : 1 ≤ X) (j : Fin (p+1)) :
    Integrable (modeCofactorSignedDensity X n j)
      (Measure.pi (fun _ : Fin p => volume.restrict (Ioi (0:ℝ)))) := by
  let μ := Measure.pi (fun _ : Fin p => volume.restrict (Ioi (0:ℝ)))
  let D := modeCofactorTailDegree p n
  let F := fun u : Fin p → ℝ => ∏ i : Fin p, todaTailEnvelope D X (u i)
  have hD : 0 ≤ D := by unfold D modeCofactorTailDegree; positivity
  have hF : Integrable F μ := Integrable.fintype_prod
    (fun _ => todaTailEnvelope_integrable hD hX)
  have hm : ∀ᵐ u ∂μ, ∀ i, u i ∈ Ioi (0 : ℝ) := by
    rw [ae_all_iff]
    intro i
    exact Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin p => volume.restrict (Ioi (0 : ℝ))) (i := i)
      (ae_restrict_mem measurableSet_Ioi)
  refine (hF.const_mul (p.factorial : ℝ)).mono'
    (modeCofactorSignedDensity_continuous X n j).aestronglyMeasurable ?_
  filter_upwards [hm] with u hu
  rw [Real.norm_eq_abs, abs_modeCofactorSignedDensity]
  exact modeCofactorDensity_le_tail_product X n j u (fun i => (hu i).le)

/-- Compact mass of the absolute cofactor density, in the coordinates
used by the cube moment theorem. -/
noncomputable def modeCofactorCompactMass {p : ℕ} (X B : ℝ) (n : ℕ) (j : Fin (p+1)) : ℝ :=
  ∫ u in Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B), modeCofactorDensity X n j u

/-- Absolute cofactor mass with at least one node outside the cube. -/
noncomputable def modeCofactorExteriorMass {p : ℕ} (X B : ℝ) (n : ℕ) (j : Fin (p+1)) : ℝ :=
  ∫ u in {u : Fin p → ℝ | ∃ i, B < u i}, modeCofactorDensity X n j u
    ∂(Measure.pi (fun _ : Fin p => volume.restrict (Ioi (0:ℝ))))

theorem modeCofactor_restrict_cube (p : ℕ) (B : ℝ) :
    (Measure.pi (fun _ : Fin p => volume.restrict (Ioi (0:ℝ)))).restrict (Iic fun _ => B) =
      volume.restrict (Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B)) := by
  have hμ : (Measure.pi (fun _ : Fin p => volume.restrict (Ioi (0:ℝ)))) =
      volume.restrict (Ici fun _ : Fin p => (0:ℝ)) := by
    simp_rw [restrict_Ioi_eq_restrict_Ici]
    rw [← Measure.restrict_pi_pi (μ := fun _ : Fin p => (volume : Measure ℝ))]
    congr 1
    ext s
    simp [Pi.le_def]
  rw [hμ, Measure.restrict_restrict measurableSet_Iic, inter_comm, Ici_inter_Iic]

theorem modeCofactorSignedDensity_zero_nonneg {p n : ℕ} {X B : ℝ}
    (hB : 0 ≤ B) (hcut : B ≤ ((n+p+1:ℕ):ℝ)/4*Real.exp (-2))
    (u : Fin p → ℝ) (hu₀ : ∀ i, 0 ≤ u i) (huB : ∀ i, u i ≤ B) :
    0 ≤ modeCofactorSignedDensity X n 0 u := by
  have hγ := (fullGammaInverseMoment_ratio u hB hu₀ huB n hcut).1
  have hS : 0 ≤ physicalOmittedCommonScale u n := by
    unfold physicalOmittedCommonScale
    exact mul_nonneg (Finset.prod_nonneg (fun i _ => pow_nonneg (hu₀ i) n))
      (Finset.prod_nonneg (fun _ _ => by positivity))
  unfold modeCofactorSignedDensity
  rw [physicalOmittedModeMinor_eq_scale, omittedModeMinor_zero_eq_gamma]
  have hV := vandermonde_exp_product_nonneg u
  calc
    0 ≤ (physicalOmittedCommonScale u n * ((n+(0 : Fin (p+1)).val).factorial : ℝ)) *
      ((vandermonde u).det * (vandermonde fun i => Real.exp (4*u i)).det) *
      ((∏ i : Fin p, u i) * polyGammaIntegral 0 (nodePolynomial u) (n+1) /
        ((n+(p+1)).factorial : ℝ)) *
      ∏ i : Fin p, Real.exp (5*u i-X*Real.exp (4*u i)) := by
        have hprod := Finset.prod_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin p))) => hu₀ i
        positivity
    _ = _ := by ring

/-- Numerator upper bound and base lower bound with the actual sign
preserved on the compact cube only. No cancellation is assumed outside. -/
theorem modeCofactorIntegral_cube_exterior_bounds {p n : ℕ} {X B : ℝ}
    (hX : 1 ≤ X) (hB : 0 ≤ B) (hcut : B ≤ ((n+p+1:ℕ):ℝ)/4*Real.exp (-2))
    (j : Fin (p+1)) :
    |modeCofactorIntegral X n j| ≤ modeCofactorCompactMass X B n j +
      modeCofactorExteriorMass X B n j ∧
    modeCofactorCompactMass X B n (0 : Fin (p+1)) - modeCofactorExteriorMass X B n (0 : Fin (p+1)) ≤
      modeCofactorIntegral X n (0 : Fin (p+1)) := by
  let μ := Measure.pi (fun _ : Fin p => volume.restrict (Ioi (0:ℝ)))
  let C := Iic (fun _ : Fin p => B)
  let T := {u : Fin p → ℝ | ∃ i, B < u i}
  have hT : Cᶜ = T := by
    ext u
    simp [C, T, Pi.le_def, not_forall, not_le]
  let S := fun k : Fin (p+1) => modeCofactorSignedDensity X n k
  have hsplit (k : Fin (p+1)) : modeCofactorIntegral X n k =
      (∫ u in Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B), S k u) + (∫ u in T, S k u ∂μ) := by
    have H := integral_add_compl (s := C) measurableSet_Iic
      (modeCofactorSignedDensity_integrable (n := n) hX k)
    rw [hT, modeCofactor_restrict_cube] at H
    exact H.symm
  have hc (k : Fin (p+1)) : |(∫ u in Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B), S k u)| ≤
      modeCofactorCompactMass X B n k := by
    unfold modeCofactorCompactMass
    simpa only [Real.norm_eq_abs, S, abs_modeCofactorSignedDensity] using
      (norm_integral_le_integral_norm (f := S k)
        (μ := (volume : Measure (Fin p → ℝ)).restrict
          (Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B))))
  have he (k : Fin (p+1)) : |(∫ u in T, S k u ∂μ)| ≤ modeCofactorExteriorMass X B n k := by
    unfold modeCofactorExteriorMass
    simpa only [Real.norm_eq_abs, S, abs_modeCofactorSignedDensity] using
      (norm_integral_le_integral_norm (f := S k) (μ := μ.restrict T))
  have hc₀ : (∫ u in Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B), S 0 u) =
      modeCofactorCompactMass X B n (0 : Fin (p+1)) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    change modeCofactorSignedDensity X n 0 u = _
    rw [← abs_modeCofactorSignedDensity, abs_of_nonneg
      (modeCofactorSignedDensity_zero_nonneg hB hcut u (fun i => hu.1 i) (fun i => hu.2 i))]
  constructor
  · rw [hsplit]
    exact (abs_add_le ..).trans (add_le_add (hc j) (he j))
  · rw [hsplit, hc₀]
    linarith [(abs_le.mp (he 0)).1]

/-- The nonzero-base condition can be certified by compact dominance:
T₀ < C₀. A zero numerator is harmless and remains included. -/
theorem firstModeFirstInverseColumn_ratio_le_cube_exterior {p : ℕ} (hp : 0 < p)
    (j : Fin (p+1)) {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hcut : B ≤ ((p+p+1:ℕ):ℝ)/4*Real.exp (-2))
    (hdet : (shiftedMomentMatrix (firstModeMoment t) (p+1)).det ≠ 0)
    (hbase : modeCofactorExteriorMass (Real.pi*Real.exp (4*t)) B p (0 : Fin (p+1)) <
      modeCofactorCompactMass (Real.pi*Real.exp (4*t)) B p (0 : Fin (p+1))) :
    |firstInverseColumn (firstModeMoment t) (p+1) j /
      firstInverseColumn (firstModeMoment t) (p+1) 0| ≤
      (modeCofactorCompactMass (Real.pi*Real.exp (4*t)) B p j +
        modeCofactorExteriorMass (Real.pi*Real.exp (4*t)) B p j) /
      (modeCofactorCompactMass (Real.pi*Real.exp (4*t)) B p (0 : Fin (p+1)) -
        modeCofactorExteriorMass (Real.pi*Real.exp (4*t)) B p (0 : Fin (p+1))) := by
  have hX : 1 ≤ Real.pi*Real.exp (4*t) := by
    have h₁ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have h₂ : 1 ≤ Real.exp (4*t) := Real.one_le_exp_iff.mpr (by positivity)
    exact one_le_mul_of_one_le_of_one_le h₁ h₂
  obtain ⟨Hj, H₀⟩ := modeCofactorIntegral_cube_exterior_bounds hX hB hcut j
  have hz := sub_pos.mpr hbase
  have hi := hz.trans_le H₀
  rw [firstModeFirstInverseColumn_ratio_eq_signed_integrals hp j ht hdet hi.ne',
    abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hi]
  exact (div_le_div_of_nonneg_right Hj hi.le).trans (div_le_div_of_nonneg_left
    ((abs_nonneg _).trans Hj) hz H₀)

/-- The critical border block at size p uses n=p−2. Its base cofactor
omits the new column (column zero), while its numerator replaces old
column j and therefore omits augmented column j+1. -/
theorem firstModeBorder_cmp_augmented {p : ℕ} (hp : 2 ≤ p) (j : Fin p) (t : ℝ) :
    shiftedMomentMatrix (firstModeMoment t) p = firstModeAugmentedMinorMatrix (p-2) 0 t ∧
    ((shiftedMomentMatrix (firstModeMoment t) p).updateCol j
      (fun i => firstModeMoment t i.val)).det =
      (-1 : ℝ)^j.val * (firstModeAugmentedMinorMatrix (p-2) j.succ t).det := by
  let A := shiftedMomentMatrix (firstModeMoment t) p
  let B := firstModeAugmentedMinorMatrix (p-2) j.succ t
  let c : Fin p → ℝ := fun i => firstModeMoment t i.val
  have E (i k : Fin p) : B i k =
      psiFirstMode (1+i.val+(j.succ.succAbove k).val) t := by
    unfold B firstModeAugmentedMinorMatrix
    exact congrArg (fun m => psiFirstMode m t) (by omega)
  constructor
  · ext i k
    simp only [firstModeAugmentedMinorMatrix, Matrix.of_apply, Fin.succAbove_zero,
      Fin.val_succ, shiftedMomentMatrix, firstModeMoment]
    exact congrArg (fun m => psiFirstMode m t) (by omega)
  · have hU : A.updateCol j c = B.submatrix id j.cycleRange := by
      ext i k
      simp only [Matrix.submatrix_apply, id_eq, E, Fin.succAbove_cycleRange]
      by_cases h : k = j
      · subst k
        simp [c, firstModeMoment, Nat.add_comm]
      · rw [Matrix.updateCol_ne h, Equiv.swap_apply_of_ne_of_ne
          (Fin.succ_ne_zero _) ((Fin.succ_injective _).ne h)]
        exact congrArg (fun m => psiFirstMode m t) (by simp; omega)
    change (A.updateCol j c).det = (-1 : ℝ)^j.val * B.det
    rw [hU, Matrix.det_permute', Fin.sign_cycleRange]
    norm_num [Units.val_pow_eq_pow_val]

/-- At border size p≥2 the normalized Cramer coordinate is the signed
cofactor integral at column j+1 divided by the signed base integral. -/
theorem firstModeBorderVector_eq_signed_integral_ratio {p : ℕ} (hp : 2 ≤ p)
    (j : Fin p) {t : ℝ} (ht : 0 ≤ t)
    (hdet : (shiftedMomentMatrix (firstModeMoment t) p).det ≠ 0) :
    borderVector (firstModeMoment t) p j =
      (-1 : ℝ)^j.val * modeCofactorIntegral (Real.pi*Real.exp (4*t)) (p-2) j.succ /
        modeCofactorIntegral (Real.pi*Real.exp (4*t)) (p-2) (0 : Fin (p+1)) := by
  let A := shiftedMomentMatrix (firstModeMoment t) p
  let c : Fin p → ℝ := fun i => firstModeMoment t i.val
  let K := modeCofactorShiftScale p t /
       ((p.factorial : ℝ) * (2 : ℝ)^p * (-1 : ℝ)^(p*(p-1)/2))
  obtain ⟨hA, hU⟩ := firstModeBorder_cmp_augmented hp j t
  have hidx : p-1 ≤ p-2+2 := by omega
  have hD₀ : A.det = K * modeCofactorIntegral (Real.pi*Real.exp (4*t)) (p-2) (0 : Fin (p+1)) := by
    change (shiftedMomentMatrix (firstModeMoment t) p).det = _
    rw [hA, firstModeAugmentedMinor_det_eq_scaled_integral hidx 0 ht]
  have hD₁ : (A.updateCol j c).det = (-1 : ℝ)^j.val *
      (K * modeCofactorIntegral (Real.pi*Real.exp (4*t)) (p-2) j.succ) := by
    change ((shiftedMomentMatrix (firstModeMoment t) p).updateCol j
      (fun i => firstModeMoment t i.val)).det = _
    rw [hU, firstModeAugmentedMinor_det_eq_scaled_integral hidx j.succ ht]
  have hK : K ≠ 0 := (mul_ne_zero_iff.mp (hD₀ ▸ hdet)).1
  have hI : modeCofactorIntegral (Real.pi*Real.exp (4*t)) (p-2) (0 : Fin (p+1)) ≠ 0 :=
    (mul_ne_zero_iff.mp (hD₀ ▸ hdet)).2
  have E := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer A c (isUnit_iff_ne_zero.mpr hdet)) j
  change A.det * borderVector (firstModeMoment t) p j = Matrix.cramer A c j at E
  rw [Matrix.cramer_apply, hD₁, hD₀] at E
  apply (eq_div_iff hI).mpr
  apply mul_left_cancel₀ hK
  convert E using 1 <;> ring

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.firstModeAugmentedMinor_det_eq_signed_integral
#print axioms Nuttall.LimitTwo.firstModeFirstInverseColumn_eq_cofactor

#print axioms Nuttall.LimitTwo.firstModeFirstInverseColumn_eq_zero_iff
#print axioms Nuttall.LimitTwo.firstModeFirstInverseColumn_ratio_eq_signed_integrals

#print axioms Nuttall.LimitTwo.modeCofactorIntegral_cube_exterior_bounds
#print axioms Nuttall.LimitTwo.firstModeFirstInverseColumn_ratio_le_cube_exterior

#print axioms Nuttall.LimitTwo.firstModeBorderVector_eq_signed_integral_ratio
