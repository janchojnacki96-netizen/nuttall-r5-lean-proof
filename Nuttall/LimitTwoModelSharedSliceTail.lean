import Nuttall.LimitTwoFullThetaSliceTail

/-! The first-mode model on the same spatial cube as the full
theta. We use its exact common polynomial on the short reference
interval, not the larger independent cutoff from §5. -/

namespace Nuttall.LimitTwo

open Filter Set Matrix MeasureTheory
open scoped BigOperators

private theorem abs_modelMoment_linearCombination_le_envelope {p L m : ℕ}
    (hL : 1 ≤ L) (hLm : L+p ≤ m+1) (c : Fin p → ℝ) {u F : ℝ}
    (hu : 0 ≤ u) (hF : 0 ≤ F)
    (hmax : ∀ j, |c j/((L+j.val).factorial:ℝ)| ≤ F) :
    |∑ j : Fin p, c j*tailMomentWeight (L+j.val-1) u| ≤
      (2*Real.exp u)*(p:ℝ)*F*(((m:ℝ)+u)*(1+u)^m) := by
  let bound := F*(((m:ℝ)+u)*(1+u)^m)
  have he (j : Fin p) : c j*tailMomentWeight (L+j.val-1) u =
      (c j / ((L+j.val).factorial:ℝ)) * u^(L+j.val-1) * ((L+j.val:ℕ)-(u:ℝ)) := by
    unfold tailMomentWeight
    have H : L+j.val-1+1 = L+j.val := by omega
    rw [pow_succ, H, ← show (L+j.val-1)+1 = L+j.val from H, Nat.factorial_succ]
    push_cast
    field_simp
    <;> ring
  have hpoint (j : Fin p) : |c j*tailMomentWeight (L+j.val-1) u| ≤ bound := by
    have hj : L+j.val ≤ m := by have := j.isLt; omega
    have hjr : ((L+j.val:ℕ):ℝ) ≤ m := by exact_mod_cast hj
    have hp : u^(L+j.val-1) ≤ (1+u)^m :=
      (pow_le_pow_left₀ hu (by linarith : u ≤ 1+u) _).trans
        (pow_le_pow_right₀ (by linarith : 1 ≤ 1+u) (by omega))
    have hm : |((L+j.val:ℕ):ℝ)-u| ≤ (m:ℝ)+u := by
      have h₀ : (0:ℝ) ≤ ((L+j.val:ℕ):ℝ) := Nat.cast_nonneg _
      have h₁ : (0:ℝ) ≤ m := Nat.cast_nonneg _
      exact abs_le.mpr ⟨by linarith only [h₀,h₁], by linarith only [hjr,hu]⟩
    rw [he, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu _)]
    calc
      _ ≤ F*(1+u)^m*((m:ℝ)+u) :=
        mul_le_mul (mul_le_mul (hmax j) hp (pow_nonneg hu _) hF) hm (abs_nonneg _) (by positivity)
      _ = bound := by dsimp [bound]; ring
  calc
    _ ≤ ∑ j : Fin p, |c j*tailMomentWeight (L+j.val-1) u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin p, bound := Finset.sum_le_sum (fun j _ => hpoint j)
    _ = (p:ℝ)*bound := by simp
    _ ≤ _ := by
      have hh : 1 ≤ 2*Real.exp u := by linarith [Real.one_le_exp hu]
      dsimp [bound]
      calc
        _ ≤ (2*Real.exp u)*((p:ℝ)*(F*(((m:ℝ)+u)*(1+u)^m))) :=
          le_mul_of_one_le_left (by positivity) hh
        _ = _ := by ring

/-- The selected first-model column combination obeys the same relative
one-dimensional estimate as the full theta, on the same cutoff. -/
theorem firstModelSlice_relative_tail_le {r n L : ℕ} (hr : 2 ≤ r) (hpr : n+2 ≤ r)
    (hL : 2 ≤ L) (hLm : L+(n+2) ≤ 2*r) {X : ℝ} (hX : 2 ≤ X)
    (hB : 1 ≤ shiftCriticalCutoff r) (c : Fin (n+2) → ℝ) (v : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ v i) :
    let f (u : ℝ) := ∑ j : Fin (n+2), c j*tailMomentWeight (L+j.val-1) u
    (∫ x in Ioi (shiftCriticalCutoff r), shiftSliceDensityWith f v X x) ≤
      shiftRelativeTailRatio r (n+2) X *
        ∫ x in Ioi (0:ℝ), shiftSliceDensityWith f v X x := by
  intro f
  have hf : Continuous f := by unfold f tailMomentWeight; fun_prop
  refine canonicalModeSlice_relative_tail_of_envelope hr hpr hL hLm hX hB c v hv f hf ?_ ?_
  · intro u hu
    unfold f
    apply Finset.sum_congr rfl
    intro j _
    rw [shiftedMoment_eq_tailMomentWeight_on_small_interval _ hu.1 hu.2]
  · intro F hF hmax u hu
    simpa only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      abs_modelMoment_linearCombination_le_envelope (by omega : 1 ≤ L) (m := 2*r)
        (by omega) c hu hF hmax

/-- The model's signed Andreief density has the same determinant
orientation as the general orthant integrand. -/
theorem modeCofactorSignedDensity_eq_orthant {p : ℕ} (X : ℝ) (a : ℕ) (j : Fin (p+1))
    (u : Fin p → ℝ) :
    modeCofactorSignedDensity X a j u =
      shiftedOrthantIntegrand X (fun k _ => tailMomentWeight (a+(j.succAbove k).val)) u := by
  unfold modeCofactorSignedDensity shiftedOrthantIntegrand thetaOrthantWeight
  have E : physicalOmittedModeMinor u a j =
      (Matrix.of fun (k l : Fin p) => tailMomentWeight (a+(j.succAbove k).val) (u l)).det := by
    unfold physicalOmittedModeMinor
    let A : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun k l =>
      tailMomentWeight (a+(j.succAbove k).val) (u l)
    change _ = A.det
    rw [← Matrix.det_transpose A]
    congr 1
    ext k l
    simp only [Matrix.of_apply, Matrix.transpose_apply, A]
    exact modeCorrected_eq_tailMomentWeight a _ _
  rw [E]
  ring

private theorem mode_density_eq_abs_orthant {p : ℕ} (X : ℝ) (a : ℕ) (j : Fin (p+1))
    (u : Fin p → ℝ) :
    modeCofactorDensity X a j u =
      |shiftedOrthantIntegrand X (fun k _ => tailMomentWeight (a+(j.succAbove k).val)) u| := by
  rw [← abs_modeCofactorSignedDensity, modeCofactorSignedDensity_eq_orthant]

private theorem positive_restrict_cube_compl {B : ℝ} (hB : 0 < B) :
    (volume.restrict (Ioi (0:ℝ))).restrict (Ioo 0 B)ᶜ = volume.restrict (Ioi B) := by
  rw [Measure.restrict_restrict measurableSet_Ioo.compl]
  have hset : (Ioo 0 B)ᶜ ∩ Ioi 0 = Ici B := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_Ioo, mem_Ioi, mem_Ici]
    exact ⟨fun h => le_of_not_gt (fun hx => h.1 ⟨h.2,hx⟩),
      fun h => ⟨fun hx => not_lt_of_ge h hx.2, hB.trans_le h⟩⟩
  rw [hset]
  exact Measure.restrict_congr_set Ioi_ae_eq_Ici.symm

/-- All physically omitted first-mode columns have exterior mass at most
one quarter of their total absolute mass on the full theta's actual
spatial cube. This result is independent of the compact signs and does
not identify an absolute integral with an oriented determinant. -/
theorem firstModelCofactor_exterior_le_quarter {r n a : ℕ} (hr : 4 ≤ r) (hpr : n+2 ≤ r)
    (ha : 1 ≤ a) (hdeg : a+1+(n+2) ≤ 2*r) {X : ℝ} (hX : Real.pi ≤ X)
    (hB : 1 ≤ shiftCriticalCutoff r) (j : Fin (n+2)) :
    (∫ u in (thetaCentralCube (n+1) (shiftCriticalCutoff r))ᶜ,
      modeCofactorDensity X a j u ∂positiveOrthant (n+1)) ≤
      (1/4:ℝ)*∫ u, modeCofactorDensity X a j u ∂positiveOrthant (n+1) := by
  have hX₂ : 2 ≤ X := by linarith [Real.pi_gt_three]
  let B := shiftCriticalCutoff r
  let G := modeCofactorDensity X a j
  let μ := volume.restrict (Ioi (0:ℝ))
  have hGI : Integrable G (positiveOrthant (n+1)) := by
    have H := (modeCofactorSignedDensity_integrable (n := a) (X := X) (by linarith) j).abs
    simpa only [abs_modeCofactorSignedDensity, G, positiveOrthant] using H
  have hG₀ : ∀ u, 0 ≤ G u := fun u => modeCofactorDensity_nonneg X a j u
  have H :=
    integral_pi_compl_le_of_slices (s := Ioo 0 B) μ measurableSet_Ioo hGI hG₀
      (shiftRelativeTailRatio r (n+2) X)
  have hslice (i : Fin (n+1)) : ∀ᵐ v ∂positiveOrthant n,
      (∫ x in Ioi B, G (i.insertNth x v)) ≤ shiftRelativeTailRatio r (n+2) X *
        ∫ x in Ioi (0:ℝ), G (i.insertNth x v) := by
    have hvPos : ∀ᵐ v ∂positiveOrthant n, ∀ k, v k ∈ Ioi (0:ℝ) := by
      rw [ae_all_iff]
      intro k
      exact (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin n => volume.restrict (Ioi (0:ℝ))) (i := k)).eventually
          (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hvPos] with v hv
    let c := omittedCanonicalSlicePadded tailMomentWeight a j i v
    let f (u : ℝ) := ∑ k : Fin (n+2), c k*tailMomentWeight (a+k.val) u
    let C := |(Matrix.vandermonde (fun k => Real.exp (4*v k))).det| *
      ∏ k, thetaOrthantWeight X (v k)
    have hG : (fun x => G (i.insertNth x v)) = fun x => C*shiftSliceDensityWith f v X x := by
      funext x
      rw [show G (i.insertNth x v) = _ from mode_density_eq_abs_orthant X a j _]
      exact abs_omittedCanonicalIntegrand_insertNth tailMomentWeight a j i v X x
    rw [hG, integral_const_mul, integral_const_mul, mul_left_comm (shiftRelativeTailRatio r (n+2) X)]
    apply mul_le_mul_of_nonneg_left _ (by unfold C thetaOrthantWeight; positivity)
    have h := firstModelSlice_relative_tail_le (by omega : 2 ≤ r) hpr (L := a+1) (by omega)
      hdeg hX₂ hB c v (fun k => (mem_Ioi.mp (hv k)).le)
    simpa only [f, show ∀ k : Fin (n+2), a+1+k.val-1=a+k.val by intro k; omega] using h
  have htail := H (fun i => by
    unfold μ
    rw [positive_restrict_cube_compl (by dsimp [B]; linarith)]
    exact hslice i)
  apply htail.trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg hG₀)
  exact (mul_le_mul_of_nonneg_right (by push_cast; linarith)
    (by unfold shiftRelativeTailRatio; dsimp; positivity)).trans
    (shiftRelativeTailRatio_mul_lt_quarter hr hpr hX).le

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.firstModelSlice_relative_tail_le

#print axioms Nuttall.LimitTwo.firstModelCofactor_exterior_le_quarter
