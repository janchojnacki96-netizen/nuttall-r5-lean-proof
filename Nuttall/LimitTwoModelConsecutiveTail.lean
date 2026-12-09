import Nuttall.LimitTwoModelSharedSliceTail
import Nuttall.ShiftRelativeTailProof

/-! No padded degree is used in the critical consecutive block.
At P=r,L=r this is necessary: r+1 artificial weights would
violate the nonnegative deficit and alter the actual cutoff. -/

namespace Nuttall.LimitTwo

open Filter Set Matrix MeasureTheory
open scoped BigOperators

/-- Single-mode consecutive slice of length n+1 on the actual
critical spatial cube, without artificially adding a column. -/
theorem firstModelConsecutiveSlice_relative_tail_le {r n : ℕ} (hr : 2 ≤ r) (hp : n+1 ≤ r)
    {X : ℝ} (hX : 2 ≤ X) (hB : 0 ≤ shiftCriticalCutoff r)
    (c : Fin (n+1) → ℝ) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) :
    let L := 2*r-(n+1)
    let f (u : ℝ) := ∑ j : Fin (n+1), c j*tailMomentWeight (L+j.val-1) u
    (∫ x in Ioi (shiftCriticalCutoff r), shiftSliceDensityWith f v X x) ≤
      shiftRelativeTailRatio r (n+1) X *
        ∫ x in Ioi (0:ℝ), shiftSliceDensityWith f v X x := by
  intro L f
  let p := n+1
  let m := 2*r
  let B := shiftCriticalCutoff r
  let fnorm (j : Fin p) := |c j / ((L+j.val).factorial:ℝ)|
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ fnorm Finset.univ_nonempty
  have hmax (j : Fin p) : fnorm j ≤ fnorm j₀ := hj₀ j (Finset.mem_univ j)
  let H := fnorm j₀ * ∏ i, (1+Real.exp (4*v i))
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hm : 2*p ≤ m := by dsimp [p,m]; omega
  have hLm : L+p ≤ m+1 := by dsimp [L,p,m]; omega
  have hf : Continuous f := by unfold f tailMomentWeight; fun_prop
  have hU := shiftSlice_tail_mass_upper_of_envelope (n := n) (m := m) hm f v
    (F := fnorm j₀) (abs_nonneg _) hf
    (fun u hu => by
      simpa only [f, p, Nat.cast_succ] using abs_modelMoment_linearCombination_le_envelope
        (by omega : 1 ≤ L) hLm c hu (abs_nonneg (c j₀ / ((L+j₀.val).factorial:ℝ))) hmax) hX hB
  let Q := Ioc (0:ℝ) (1/3)
  have heq : EqOn (shiftSliceDensityWith f v X) (shiftSliceDensity L c v X) Q := by
    intro u hu
    unfold shiftSliceDensityWith shiftSliceDensity f
    simp_rw [shiftedMoment_eq_tailMomentWeight_on_small_interval _ hu.1 hu.2]
  have hsub : Q ⊆ Ioi 0 := fun _ h => h.1
  have hInt : IntegrableOn (shiftSliceDensity L c v X) Q :=
    (hU.1.mono_set hsub).congr_fun heq measurableSet_Ioc
  have hD := shiftSlice_central_core_mass_lower hL (by omega : n ≤ p) c j₀ hmax v hv
    (by linarith : 0 ≤ X) hInt
  have hQ :=
    setIntegral_mono_set hU.1 (Eventually.of_forall (shiftSliceDensityWith_nonneg f v X))
      (Eventually.of_forall hsub)
  rw [setIntegral_congr_fun measurableSet_Ioc heq] at hQ
  let a : ℝ := 8^(L-1)
  let b : ℝ := (192*(p:ℝ))^(2*p)
  let e₁ := Real.exp (-X*(Real.exp (4*B)/2-Real.exp 1))
  let e₂ := Real.exp (-Real.exp 1*X)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b p; positivity
  have ha' : (1/8:ℝ)^(L-1) = a⁻¹ := by unfold a; rw [one_div, inv_pow]
  have hb' : (1/(192*(p:ℝ)))^(2*p) = b⁻¹ := by unfold b; rw [one_div, inv_pow]
  have he : Real.exp (-X*Real.exp (4*B)/2) = e₁*e₂ := by
    unfold e₁ e₂
    rw [← Real.exp_add]
    congr 1
    ring
  change _ ≤ shiftRelativeTailRatio r p X * _
  calc
    _ ≤ (m:ℝ)*(p:ℝ)*2^p*H*(m.factorial:ℝ)*Real.exp (-X*Real.exp (4*B)/2) := by
      simpa only [p, Nat.cast_succ] using hU.2
    _ = shiftRelativeTailRatio r p X*(H*a⁻¹*b⁻¹*e₂/16) := by
      rw [he]
      change _ = (16*(m:ℝ)*(p:ℝ)*2^p*a*b*(m.factorial:ℝ)*e₁) * (H*a⁻¹*b⁻¹*e₂/16)
      field_simp [ha.ne', hb.ne']
      <;> ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by unfold shiftRelativeTailRatio; dsimp; positivity)
      rw [← ha', ← hb']
      exact hD.trans hQ

private theorem abs_consecutiveCanonicalIntegrand_insertNth {n : ℕ}
    (F : ℕ → ℝ → ℝ) (a : ℕ) (i : Fin (n+1)) (v : Fin n → ℝ) (X x : ℝ) :
    let c (k : Fin (n+1)) := omittedCanonicalSlicePadded F a (Fin.last (n+1)) i v k.castSucc
    |shiftedOrthantIntegrand X (fun k _ => F (a+k.val)) (i.insertNth x v)| =
      (|(Matrix.vandermonde (fun k => Real.exp (4*v k))).det| *
        ∏ k, thetaOrthantWeight X (v k)) *
          shiftSliceDensityWith (fun u => ∑ k : Fin (n+1), c k*F (a+k.val) u) v X x := by
  intro c
  have H := abs_omittedCanonicalIntegrand_insertNth F a (Fin.last (n+1)) i v X x
  simp only [Fin.succAbove_last, Fin.val_castSucc] at H
  rw [H]
  congr 1
  apply congrArg (fun h => shiftSliceDensityWith h v X x)
  funext u
  rw [Fin.sum_univ_castSucc]
  have hzero : omittedCanonicalSlicePadded F a (Fin.last (n+1)) i v (Fin.last (n+1))=0 := by
    unfold omittedCanonicalSlicePadded
    rw [Fin.insertNth_apply_same]
  simp only [hzero, zero_mul, add_zero, c, Fin.val_castSucc]

/-- Consecutive model exterior at all 1≤P≤r and level 2r,
on exactly the same spatial cube as full theta. -/
theorem firstModel_consecutiveBase_exterior_le_quarter {r P : ℕ} (hr : 4 ≤ r)
    (hP : 0 < P) (hPr : P ≤ r)
    {X : ℝ} (hX : Real.pi ≤ X) (hB : 0 < shiftCriticalCutoff r) :
    (∫ u in (thetaCentralCube P (shiftCriticalCutoff r))ᶜ,
      modeCofactorDensity (p := P) X (2*r-P-2) 0 u ∂positiveOrthant P) ≤
      (1/4:ℝ)*∫ u, modeCofactorDensity (p := P) X (2*r-P-2) 0 u ∂positiveOrthant P := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hP.ne')
  let P := n+1
  let L := 2*r-P
  let B := shiftCriticalCutoff r
  let μ := volume.restrict (Ioi (0:ℝ))
  have hX₂ : 2 ≤ X := by linarith [Real.pi_gt_three]
  let J := modeCofactorDensity (p := P) X (2*r-P-2) 0
  have hJ : Integrable J (positiveOrthant P) := by
    simpa only [abs_modeCofactorSignedDensity, J, positiveOrthant] using
      (modeCofactorSignedDensity_integrable (n := 2*r-P-2) (X := X) (p := P) (by linarith) 0).abs
  have hp (u : Fin P → ℝ) : J u =
      |shiftedOrthantIntegrand X (fun k _ => tailMomentWeight (L-1+k.val)) u| := by
    unfold J
    rw [← abs_modeCofactorSignedDensity, modeCofactorSignedDensity_eq_orthant]
    congr 2
    funext j k
    simp only [Fin.zero_succAbove, Fin.val_succ]
    congr 1
    dsimp [L,P]
    omega
  have h := integral_pi_compl_le_of_slices (s := Ioo 0 B) μ measurableSet_Ioo hJ
    (fun u => modeCofactorDensity_nonneg _ _ _ u) (shiftRelativeTailRatio r P X)
  have he := h (fun i => by
    unfold μ
    rw [positive_restrict_cube_compl hB]
    have hvPos : ∀ᵐ v ∂positiveOrthant n, ∀ k, v k ∈ Ioi (0:ℝ) := by
      rw [ae_all_iff]
      intro k
      exact (Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin n => volume.restrict (Ioi (0:ℝ))) (i := k)).eventually
          (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hvPos] with v hv
    let c (k : Fin (n+1)) :=
      omittedCanonicalSlicePadded tailMomentWeight (L-1) (Fin.last (n+1)) i v k.castSucc
    let f (u : ℝ) := ∑ k : Fin (n+1), c k*tailMomentWeight (L-1+k.val) u
    let C := |(Matrix.vandermonde (fun k => Real.exp (4*v k))).det| *
      ∏ k, thetaOrthantWeight X (v k)
    have hF : (fun x => J (i.insertNth x v)) = fun x => C*shiftSliceDensityWith f v X x := by
      funext x
      rw [hp]
      exact abs_consecutiveCanonicalIntegrand_insertNth tailMomentWeight (L-1) i v X x
    rw [hF, integral_const_mul, integral_const_mul, mul_left_comm (shiftRelativeTailRatio r P X)]
    apply mul_le_mul_of_nonneg_left _ (by unfold C thetaOrthantWeight; positivity)
    have hu := firstModelConsecutiveSlice_relative_tail_le (r := r)
      (by omega) hPr hX₂ hB.le c v (fun k => (hv k).le)
    simpa only [f, show ∀ k : Fin (n+1), 2*r-(n+1)+k.val-1=L-1+k.val by intro k; dsimp [L,P]; omega] using hu)
  exact he.trans
    (mul_le_mul_of_nonneg_right (shiftRelativeTailRatio_mul_lt_quarter hr hPr hX).le
      (integral_nonneg (fun _ => modeCofactorDensity_nonneg _ _ _ _)))

/-- At the zero-deficit consecutive denominator the model and full
families use the same cube with parameter r, not r+1. -/
theorem firstModel_criticalBase_exterior_le_quarter {r : ℕ} (hr : 4 ≤ r)
    {X : ℝ} (hX : Real.pi ≤ X) (hB : 0 < shiftCriticalCutoff r) :
    (∫ u in (thetaCentralCube r (shiftCriticalCutoff r))ᶜ,
      modeCofactorDensity (p := r) X (r-2) 0 u ∂positiveOrthant r) ≤
      (1/4:ℝ)*∫ u, modeCofactorDensity (p := r) X (r-2) 0 u ∂positiveOrthant r := by
  simpa only [show 2*r-r-2 = r-2 by omega] using
    firstModel_consecutiveBase_exterior_le_quarter hr (show 0 < r by omega) le_rfl hX hB

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.firstModelConsecutiveSlice_relative_tail_le

#print axioms Nuttall.LimitTwo.firstModel_criticalBase_exterior_le_quarter
