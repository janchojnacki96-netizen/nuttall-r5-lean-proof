import Nuttall.LimitTwoFullThetaCofactor
import Nuttall.ShiftSliceTailUpper
import Nuttall.ShiftRelativeTailRatio
import Nuttall.ShiftSliceFactorization
import Nuttall.ShiftedOrthantSliceBound

/-! The quantitative full-theta exterior estimate for an omitted
column. Pad its coefficient vector by zero, and add an extra frozen
node only in the upper envelope, not in the reference mass. -/

namespace Nuttall.LimitTwo

open Filter Set Matrix MeasureTheory
open scoped BigOperators

private theorem sliceDensityWith_cons_zero {n : ℕ} (f : ℝ → ℝ)
    (v : Fin n → ℝ) (X u : ℝ) :
    shiftSliceDensityWith f (Fin.cons (α := fun _ => ℝ) 0 v) X u =
      shiftSliceDensityWith f v X u * |Real.exp (4*u)-1| := by
  unfold shiftSliceDensityWith
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero, Real.exp_zero]
  ring

private theorem thetaSlicePadding_ge_two {u : ℝ} (hu : 1 ≤ u) :
    2 ≤ |Real.exp (4*u)-1| := by
  have H := Real.add_one_le_exp (4*u)
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Relative padded-slice tail from the common small polynomial
and global scalar envelope, for either the full theta or the model. -/
theorem canonicalModeSlice_relative_tail_of_envelope {r n L : ℕ} (hr : 2 ≤ r) (hpr : n+2 ≤ r)
    (hL : 2 ≤ L) (hLm : L+(n+2) ≤ 2*r) {X : ℝ} (hX : 2 ≤ X)
    (hB : 1 ≤ shiftCriticalCutoff r) (c : Fin (n+2) → ℝ) (v : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ v i) (f : ℝ → ℝ) (hf : Continuous f)
    (hcore : ∀ u ∈ Ioc (0:ℝ) (1/3),
      f u = ∑ j : Fin (n+2), c j * shiftedMoment (L+j.val-1) u)
    (henv : ∀ F : ℝ, 0 ≤ F →
      (∀ j, |c j / ((L+j.val).factorial:ℝ)| ≤ F) →
      ∀ u, 0 ≤ u →
      |f u| ≤ (2*Real.exp u)*(n+2)*F*(((2*(r:ℝ))+u)*(1+u)^(2*r))) :
    (∫ x in Ioi (shiftCriticalCutoff r), shiftSliceDensityWith f v X x) ≤
      shiftRelativeTailRatio r (n+2) X *
        ∫ x in Ioi (0:ℝ), shiftSliceDensityWith f v X x := by
  let p := n+2
  let m := 2*r
  let B := shiftCriticalCutoff r
  let w : Fin (n+1) → ℝ := Fin.cons 0 v
  let fnorm (j : Fin p) := |c j / ((L+j.val).factorial:ℝ)|
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ fnorm Finset.univ_nonempty
  have hmax (j : Fin p) : fnorm j ≤ fnorm j₀ := hj₀ j (Finset.mem_univ j)
  let H := fnorm j₀ * ∏ i, (1+Real.exp (4*v i))
  have hB₀ : 0 ≤ B := by exact zero_le_one.trans hB
  have hen (u : ℝ) (hu : 0 ≤ u) :
      |f u| ≤ (2*Real.exp u)*((n+1:ℕ)+1)*fnorm j₀*(((m:ℝ)+u)*(1+u)^m) := by
    dsimp only [m]
    push_cast
    simpa only [show ((n:ℝ)+1+1) = (n:ℝ)+2 by ring] using
      henv (fnorm j₀) (abs_nonneg _) hmax u hu
  have hU := shiftSlice_tail_mass_upper_of_envelope (m := m) (by omega)
    f w (F := fnorm j₀) (abs_nonneg _) hf hen hX hB₀
  have hw : fnorm j₀ * ∏ i, (1+Real.exp (4*w i)) = 2*H := by
    simp only [w, H, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero, Real.exp_zero]
    ring
  have hwide : IntegrableOn (shiftSliceDensityWith f w X) (Ioi B) :=
    hU.1.mono_set (fun _ hx => hB₀.trans_lt hx)
  have hc : Continuous (shiftSliceDensityWith f v X) := by
    unfold shiftSliceDensityWith thetaOrthantWeight
    fun_prop
  have hpoint (u : ℝ) (hu : u ∈ Ioi B) :
      shiftSliceDensityWith f v X u ≤ (1/2:ℝ)*shiftSliceDensityWith f w X u := by
    have H := mul_le_mul_of_nonneg_left (thetaSlicePadding_ge_two (hB.trans hu.le))
      (shiftSliceDensityWith_nonneg f v X u)
    change _ ≤ (1/2:ℝ)*shiftSliceDensityWith f (Fin.cons (α := fun _ => ℝ) 0 v) X u
    rw [sliceDensityWith_cons_zero]
    linarith
  have hIoi : IntegrableOn (shiftSliceDensityWith f v X) (Ioi B) := by
    refine (hwide.const_mul (1/2:ℝ)).mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simpa only [Real.norm_eq_abs, abs_of_nonneg (shiftSliceDensityWith_nonneg _ _ _ _)] using hpoint u hu
  have hInt : IntegrableOn (shiftSliceDensityWith f v X) (Ioi 0) := by
    have hIcc : IntegrableOn (shiftSliceDensityWith f v X) (Icc 0 B) := hc.integrableOn_Icc
    refine (integrableOn_union.mpr ⟨hIcc, hIoi⟩).mono_set ?_
    intro u hu
    exact (le_or_gt u B).elim (fun huB => Or.inl ⟨hu.le,huB⟩) Or.inr
  let Q := Ioc (0:ℝ) (1/3)
  have heq : EqOn (shiftSliceDensityWith f v X) (shiftSliceDensity L c v X) Q := by
    intro u hu
    unfold shiftSliceDensityWith shiftSliceDensity
    rw [hcore _ hu]
  have hsub : Q ⊆ Ioi 0 := fun _ hu => hu.1
  have hIntCore : IntegrableOn (shiftSliceDensity L c v X) Q :=
    (hInt.mono_set hsub).congr_fun heq measurableSet_Ioc
  have hD := shiftSlice_central_core_mass_lower hL (by omega : n ≤ p) c j₀ hmax v hv
    (by linarith) hIntCore
  have hqc :=
    setIntegral_mono_set hInt (Eventually.of_forall (shiftSliceDensityWith_nonneg f v X))
      (Eventually.of_forall hsub)
  rw [setIntegral_congr_fun measurableSet_Ioc heq] at hqc
  have hU' :
      (∫ x in Ioi B, shiftSliceDensityWith f v X x) ≤
        (m:ℝ)*(p:ℝ)*2^p*H*(m.factorial:ℝ)*Real.exp (-X*Real.exp (4*B)/2) := by
    refine (setIntegral_mono_on hIoi (hwide.const_mul (1/2:ℝ)) measurableSet_Ioi hpoint).trans ?_
    rw [integral_const_mul]
    have hU₂ : (∫ x in Ioi B, shiftSliceDensityWith f w X x) ≤
        (m:ℝ)*(p:ℝ)*2^p*(fnorm j₀ * ∏ i, (1+Real.exp (4*w i))) *
          (m.factorial:ℝ)*Real.exp (-X*Real.exp (4*B)/2) := by
      simpa only [p, Nat.cast_add, Nat.cast_one, Nat.cast_succ, fnorm] using hU.2
    rw [hw] at hU₂
    nlinarith only [hU₂]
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
  have hR : 0 ≤ shiftRelativeTailRatio r p X := by unfold shiftRelativeTailRatio; dsimp; positivity
  have hA : a ≤ (8:ℝ)^(m-p-1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hR' : 16*(m:ℝ)*(p:ℝ)*2^p*a*b*(m.factorial:ℝ)*e₁ ≤ shiftRelativeTailRatio r p X := by
    unfold shiftRelativeTailRatio
    change _ ≤ 16*(m:ℝ)*(p:ℝ)*2^p*8^(m-p-1)*(192*(p:ℝ))^(2*p)*(m.factorial:ℝ)*e₁
    unfold b
    gcongr
  change _ ≤ shiftRelativeTailRatio r p X * _
  calc
    _ ≤ _ := hU'
    _ = (16*(m:ℝ)*(p:ℝ)*2^p*a*b*(m.factorial:ℝ)*e₁)*(H*a⁻¹*b⁻¹*e₂/16) := by
      rw [he]
      field_simp [ha.ne', hb.ne']
      <;> ring
    _ ≤ shiftRelativeTailRatio r p X * (H*a⁻¹*b⁻¹*e₂/16) := by
      have hH : 0 ≤ H := by unfold H fnorm; positivity
      gcongr
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← ha', ← hb']
      exact hD.trans hqc

/-- Relative tail for a slice with one more coefficient than there are
total (free plus frozen) nodes. The same cutoff and penalty as §3
work: the factor two in the padded reference exactly cancels
the factor at least two on the exterior. -/
theorem fullModeSlice_relative_tail_le {r n L : ℕ} (hr : 2 ≤ r) (hpr : n+2 ≤ r)
    (hL : 2 ≤ L) (hLm : L+(n+2) ≤ 2*r) {X : ℝ} (hX : 2 ≤ X)
    (hB : 1 ≤ shiftCriticalCutoff r) (c : Fin (n+2) → ℝ) (v : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ v i) :
    (∫ x in Ioi (shiftCriticalCutoff r), shiftSliceDensity L c v X x) ≤
      shiftRelativeTailRatio r (n+2) X *
        ∫ x in Ioi (0:ℝ), shiftSliceDensity L c v X x := by
  let f (u : ℝ) := ∑ j : Fin (n+2), c j * shiftedMoment (L+j.val-1) u
  have hf : Continuous f := by
    have H (j : Fin (n+2)) : Continuous (shiftedMoment (L+j.val-1)) := by
      rw [show L+j.val-1 = (L+j.val-2)+1 by omega]
      exact continuous_shiftedMoment_succ _
    unfold f
    fun_prop
  refine canonicalModeSlice_relative_tail_of_envelope hr hpr hL hLm hX hB c v hv f hf
    (fun _ _ => rfl) ?_
  intro F hF hmax u hu
  have H := abs_shiftedMoment_linearCombination_le_envelope (by omega : 1 ≤ L)
    (m := 2*r) (by omega) c hu hmax
  simpa only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc, mul_assoc] using H

private noncomputable def omittedCanonicalSliceCofactor {n : ℕ} (F : ℕ → ℝ → ℝ) (a : ℕ)
    (j : Fin (n+2)) (i : Fin (n+1)) (v : Fin n → ℝ) (k : Fin (n+1)) : ℝ :=
  (-1:ℝ)^(k.val+i.val) *
    (Matrix.of fun (b d : Fin n) => F (a+(j.succAbove (k.succAbove b)).val) (v d)).det

noncomputable def omittedCanonicalSlicePadded {n : ℕ} (F : ℕ → ℝ → ℝ) (a : ℕ)
    (j : Fin (n+2)) (i : Fin (n+1)) (v : Fin n → ℝ) : Fin (n+2) → ℝ :=
  j.insertNth 0 (omittedCanonicalSliceCofactor F a j i v)

private theorem det_omittedCanonicalSlice_eq_padded {n : ℕ} (F : ℕ → ℝ → ℝ) (a : ℕ)
    (j : Fin (n+2)) (i : Fin (n+1)) (v : Fin n → ℝ) (x : ℝ) :
    (Matrix.of fun (k l : Fin (n+1)) =>
      F (a+(j.succAbove k).val) (i.insertNth (α := fun _ => ℝ) x v l)).det =
      ∑ k : Fin (n+2), omittedCanonicalSlicePadded F a j i v k * F (a+k.val) x := by
  rw [Matrix.det_succ_column _ i, Fin.sum_univ_succAbove _ j]
  simp only [omittedCanonicalSlicePadded, Fin.insertNth_apply_same, zero_mul,
    Fin.insertNth_apply_succAbove, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  have E : (Matrix.of fun (h l : Fin (n+1)) =>
      F (a+(j.succAbove h).val) (i.insertNth (α := fun _ => ℝ) x v l)).submatrix
        k.succAbove i.succAbove =
      Matrix.of fun (b d : Fin n) => F (a+(j.succAbove (k.succAbove b)).val) (v d) := by
    ext b d
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.insertNth_apply_succAbove]
  rw [E]
  simp only [omittedCanonicalSliceCofactor, Matrix.of_apply, Fin.insertNth_apply_same]
  ring

private noncomputable def omittedShiftSlicePadded {n : ℕ} (a : ℕ)
    (j : Fin (n+2)) (i : Fin (n+1)) (v : Fin n → ℝ) : Fin (n+2) → ℝ :=
  omittedCanonicalSlicePadded shiftedMoment a j i v

/-- Every omitted-column slice, for any supplied weights, factors into
the fixed Vandermonde and its padded scalar combination. -/
theorem abs_omittedCanonicalIntegrand_insertNth {n : ℕ} (F : ℕ → ℝ → ℝ) (a : ℕ)
    (j : Fin (n+2)) (i : Fin (n+1)) (v : Fin n → ℝ) (X x : ℝ) :
    |shiftedOrthantIntegrand X (fun k _ => F (a+(j.succAbove k).val))
      (i.insertNth (α := fun _ => ℝ) x v)| =
      (|(Matrix.vandermonde (fun k => Real.exp (4*v k))).det| *
        ∏ k, thetaOrthantWeight X (v k)) *
          shiftSliceDensityWith (fun u => ∑ k : Fin (n+2), omittedCanonicalSlicePadded F a j i v k *
            F (a+k.val) u) v X x := by
  have hV : (fun k => Real.exp (4*i.insertNth (α := fun _ => ℝ) x v k)) =
      i.insertNth (α := fun _ => ℝ) (Real.exp (4*x)) (fun k => Real.exp (4*v k)) := by
    apply funext
    rw [i.forall_iff_succAbove]
    simp
  have hW : |∏ k, thetaOrthantWeight X (i.insertNth (α := fun _ => ℝ) x v k)| =
      thetaOrthantWeight X x * ∏ k, thetaOrthantWeight X (v k) := by
    rw [Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [abs_of_nonneg (by unfold thetaOrthantWeight; positivity)]
  unfold shiftedOrthantIntegrand shiftSliceDensityWith
  rw [abs_mul, abs_mul, det_omittedCanonicalSlice_eq_padded, hV, abs_vandermonde_insertNth, hW]
  ring

/-- An actual omitted-column orthant slice factors into a fixed
Vandermonde weight and precisely the padded slice controlled above. -/
theorem abs_fullModeCofactorIntegrand_insertNth {n : ℕ} (a : ℕ)
    (j : Fin (n+2)) (i : Fin (n+1)) (v : Fin n → ℝ) (X x : ℝ) :
    |fullModeCofactorIntegrand X a j (i.insertNth (α := fun _ => ℝ) x v)| =
      (|(Matrix.vandermonde (fun k => Real.exp (4*v k))).det| *
        ∏ k, thetaOrthantWeight X (v k)) *
          shiftSliceDensity (a+1) (omittedShiftSlicePadded a j i v) v X x := by
  simpa only [fullModeCofactorIntegrand, shiftSliceDensity, shiftSliceDensityWith,
    omittedShiftSlicePadded, show ∀ k : Fin (n+2), a+1+k.val-1=a+k.val by intro k; omega]
    using abs_omittedCanonicalIntegrand_insertNth shiftedMoment a j i v X x

/-- Relative exterior for every actual omitted column of the full theta
orthant, with the original §3 spatial cutoff. -/
theorem fullModeCofactor_exterior_le {r n a : ℕ} (hr : 4 ≤ r) (hpr : n+2 ≤ r)
    (ha : 1 ≤ a) (hdeg : a+1+(n+2) ≤ 2*r) {X : ℝ} (hX : Real.pi ≤ X)
    (hB : 1 ≤ shiftCriticalCutoff r) (j : Fin (n+2)) :
    (∫ u in (thetaCentralCube (n+1) (shiftCriticalCutoff r))ᶜ,
      |fullModeCofactorIntegrand X a j u| ∂positiveOrthant (n+1)) ≤
      (((n+1:ℕ):ℝ)*shiftRelativeTailRatio r (n+2) X) *
        ∫ u, |fullModeCofactorIntegrand X a j u| ∂positiveOrthant (n+1) := by
  have hX₂ : 2 ≤ X := by linarith [Real.pi_gt_three]
  unfold fullModeCofactorIntegrand
  apply integral_shiftedOrthant_compl_le_of_slices (by linarith : 0 < shiftCriticalCutoff r)
    (by linarith : 0 < X)
  intro i
  have hvPos : ∀ᵐ v ∂positiveOrthant n, ∀ k, v k ∈ Ioi (0:ℝ) := by
    rw [ae_all_iff]
    intro k
    exact (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin n => volume.restrict (Ioi (0:ℝ))) (i := k)).eventually
        (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hvPos] with v hv
  let G x := |fullModeCofactorIntegrand X a j (i.insertNth (α := fun _ => ℝ) x v)|
  let C := |(Matrix.vandermonde (fun k => Real.exp (4*v k))).det| *
    ∏ k, thetaOrthantWeight X (v k)
  have he : G = fun x => C*shiftSliceDensity (a+1) (omittedShiftSlicePadded a j i v) v X x :=
    funext (abs_fullModeCofactorIntegrand_insertNth a j i v X)
  change (∫ x in Ioi (shiftCriticalCutoff r), G x) ≤
    shiftRelativeTailRatio r (n+2) X * ∫ x in Ioi 0, G x
  rw [he, integral_const_mul, integral_const_mul, mul_left_comm (shiftRelativeTailRatio r (n+2) X)]
  exact mul_le_mul_of_nonneg_left
    (fullModeSlice_relative_tail_le (by omega) hpr (by omega) hdeg hX₂ hB
      (omittedShiftSlicePadded a j i v) v (fun k => (mem_Ioi.mp (hv k)).le))
    (by unfold C thetaOrthantWeight; positivity)

theorem fullModeCofactor_exterior_le_quarter {r n a : ℕ} (hr : 4 ≤ r) (hpr : n+2 ≤ r)
    (ha : 1 ≤ a) (hdeg : a+1+(n+2) ≤ 2*r) {X : ℝ} (hX : Real.pi ≤ X)
    (hB : 1 ≤ shiftCriticalCutoff r) (j : Fin (n+2)) :
    (∫ u in (thetaCentralCube (n+1) (shiftCriticalCutoff r))ᶜ,
      |fullModeCofactorIntegrand X a j u| ∂positiveOrthant (n+1)) ≤
      (1/4:ℝ)*∫ u, |fullModeCofactorIntegrand X a j u| ∂positiveOrthant (n+1) := by
  refine (fullModeCofactor_exterior_le hr hpr ha hdeg hX hB j).trans ?_
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun _ => abs_nonneg _))
  have h := (shiftRelativeTailRatio_mul_lt_quarter hr hpr hX).le
  exact (mul_le_mul_of_nonneg_right (by push_cast; linarith)
    (by unfold shiftRelativeTailRatio; dsimp; positivity)).trans h

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.fullModeSlice_relative_tail_le

#print axioms Nuttall.LimitTwo.fullModeCofactor_exterior_le_quarter
