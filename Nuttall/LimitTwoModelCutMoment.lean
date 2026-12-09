import Nuttall.LimitTwoModeCofactorBudgetAsymptotic
import Nuttall.LimitTwoFirstModeExtrapolation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The fixed positive reference measure in §6, with the exponent kept
out of the density. No cutoff or reference measure is changed when
the integration level changes. -/

namespace Nuttall.LimitTwo

open Filter Set Matrix MeasureTheory
open scoped BigOperators

noncomputable def modelCutGammaDensity {p : ℕ} (X : ℝ) (n : ℕ) (u : Fin p → ℝ) : ℝ :=
  ((∏ i : Fin p, u i^n) * (∏ i, Real.exp (5*u i-X*Real.exp (4*u i)))) *
    (|(Matrix.vandermonde u).det| * |(Matrix.vandermonde (fun i => Real.exp (4*u i))).det|)

noncomputable def modelCutGammaRef {p : ℕ} (X : ℝ) (z : (Fin p → ℝ) × ℝ) : ℝ :=
  modelCutGammaDensity X 0 z.1 * (nodePolynomial z.1).eval z.2 * Real.exp (-z.2)

noncomputable def modelCutGammaVar {p : ℕ} (z : (Fin p → ℝ) × ℝ) : ℝ :=
  z.2 * ∏ i : Fin p, z.1 i

noncomputable def modelCutGammaProd (p : ℕ) (B : ℝ) : Measure ((Fin p → ℝ) × ℝ) :=
  (volume.restrict (Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B))).prod
    (volume.restrict (Ioi B))

noncomputable def modelCutGammaMeasure (p : ℕ) (X B : ℝ) : Measure ((Fin p → ℝ) × ℝ) :=
  (modelCutGammaProd p B).withDensity (fun z => ENNReal.ofReal (modelCutGammaRef X z))

private theorem modelCutGammaDensity_continuous (p : ℕ) (X : ℝ) (n : ℕ) :
    Continuous (modelCutGammaDensity (p := p) X n) := by
  unfold modelCutGammaDensity
  simp only [Matrix.det_vandermonde]
  fun_prop

private theorem modelCutGammaRef_continuous (p : ℕ) (X : ℝ) :
    Continuous (modelCutGammaRef (p := p) X) := by
  unfold modelCutGammaRef
  simp_rw [nodePolynomial_eval]
  have h := modelCutGammaDensity_continuous p X 0
  fun_prop

private theorem modelCutGammaVar_continuous (p : ℕ) :
    Continuous (modelCutGammaVar (p := p)) := by
  unfold modelCutGammaVar
  fun_prop

private theorem modelCutGamma_support (p : ℕ) (B : ℝ) :
    ∀ᵐ z ∂modelCutGammaProd p B, z.1 ∈ Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B) ∧ z.2 ∈ Ioi B := by
  unfold modelCutGammaProd
  change ∀ᵐ z ∂_, z ∈ Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B) ×ˢ Ioi B
  rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Icc.prod measurableSet_Ioi)]
  filter_upwards [ae_restrict_mem (measurableSet_Icc :
    MeasurableSet (Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B)))] with u hu
  exact (ae_restrict_mem measurableSet_Ioi).mono (fun y hy => ⟨hu,hy⟩)

private theorem modelCutGammaRef_nonneg {p : ℕ} {u : Fin p → ℝ} {y B : ℝ}
    (hu : ∀ i, u i ≤ B) (hy : B ≤ y) (X : ℝ) :
    0 ≤ modelCutGammaRef X (u,y) := by
  unfold modelCutGammaRef modelCutGammaDensity
  rw [nodePolynomial_eval]
  exact mul_nonneg (mul_nonneg (by simp; positivity)
    (Finset.prod_nonneg (fun i _ => sub_nonneg.mpr ((hu i).trans hy)))) (Real.exp_nonneg _)

theorem modelCutGammaVar_nonneg_ae (p : ℕ) {X B : ℝ} (hB : 0 ≤ B) :
    ∀ᵐ z ∂modelCutGammaMeasure p X B, 0 ≤ modelCutGammaVar z := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [modelCutGamma_support p B] with z hz
  change 0 ≤ z.2 * ∏ i : Fin p, z.1 i
  exact mul_nonneg (hB.trans hz.2.le) (Finset.prod_nonneg (fun i _ => hz.1.1 i))

private theorem modelCutGamma_integrand_eq {p : ℕ} (X : ℝ) (n : ℕ) (z : (Fin p → ℝ) × ℝ) :
    modelCutGammaRef X z * (modelCutGammaVar z)^n =
      modelCutGammaDensity X n z.1 * (z.2^n * (nodePolynomial z.1).eval z.2 * Real.exp (-z.2)) := by
  unfold modelCutGammaRef modelCutGammaVar modelCutGammaDensity
  simp only [pow_zero, Finset.prod_const_one, one_mul, mul_pow, Finset.prod_pow]
  ring

private theorem modelCutGamma_integrand_integrable (p : ℕ) (X : ℝ) {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    Integrable (fun z => modelCutGammaRef X z*(modelCutGammaVar z)^n) (modelCutGammaProd p B) := by
  let L (w : Fin p → ℝ) := modelCutGammaDensity X n w
  let G (y : ℝ) := y^(n+p)*Real.exp (-y)
  have hL : IntegrableOn L (Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B)) :=
    (modelCutGammaDensity_continuous p X n).integrableOn_Icc
  have hG : IntegrableOn G (Ioi B) := by
    simpa [G] using polyGamma_integrable (1 : Polynomial ℝ) (n+p) hB
  have H := hL.mul_prod hG
  refine H.mono' ?_ ?_
  · exact ((modelCutGammaRef_continuous p X).mul ((modelCutGammaVar_continuous p).pow n)).aestronglyMeasurable
  · filter_upwards [modelCutGamma_support p B] with z hz
    rw [modelCutGamma_integrand_eq]
    have hy : 0 ≤ z.2 := hB.trans hz.2.le
    have hu : ∀ i, 0 ≤ z.1 i := hz.1.1
    have hV : 0 ≤ (nodePolynomial z.1).eval z.2 := by
      rw [nodePolynomial_eval]
      exact Finset.prod_nonneg (fun i _ => sub_nonneg.mpr ((hz.1.2 i).trans hz.2.le))
    have hP : (nodePolynomial z.1).eval z.2 ≤ z.2^p := by
      rw [nodePolynomial_eval]
      have H : (∏ i : Fin p, (z.2-z.1 i)) ≤ ∏ i : Fin p, z.2 :=
        Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr ((hz.1.2 i).trans hz.2.le))
          (fun i _ => sub_le_self _ (hu i))
      simpa using H
    have hnn : 0 ≤ L z.1 := by
      unfold L modelCutGammaDensity
      exact mul_nonneg
        (mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hu i) _) (by positivity))
        (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn
      (mul_nonneg (mul_nonneg (pow_nonneg hy _) hV) (Real.exp_nonneg _)))]
    change _ ≤ L z.1*(z.2^(n+p)*Real.exp (-z.2))
    rw [pow_add]
    gcongr

/-- The locally cut gamma integral for the actual model is exactly
a positive power moment of Y∏u_i for a common reference measure. -/
theorem modelCutGammaMoment_eq (p : ℕ) (X : ℝ) {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    Integrable (fun z => (modelCutGammaVar z)^n) (modelCutGammaMeasure p X B) ∧
    powerMoment (modelCutGammaMeasure p X B) modelCutGammaVar n =
      ∫ u in Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B),
        modelCutGammaDensity X n u * polyGammaIntegral B (nodePolynomial u) n := by
  have hMeas : Measurable (fun z => ENNReal.ofReal (modelCutGammaRef (p := p) X z)) :=
    (modelCutGammaRef_continuous p X).measurable.ennreal_ofReal
  have hFn := modelCutGamma_integrand_integrable p X hB n
  have hEq : (fun z => (ENNReal.ofReal (modelCutGammaRef (p := p) X z)).toReal •
      (modelCutGammaVar z)^n) =ᵐ[modelCutGammaProd p B]
      (fun z => modelCutGammaRef X z*(modelCutGammaVar z)^n) := by
    filter_upwards [modelCutGamma_support p B] with z hz
    rw [ENNReal.toReal_ofReal (modelCutGammaRef_nonneg hz.1.2 hz.2.le X), smul_eq_mul]
  constructor
  · unfold modelCutGammaMeasure
    apply (integrable_withDensity_iff_integrable_smul' hMeas (Eventually.of_forall
      (fun _ => ENNReal.ofReal_lt_top))).mpr
    exact hFn.congr hEq.symm
  · unfold powerMoment modelCutGammaMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hMeas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), integral_congr_ae hEq]
    unfold modelCutGammaProd
    rw [integral_prod _ hFn]
    simp_rw [modelCutGamma_integrand_eq, integral_const_mul, polyGammaIntegral]

private theorem modelCutGammaNode_integrable (p : ℕ) (X : ℝ) {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    IntegrableOn (fun u : Fin p → ℝ =>
      modelCutGammaDensity X n u * polyGammaIntegral B (nodePolynomial u) n)
      (Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B)) := by
  have H := (modelCutGamma_integrand_integrable p X hB n).integral_prod_left
  apply H.congr
  apply Eventually.of_forall
  intro u
  simp_rw [modelCutGamma_integrand_eq, integral_const_mul, polyGammaIntegral]

theorem modeCofactorBaseScale_eq_inv_normalizer (p n : ℕ) :
    modeCofactorBaseScale p n = (modeNormalizer p (n+1))⁻¹ := by
  unfold modeCofactorBaseScale modeNormalizer
  simp only [Fin.prod_univ_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ]
  rw [_root_.mul_inv_rev, Finset.prod_inv_distrib]
  have E : (∏ j : Fin p, ((n+(j.val+1)).factorial:ℝ)) =
      ∏ j ∈ Finset.range p, ((n+1+j).factorial:ℝ) := by
    rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ => ((n+1+j).factorial:ℝ))]
    apply Finset.prod_congr rfl
    intro j _
    exact congrArg (fun k : ℕ => (k.factorial:ℝ)) (by omega)
  rw [E, show p+(n+1)=n+(p+1) by omega]
  have hn : (n.factorial:ℝ) ≠ 0 := by positivity
  rw [div_eq_mul_inv]
  field_simp [hn]
  <;> ring

/-- At the actual model's physical base cofactor, truncating both the
spatial cube and the small signed Y part costs only a bounded factor.
A fixed factor suffices for log-convex extrapolation; no
unsupported asymptotic equality is used. -/
theorem firstModel_baseCutMoment_sandwich {P n : ℕ} {q X B : ℝ}
    (h : ModeCofactorBudgetHyp P n q X B)
    (hε : modeCofactorRelativeTailBudget P n X B ≤ 1/2) :
    let Z := normalizedModeMoment (modelCutGammaMeasure P X B) modelCutGammaVar P (n+1)
    let I := modeCofactorIntegral X n (0 : Fin (P+1))
    0 < Z ∧ 0 < I ∧ Z/4 ≤ I ∧ I ≤ 4*Z := by
  intro Z I
  let Q := Icc (fun _ : Fin P => (0:ℝ)) (fun _ => B)
  let C := modeCofactorCompactMass X B n (0 : Fin (P+1))
  let T := modeCofactorExteriorMass X B n (0 : Fin (P+1))
  let f := modeCofactorDensity X n (0 : Fin (P+1))
  let W := modelCutGammaDensity (p := P) X (n+1)
  let M (u : Fin P → ℝ) := modeCofactorBaseScale P n * (W u * polyGammaIntegral B (nodePolynomial u) (n+1))
  have hB : 0 ≤ B := by linarith [h.B_ge]
  have hFi : IntegrableOn f Q := (modeCofactorDensity_continuous X n _).integrableOn_Icc
  have hMi : IntegrableOn M Q := (modelCutGammaNode_integrable P X hB (n+1)).const_mul _
  have hM : (∫ u in Q, M u) = Z := by
    change _ = normalizedModeMoment (modelCutGammaMeasure P X B) modelCutGammaVar P (n+1)
    unfold M normalizedModeMoment
    rw [integral_const_mul, modeCofactorBaseScale_eq_inv_normalizer,
      (modelCutGammaMoment_eq P X hB (n+1)).2, div_eq_mul_inv, mul_comm]
  have hpt (u : Fin P → ℝ) (hu : u ∈ Q) :
      (1/2:ℝ)*M u ≤ f u ∧ f u ≤ (3/2:ℝ)*M u := by
    have hc : B ≤ (((n+1)+P+1:ℕ):ℝ)/4*Real.exp (-2) := by
      exact h.B_cut.trans (by gcongr; omega)
    have hY := abs_polyGammaSmall_le_half u hB hu.1 hu.2 (n+1) hc
    let J := polyGammaIntegral B (nodePolynomial u) (n+1)
    have hcut : (1/2:ℝ)*J ≤ polyGammaIntegral 0 (nodePolynomial u) (n+1) ∧
        polyGammaIntegral 0 (nodePolynomial u) (n+1) ≤ (3/2:ℝ)*J := by
      rw [polyGammaIntegral_split _ _ hB]
      exact ⟨by linarith only [(abs_le.mp hY).1], by linarith only [(abs_le.mp hY).2]⟩
    have hW : 0 ≤ W u := by
      unfold W modelCutGammaDensity
      exact mul_nonneg (mul_nonneg (Finset.prod_nonneg (fun i _ => pow_nonneg (hu.1 i) _))
        (by positivity)) (by positivity)
    have hS := (modeCofactorBaseScale_pos P n).le
    have he := modeCofactorDensity_zero_eq_cube X n hB h.B_cut u hu.1 hu.2
    rw [inverseMomentCubeDensity_eq_explicit] at he
    change f u = modeCofactorBaseScale P n * (W u * polyGammaIntegral 0 (nodePolynomial u) (n+1)) at he
    rw [he]
    constructor
    · have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcut.1 hW) hS
      change _ ≤ _ at H
      convert H using 1 <;> (unfold M; ring)
    · have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcut.2 hW) hS
      convert H using 1 <;> (unfold M; ring)
  have hc₁ : (1/2:ℝ)*Z ≤ C := by
    rw [← hM, ← integral_const_mul]
    exact setIntegral_mono_on (hMi.const_mul _) hFi measurableSet_Icc (fun u hu => (hpt u hu).1)
  have hc₂ : C ≤ (3/2:ℝ)*Z := by
    rw [← hM, ← integral_const_mul]
    exact setIntegral_mono_on hFi (hMi.const_mul _) measurableSet_Icc (fun u hu => (hpt u hu).2)
  obtain ⟨hc, ht⟩ := modeCofactorDensity_relative_tail_le h.nodes_pos (0 : Fin (P+1))
    h.X_ge h.B_ge h.B_cut h.B_start
  have hT : T ≤ (1/2:ℝ)*C :=
    (div_le_iff₀ hc).mp (ht.trans hε)
  change 0 < C at hc
  obtain ⟨hI₁,hI₂⟩ := modeCofactorIntegral_cube_exterior_bounds h.X_ge hB h.B_cut (0 : Fin (P+1))
  change |I| ≤ C+T at hI₁
  change C-T ≤ I at hI₂
  have hZ : 0 < Z := by linarith only [hc,hc₂]
  exact ⟨hZ,by linarith only [hc,hT,hI₂],by linarith only [hc₁,hT,hI₂],
    by linarith only [le_abs_self I,hI₁,hT,hc₂,hZ.le]⟩

/-- Real first-model one-deficit extrapolation with an explicit
constant. The rank P is held fixed and the three integration
levels correspond to n=P−3,P−2,P−1 respectively. -/
theorem firstModel_low_cofactor_extrapolation_eventually_compact (T : ℝ) :
    ∀ᶠ P : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T,
      let I (l : ℕ) := modeCofactorIntegral (Real.pi*Real.exp (4*t)) l (0 : Fin (P+1))
      0 < I (P-3) ∧ 0 < I (P-2) ∧ 0 < I (P-1) ∧
        (I (P-2))^2 ≤ 768*I (P-3)*I (P-1) := by
  let M := Real.pi*Real.exp (4*T)
  filter_upwards [eventually_ge_atTop (4:ℕ), modeCofactorBudgetHyp_eventually_logCut M] with P hP H
  intro t ht I
  let X := Real.pi*Real.exp (4*t)
  let B := Real.log P
  let n := P-3
  let ν := modelCutGammaMeasure P X B
  let V := modelCutGammaVar (p := P)
  let A (l : ℕ) := normalizedModeMoment ν V P (l+1)
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three])
    (Real.one_le_exp_iff.mpr (by linarith [ht.1]))
  have hXM : X ≤ M := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) Real.pi_pos.le
  have hB : 0 ≤ B := Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega))
  have hs (l : ℕ) (hl : n ≤ l) (hl' : l ≤ n+2) :
      0 < A l ∧ 0 < I l ∧ A l/4 ≤ I l ∧ I l ≤ 4*A l := by
    obtain ⟨hb,he⟩ := H P l (by omega) (by omega) (by omega) (by omega) X hX hXM
    exact firstModel_baseCutMoment_sandwich hb he
  have H0 := hs n le_rfl (by omega)
  have H1 := hs (n+1) (by omega) (by omega)
  have H2 := hs (n+2) (by omega) le_rfl
  have hb (j : ℕ) (hj : j ≤ 2) : 0 < powerMoment ν V (n+1+j) := by
    have Hpos := (hs (n+j) (by omega) (by omega)).1
    change 0 < powerMoment ν V (n+j+1) / modeNormalizer P (n+j+1) at Hpos
    rw [show n+1+j=n+j+1 by omega]
    exact (div_pos_iff_of_pos_right (modeNormalizer_pos _ _)).mp Hpos
  have hM := normalizedModeMoment_extrapolate_one ν V P (n+1) (by omega)
    (modelCutGammaVar_nonneg_ae P hB) (fun j _ => (modelCutGammaMoment_eq P X hB _).1) hb
  have hcut : (A (n+1))^2 ≤ 3*A n*A (n+2) := by
    convert hM using 1 <;> (unfold A; try congr 2; omega)
  have Hfinal := firstMode_extrapolation_transfer 1 (C := 3) (κ := 4)
    (a := A (n+1)) (b := A n) (d := A (n+2)) (A := I (n+1)) (B := I n) (D := I (n+2))
    (by norm_num) (by norm_num) H1.2.1.le H2.1.le H0.2.1.le H1.2.2.2
    (by linarith only [H0.2.2.1]) (by linarith only [H2.2.2.1])
    (by simpa only [Nat.reduceAdd, pow_one] using hcut)
  have h1 : n+1=P-2 := by dsimp [n]; omega
  have h2 : n+2=P-1 := by dsimp [n]; omega
  refine ⟨H0.2.1, h1 ▸ H1.2.1, h2 ▸ H2.2.1, ?_⟩
  rw [← h1, ← h2]
  norm_num at Hfinal
  exact Hfinal

/-- Real first-model two-deficit extrapolation with an explicit
constant. The rank P is held fixed and the four integration
levels correspond to n=P−4 through P−1. -/
theorem firstModel_two_deficit_cofactor_extrapolation_eventually_compact (T : ℝ) :
    ∀ᶠ P : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T,
      let I (l : ℕ) := modeCofactorIntegral (Real.pi*Real.exp (4*t)) l (0 : Fin (P+1))
      0 < I (P-4) ∧ 0 < I (P-2) ∧ 0 < I (P-1) ∧
        (I (P-2))^3 ≤ 110592*I (P-4)*(I (P-1))^2 := by
  let M := Real.pi*Real.exp (4*T)
  filter_upwards [eventually_ge_atTop (8:ℕ), modeCofactorBudgetHyp_eventually_logCut_fixedDeficit M] with P hP H
  intro t ht I
  let X := Real.pi*Real.exp (4*t)
  let B := Real.log P
  let n := P-4
  let ν := modelCutGammaMeasure P X B
  let V := modelCutGammaVar (p := P)
  let A (l : ℕ) := normalizedModeMoment ν V P (l+1)
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three])
    (Real.one_le_exp_iff.mpr (by linarith [ht.1]))
  have hXM : X ≤ M := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) Real.pi_pos.le
  have hB : 0 ≤ B := Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega))
  have hs (l : ℕ) (hl : n ≤ l) (hl' : l ≤ n+3) :
      0 < A l ∧ 0 < I l ∧ A l/4 ≤ I l ∧ I l ≤ 4*A l := by
    obtain ⟨hb,he⟩ := H P l (by omega) (by omega) (by omega) (by omega) X hX hXM
    exact firstModel_baseCutMoment_sandwich hb he
  have H0 := hs n le_rfl (by omega)
  have H2 := hs (n+2) (by omega) (by omega)
  have H3 := hs (n+3) (by omega) le_rfl
  have hb (j : ℕ) (hj : j ≤ 3) : 0 < powerMoment ν V (n+1+j) := by
    have Hpos := (hs (n+j) (by omega) (by omega)).1
    change 0 < powerMoment ν V (n+j+1) / modeNormalizer P (n+j+1) at Hpos
    rw [show n+1+j=n+j+1 by omega]
    exact (div_pos_iff_of_pos_right (modeNormalizer_pos _ _)).mp Hpos
  have hM := normalizedModeMoment_extrapolate_two ν V P (n+1) (by omega)
    (modelCutGammaVar_nonneg_ae P hB) (fun j _ => (modelCutGammaMoment_eq P X hB _).1) hb
  have hcut : (A (n+2))^3 ≤ 27*A n*(A (n+3))^2 := by
    convert hM using 1 <;> (unfold A; try congr 2; omega)
  have Hfinal := firstMode_extrapolation_transfer 2 (C := 27) (κ := 4)
    (a := A (n+2)) (b := A n) (d := A (n+3)) (A := I (n+2)) (B := I n) (D := I (n+3))
    (by norm_num) (by norm_num) H2.2.1.le H3.1.le H0.2.1.le H2.2.2.2
    (by linarith only [H0.2.2.1]) (by linarith only [H3.2.2.1])
    (by simpa only [Nat.reduceAdd] using hcut)
  have h2 : n+2=P-2 := by dsimp [n]; omega
  have h3 : n+3=P-1 := by dsimp [n]; omega
  refine ⟨H0.2.1, h2 ▸ H2.2.1, h3 ▸ H3.2.1, ?_⟩
  rw [← h2, ← h3]
  norm_num at Hfinal
  exact Hfinal

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.modelCutGammaMoment_eq

#print axioms Nuttall.LimitTwo.firstModel_baseCutMoment_sandwich

#print axioms Nuttall.LimitTwo.firstModel_low_cofactor_extrapolation_eventually_compact

#print axioms Nuttall.LimitTwo.firstModel_two_deficit_cofactor_extrapolation_eventually_compact
