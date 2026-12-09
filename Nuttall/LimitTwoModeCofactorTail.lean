import Nuttall.LimitTwoModeCofactorMass
import Nuttall.LimitTwoTodaTailDerivative
import Nuttall.TailMoments

/-!
Independent absolute tail bound for every omitted-column first-mode
cofactor, without using the quotient or any positivity of that cofactor.
-/

namespace Nuttall.LimitTwo

open Matrix MeasureTheory Set
open scoped BigOperators

private theorem modeCorrected_eq_tailMomentWeight {p : ℕ} (n : ℕ) (j : Fin p) (x : ℝ) :
    modeCorrected n j x = tailMomentWeight (n+j.val) x := by
  unfold modeCorrected modeMonomial tailMomentWeight
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have h₀ : ((n+j.val).factorial : ℝ) ≠ 0 := by positivity
  have h₁ : (n+j.val+1 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [h₀, h₁]
  <;> ring

private theorem abs_tailMomentWeight_bound {k N : ℕ} (hk : k+1 ≤ N) {x : ℝ}
    (hx : 0 ≤ x) : |tailMomentWeight k x| ≤ (1+x)^N := by
  have hF (a : ℕ) : 1 ≤ (a.factorial : ℝ) := by
    exact_mod_cast (show 1 ≤ a.factorial from Nat.factorial_pos a)
  have hk₀ := pow_nonneg hx k
  have hk₁ := pow_nonneg hx (k+1)
  unfold tailMomentWeight
  calc
    _ ≤ |x^k / (k.factorial : ℝ)| + |x^(k+1) / ((k+1).factorial : ℝ)| := abs_sub _ _
    _ ≤ x^k + x^(k+1) := by
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact add_le_add (div_le_self hk₀ (hF k)) (div_le_self hk₁ (hF (k+1)))
    _ = x^k * (1+x) := by rw [pow_succ]; ring
    _ ≤ (1+x)^(k+1) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx (by linarith) _) (by positivity)
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hk

/-- A direct determinant expansion gives a uniform bound, even where the
base cofactor vanishes or the ratio estimate does not apply. -/
theorem abs_physicalOmittedModeMinor_le_product {p : ℕ} (u : Fin p → ℝ) (n : ℕ)
    (j : Fin (p+1)) (hu : ∀ i, 0 ≤ u i) :
    |physicalOmittedModeMinor u n j| ≤
      (p.factorial : ℝ) * ∏ i : Fin p, (1+u i)^(n+p+1) := by
  unfold physicalOmittedModeMinor
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin p), ∏ i : Fin p, (1+u i)^(n+p+1) := by
      apply Finset.sum_le_sum
      intro σ _
      simp only [Units.smul_def, zsmul_eq_mul, abs_mul, Finset.abs_prod, Matrix.transpose_apply,
        Matrix.of_apply]
      have hsign : |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul]
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i _
      rw [modeCorrected_eq_tailMomentWeight]
      have h := (j.succAbove (σ i)).isLt
      exact abs_tailMomentWeight_bound (by omega) (hu i)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

private theorem abs_exp_vandermonde_le_envelope {p : ℕ} (u : Fin p → ℝ) (hu : ∀ i, 0 ≤ u i) :
    |(vandermonde (fun i => Real.exp (4*u i))).det| ≤ ∏ i : Fin p, Real.exp ((8*(p:ℝ))*u i) := by
  have hpair (i j : Fin p) :
      |Real.exp (4*u j) - Real.exp (4*u i)| ≤ Real.exp (4*u i) * Real.exp (4*u j) := by
    have ei : 1 ≤ Real.exp (4*u i) := Real.one_le_exp (mul_nonneg (by norm_num) (hu i))
    have ej : 1 ≤ Real.exp (4*u j) := Real.one_le_exp (mul_nonneg (by norm_num) (hu j))
    rw [abs_le]
    constructor <;> nlinarith only [ei, ej, mul_nonneg (sub_nonneg.mpr ei) (sub_nonneg.mpr ej)]
  simp only [Matrix.det_vandermonde, Finset.abs_prod]
  calc
    _ ≤ ∏ i : Fin p, ∏ j : Fin p, Real.exp (4*u i) * Real.exp (4*u j) := by
      apply Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
      intro i _
      apply (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hpair i j)).trans
      exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _) (fun _ _ => by positivity)
        (fun j _ _ => by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hu i, hu j]))
    _ = _ := by
      simp only [← Real.exp_add, ← Real.exp_sum]
      congr 1
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        Fintype.card_fin, ← Finset.mul_sum]
      ring

/-- One exponent controls the tail of every column-deletion cofactor. -/
noncomputable def modeCofactorTailDegree (p n : ℕ) : ℝ := ((n+p+1:ℕ):ℝ) + 5 + 8*p

theorem modeCofactorDensity_le_tail_product {p : ℕ} (X : ℝ) (n : ℕ) (j : Fin (p+1))
    (u : Fin p → ℝ) (hu : ∀ i, 0 ≤ u i) :
    modeCofactorDensity X n j u ≤
      (p.factorial : ℝ) * ∏ i : Fin p, todaTailEnvelope (modeCofactorTailDegree p n) X (u i) := by
  unfold modeCofactorDensity
  have hM := abs_physicalOmittedModeMinor_le_product u n j hu
  have hV := abs_exp_vandermonde_le_envelope u hu
  have hprod : 0 ≤ (p.factorial : ℝ) * ∏ i : Fin p, (1+u i)^(n+p+1) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ =>
      pow_nonneg (by linarith [hu i]) _)
  calc
    _ ≤ ((p.factorial : ℝ) * ∏ i : Fin p, (1+u i)^(n+p+1)) *
        ((∏ i : Fin p, Real.exp ((8*(p:ℝ))*u i)) *
          ∏ i : Fin p, Real.exp (5*u i-X*Real.exp (4*u i))) := by gcongr
    _ = (p.factorial : ℝ) * ∏ i : Fin p,
        ((1+u i)^(n+p+1) * (Real.exp ((8*(p:ℝ))*u i) * Real.exp (5*u i-X*Real.exp (4*u i)))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.prod_le_prod₀ (fun i _ => by have hi := hu i; positivity)
      intro i _
      have hpow : (1+u i)^(n+p+1) ≤ Real.exp (((n+p+1:ℕ):ℝ)*u i) := by
        rw [Real.exp_nat_mul]
        apply pow_le_pow_left₀ (by have hi := hu i; positivity)
        linarith [Real.add_one_le_exp (u i)]
      apply (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq
      unfold todaTailEnvelope modeCofactorTailDegree
      simp only [← Real.exp_add]
      congr 1
      ring

/-- A finite quantitative upper bound for the complete omitted-column tail,
independent of the pointwise ratio or any comparison of the minors. -/
theorem modeCofactorDensity_tail_integral_le {p : ℕ} (n : ℕ) (j : Fin (p+1)) {X B : ℝ}
    (hX : 1 ≤ X) (hB : 1/4 ≤ B)
    (hstart : 4*modeCofactorTailDegree p n*B ≤ X*Real.exp (4*B)) :
    let μ := Measure.pi (fun _ : Fin p => volume.restrict (Ioi (0:ℝ)))
    let D := modeCofactorTailDegree p n
    let U := Real.exp (D*Real.log (1+D)/4-X/2)/(2*X)
    let J := Real.exp (-(3/4)*(X*Real.exp (4*B)))/(3*(X*Real.exp (4*B)))
    (∫ u in {u : Fin p → ℝ | ∃ i, B < u i}, modeCofactorDensity X n j u ∂μ) ≤
      (p.factorial : ℝ) * (p:ℝ) * J * U^(p-1) := by
  intro μ D U J
  let T := {u : Fin p → ℝ | ∃ i, B < u i}
  let f := todaTailEnvelope D X
  let F := fun u : Fin p → ℝ => ∏ i : Fin p, f (u i)
  have hD : 0 ≤ D := by unfold D modeCofactorTailDegree; positivity
  have hF : Integrable F μ := Integrable.fintype_prod
    (fun _ => todaTailEnvelope_integrable hD hX)
  have hdom : ∀ᵐ u ∂μ, modeCofactorDensity X n j u ≤ (p.factorial : ℝ) * F u := by
    have hm : ∀ᵐ u ∂μ, ∀ i, u i ∈ Ioi (0 : ℝ) := by
      rw [ae_all_iff]
      intro i
      exact Measure.tendsto_eval_ae_ae
        (μ := fun _ : Fin p => volume.restrict (Ioi (0 : ℝ))) (i := i)
        (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hm] with u hu
    exact modeCofactorDensity_le_tail_product X n j u (fun i => (hu i).le)
  have hI : Integrable (modeCofactorDensity X n j) μ := by
    refine (hF.const_mul (p.factorial : ℝ)).mono'
      (modeCofactorDensity_continuous X n j).aestronglyMeasurable ?_
    filter_upwards [hdom] with u hu
    simpa only [Real.norm_eq_abs, abs_of_nonneg (modeCofactorDensity_nonneg X n j u)] using hu
  have hle : (∫ u in T, modeCofactorDensity X n j u ∂μ) ≤
      ∫ u in T, (p.factorial : ℝ) * F u ∂μ :=
    integral_mono_ae hI.integrableOn (hF.const_mul (p.factorial : ℝ)).integrableOn
      (ae_restrict_of_ae hdom)
  have ht := todaTail_product_integral_tail_le (p := p) (D := D) (by linarith : 0 ≤ B) hD hX
  have hJ : (∫ x in Ioi B, f x) ≤ J := integral_todaTailEnvelope_tail_le hB hD hX hstart
  have hU : (∫ x in Ioi 0, f x) ≤ U := integral_todaTailEnvelope_le hD hX
  refine hle.trans ?_
  rw [integral_const_mul]
  calc
    _ ≤ (p.factorial : ℝ) * ((p:ℝ)*(∫ x in Ioi B, f x)*(∫ x in Ioi 0, f x)^(p-1)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ (p.factorial : ℝ) * ((p:ℝ)*J*U^(p-1)) := by
      have h₀ : 0 ≤ ∫ x in Ioi 0, f x := integral_nonneg (fun _ => Real.exp_nonneg _)
      have h₁ : 0 ≤ ∫ x in Ioi B, f x := integral_nonneg (fun _ => Real.exp_nonneg _)
      gcongr
    _ = _ := by ring

/-- Uniform relative absolute tail error for an omitted-column cofactor:
the numerator is an absolute outside-cube mass, and the denominator is the
actual positive compact mass of the base cofactor. -/
theorem modeCofactorDensity_relative_tail_le {p n : ℕ} (hp : 0 < p)
    (j : Fin (p+1)) {X B : ℝ} (hX : 1 ≤ X) (hB : 2 ≤ B)
    (hcut : B ≤ ((n+p+1:ℕ):ℝ)/4*Real.exp (-2))
    (hstart : 4*modeCofactorTailDegree p n*B ≤ X*Real.exp (4*B)) :
    let μ := Measure.pi (fun _ : Fin p => volume.restrict (Ioi (0:ℝ)))
    let D := modeCofactorTailDegree p n
    let U := Real.exp (D*Real.log (1+D)/4-X/2)/(2*X)
    let J := Real.exp (-(3/4)*(X*Real.exp (4*B)))/(3*(X*Real.exp (4*B)))
    let L := modeCofactorBaseScale p n * (Real.exp (-6-(p:ℝ)*X*Real.exp 8) *
      (1 / (2*(p:ℝ)))^(p*p) / 2)
    let Z := ∫ u in Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B), modeCofactorDensity X n 0 u
    0 < Z ∧
      (∫ u in {u : Fin p → ℝ | ∃ i, B < u i}, modeCofactorDensity X n j u ∂μ) / Z ≤
        (p.factorial : ℝ) * (p:ℝ) * J * U^(p-1) / L := by
  intro μ D U J L Z
  have hL : 0 < L := by
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
    have hS := modeCofactorBaseScale_pos p n
    unfold L
    positivity
  have hZ : L ≤ Z := modeCofactorDensity_cube_base_lower hp (by linarith) hB hcut
  have hz : 0 < Z := hL.trans_le hZ
  let T := ∫ u in {u : Fin p → ℝ | ∃ i, B < u i}, modeCofactorDensity X n j u ∂μ
  have hT : T ≤ (p.factorial : ℝ) * (p:ℝ) * J * U^(p-1) :=
    modeCofactorDensity_tail_integral_le n j hX (by linarith) hstart
  have h₀ : 0 ≤ T := integral_nonneg (modeCofactorDensity_nonneg X n j)
  exact ⟨hz, (div_le_div_of_nonneg_right hT hz.le).trans
    (div_le_div_of_nonneg_left (h₀.trans hT) hL hZ)⟩


end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.modeCofactorDensity_tail_integral_le
#print axioms Nuttall.LimitTwo.modeCofactorDensity_relative_tail_le
