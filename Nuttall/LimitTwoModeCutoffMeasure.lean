import Nuttall.LimitTwoGammaVandermondeIntegral
import Nuttall.LimitTwoFirstModeExtrapolation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The shared positive density of the cut-off first-mode integral. -/
namespace Nuttall.LimitTwo
open Matrix MeasureTheory Set
open scoped BigOperators

def modeCutoff (p : ℕ) (B : ℝ) : Set ((Fin p → ℝ) × ℝ) :=
  {z | B < z.2 ∧ ∀ i, 0 < z.1 i ∧ z.1 i < B}

theorem measurableSet_modeCutoff (p : ℕ) (B : ℝ) : MeasurableSet (modeCutoff p B) := by
  have E : modeCutoff p B = {z : (Fin p → ℝ) × ℝ | B < z.2} ∩
      ⋂ i : Fin p, ({z : (Fin p → ℝ) × ℝ | 0 < z.1 i} ∩ {z | z.1 i < B}) := by
    ext z
    simp [modeCutoff]
  rw [E]
  apply MeasurableSet.inter (measurableSet_lt measurable_const measurable_snd)
  apply MeasurableSet.iInter
  intro i
  exact (measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst)).inter
    (measurableSet_lt ((measurable_pi_apply i).comp measurable_fst) measurable_const)

noncomputable def modeWeight (X : ℝ) (u : ℝ) : ℝ :=
  Real.exp (5*u-X*Real.exp (4*u))

noncomputable def fixedModeDensity {p : ℕ} (X : ℝ) (z : (Fin p → ℝ) × ℝ) : ℝ :=
  (vandermonde z.1).det * (vandermonde (fun i => Real.exp (4*z.1 i))).det *
    (∏ i : Fin p, (z.2-z.1 i)) * Real.exp (-z.2) * ∏ i : Fin p, modeWeight X (z.1 i)

noncomputable def modePowerBase {p : ℕ} (z : (Fin p → ℝ) × ℝ) : ℝ :=
  z.2 * ∏ i : Fin p, z.1 i

/-- Two Vandermonde factors have the same sign at every tuple, not
just at tuples with increasing nodes. -/
theorem modeVandermonde_product_nonneg {p : ℕ} (u : Fin p → ℝ) :
    0 ≤ (vandermonde u).det * (vandermonde (fun i => Real.exp (4*u i))).det := by
  simp only [Matrix.det_vandermonde]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_nonneg
  intro i _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_nonneg
  intro j _
  by_cases h : u i ≤ u j
  · exact mul_nonneg (sub_nonneg.mpr h)
      (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))
      (sub_nonpos.mpr (Real.exp_le_exp.mpr (by have hlt := lt_of_not_ge h; linarith)))

theorem fixedModeDensity_nonneg {p : ℕ} {B X : ℝ} {z : (Fin p → ℝ) × ℝ}
    (hz : z ∈ modeCutoff p B) : 0 ≤ fixedModeDensity X z := by
  unfold fixedModeDensity
  have hD := modeVandermonde_product_nonneg z.1
  have hY : 0 ≤ ∏ i : Fin p, (z.2-z.1 i) :=
    Finset.prod_nonneg fun i _ => sub_nonneg.mpr ((hz.2 i).2.le.trans hz.1.le)
  unfold modeWeight
  positivity

/-- The density is strictly positive in the cut-off region away
from repeated nodes. This is a pointwise fact, not a bound on tails. -/
theorem fixedModeDensity_pos_of_injective {p : ℕ} {B X : ℝ} {z : (Fin p → ℝ) × ℝ}
    (hz : z ∈ modeCutoff p B) (hu : Function.Injective z.1) :
    0 < fixedModeDensity X z := by
  have hD : 0 < (vandermonde z.1).det *
      (vandermonde (fun i => Real.exp (4*z.1 i))).det := by
    simp only [Matrix.det_vandermonde]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_pos
    intro i _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_pos
    intro j hj
    have hij := Finset.mem_Ioi.mp hj
    have hne : z.1 i ≠ z.1 j := fun h => hij.ne (hu h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr h)
        (sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith)))
  have hY : 0 < ∏ i : Fin p, (z.2-z.1 i) :=
    Finset.prod_pos fun i _ => sub_pos.mpr ((hz.2 i).2.trans hz.1)
  unfold fixedModeDensity modeWeight
  positivity

theorem modePowerBase_nonneg {p : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {z : (Fin p → ℝ) × ℝ} (hz : z ∈ modeCutoff p B) : 0 ≤ modePowerBase z := by
  apply mul_nonneg (hB.trans hz.1.le)
  exact Finset.prod_nonneg fun i _ => (hz.2 i).1.le

theorem measurable_fixedModeDensity {p : ℕ} (X : ℝ) :
    Measurable (fixedModeDensity (p := p) X) := by
  unfold fixedModeDensity modeWeight
  simp only [Matrix.det_vandermonde]
  fun_prop

/-- Integration against this measure uses precisely the density that
remains after removing the n-th power from the first-mode integrand. -/
noncomputable def cutOffModeMeasure {p : ℕ} (μ : Measure ((Fin p → ℝ) × ℝ))
    (X B : ℝ) : Measure ((Fin p → ℝ) × ℝ) :=
  (μ.restrict (modeCutoff p B)).withDensity (fun z => ENNReal.ofReal (fixedModeDensity X z))

theorem cutOffMode_powerMoment {p : ℕ} (μ : Measure ((Fin p → ℝ) × ℝ))
    (X B : ℝ) (n : ℕ) :
    powerMoment (cutOffModeMeasure μ X B) modePowerBase n =
      ∫ z in modeCutoff p B, fixedModeDensity X z * modePowerBase z^n ∂μ := by
  unfold powerMoment cutOffModeMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by
    exact (measurable_fixedModeDensity X).ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_modeCutoff p B)] with z hz
  rw [ENNReal.toReal_ofReal (fixedModeDensity_nonneg hz), smul_eq_mul]

theorem modePowerBase_ae_nonneg {p : ℕ} (μ : Measure ((Fin p → ℝ) × ℝ))
    (X : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᵐ z ∂cutOffModeMeasure μ X B, 0 ≤ modePowerBase z := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem (measurableSet_modeCutoff p B)] with z hz
  exact modePowerBase_nonneg hB hz

/-- At each point, the product of uᵢ^n and Y^n is the common moment
raised to n. All other factors are independent of n. -/
theorem cutOffMode_factor_integrand {p : ℕ} (X : ℝ) (z : (Fin p → ℝ) × ℝ) (n : ℕ) :
    fixedModeDensity X z * modePowerBase z^n =
      (vandermonde z.1).det * (vandermonde (fun i => Real.exp (4*z.1 i))).det *
        (∏ i : Fin p, (z.2-z.1 i)) * (z.2^n * Real.exp (-z.2)) *
        ∏ i : Fin p, (z.1 i)^n * modeWeight X (z.1 i) := by
  unfold fixedModeDensity modePowerBase
  rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
  ring

/-- The order-two extrapolation for the common cut-off density.
Integrability and strict positivity of the needed moments remain explicit. -/
theorem cutOffMode_extrapolate_two {p : ℕ} (μ : Measure ((Fin p → ℝ) × ℝ))
    (X : ℝ) {B : ℝ} (hB : 0 ≤ B) (n : ℕ) (hp : p ≤ 2*n+1)
    (hi : ∀ j ≤ 3, Integrable (fun z => modePowerBase z^(n+j)) (cutOffModeMeasure μ X B))
    (hz : ∀ j ≤ 3, 0 < powerMoment (cutOffModeMeasure μ X B) modePowerBase (n+j)) :
    normalizedModeMoment (cutOffModeMeasure μ X B) modePowerBase p (n+2)^3 ≤
      27 * normalizedModeMoment (cutOffModeMeasure μ X B) modePowerBase p n *
        normalizedModeMoment (cutOffModeMeasure μ X B) modePowerBase p (n+3)^2 :=
  normalizedModeMoment_extrapolate_two _ _ _ _ hp (modePowerBase_ae_nonneg μ X hB) hi hz

#print axioms fixedModeDensity_pos_of_injective
#print axioms cutOffMode_extrapolate_two
#print axioms modePowerBase_ae_nonneg
#print axioms cutOffMode_powerMoment
#print axioms cutOffMode_factor_integrand
end Nuttall.LimitTwo
