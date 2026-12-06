import Nuttall.ShiftSliceCentralLower
import Nuttall.ShiftSliceCentralModel
import Nuttall.ShiftSliceClippedFactors
import Mathlib.Data.List.OfFn

namespace Nuttall

open Filter MeasureTheory Polynomial Set
open scoped BigOperators

/-- The logarithmic central-slice bound of §4.3, uniform for all ranks
covered by the upper endpoint S. -/
theorem shiftSlice_finite_central_mass_lower {p n L S : ℕ} (hL : 2 ≤ L)
    (hn : n ≤ p) (hp : p ≤ S) (hLS : L+p ≤ 2*S)
    (c : Fin p → ℝ) (j₀ : Fin p)
    (hmax : ∀ j, |c j / ((L+j.val).factorial:ℝ)| ≤ |c j₀ / ((L+j₀.val).factorial:ℝ)|)
    (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i) {X : ℝ} (hX : 0 ≤ X)
    (hInt : IntegrableOn (shiftSliceDensity L c v X) (Ioi 0)) :
    (|c j₀ / ((L+j₀.val).factorial:ℝ)| * ∏ i, (1+Real.exp (4*v i))) *
      Real.exp (-9*(S:ℝ)-4*X)/3 ≤ ∫ u in Ioi 0, shiftSliceDensity L c v X u := by
  classical
  let b (j : Fin p) := c j / ((L+j.val).factorial:ℝ)
  let Q := shiftCentralSlicePolynomial L b
  let P := Q.map (algebraMap ℝ ℂ)
  let roots := P.roots.toList
  let s := Ioc (0:ℝ) (1/3)
  let H := |b j₀| * ∏ i, (1+Real.exp (4*v i))
  let w (u : ℝ) (z : ℂ) := (1/2:ℝ)*min |u-z.re| (1/3)
  let model (u : ℝ) := u^(L-1) * (∏ i : Fin roots.length, w u (roots.get i)) *
    ∏ i, min |u-v i| (1/3)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hd : roots.length ≤ p := by
    rw [Multiset.length_toList]
    apply (Polynomial.card_roots' P).trans
    dsimp [P,Q]
    rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    exact shiftCentralSlicePolynomial_natDegree_le _ _
  have hM : Real.exp (-9*(S:ℝ))/3 ≤ ∫ u in s, model u :=
    integral_clipped_central_model_lower (a := L-1) (d := roots.length) (n := n)
      (by omega) (hd.trans hp) (hn.trans hp) (fun i => (roots.get i).re) v
  have hIntM : IntegrableOn model s := by
    have hcont : Continuous model := by
      dsimp [model,w]
      fun_prop
    exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hpoint (u : ℝ) (hu : u ∈ s) :
      (H*Real.exp (-4*X))*model u ≤ shiftSliceDensity L c v X u := by
    have hroot :
        (∏ i : Fin roots.length, w u (roots.get i)) = (P.roots.map (w u)).prod := by
      rw [← List.prod_ofFn, show (List.ofFn fun i : Fin roots.length => w u (roots.get i)) =
        roots.map (w u) from List.ofFn_getElem_eq_map roots (w u)]
      rw [← Multiset.prod_coe, ← Multiset.map_coe]
      simp only [roots, Multiset.coe_toList]
    have hcoef := abs_le_abs_shiftCentralSlicePolynomial_coeff_of_max hL b j₀ hmax
    have hc : ‖P.coeff j₀.val‖ = |Q.coeff j₀.val| := by simp [P,coeff_map,Complex.norm_real,Real.norm_eq_abs]
    have he : ‖P.eval (u:ℂ)‖ = |Q.eval u| := by
      rw [show (u:ℂ) = algebraMap ℝ ℂ u from rfl]
      simp only [P,eval_map,eval₂_at_apply]
      change ‖((Q.eval u : ℝ) : ℂ)‖ = |Q.eval u|
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hpoly := coeff_norm_mul_prod_le_eval_norm P j₀.val (u:ℂ) (w u)
      (fun z _ => by dsimp [w]; positivity)
      (fun z _ => by
        rw [show w u z = min |u-z.re| (1/3:ℝ)/2 by dsimp [w]; ring]
        exact clippedDistance_mul_rootScale_le hu.1.le hu.2 z)
    rw [hc,he,←hroot] at hpoly
    have hP₀ : 0 ≤ ∏ i : Fin roots.length, w u (roots.get i) := by dsimp [w]; positivity
    have hQ := (mul_le_mul_of_nonneg_right hcoef hP₀).trans hpoly
    have hm : u^(L-1)*(|b j₀| * ∏ i : Fin roots.length, w u (roots.get i)) ≤
        |∑ j : Fin p, c j * shiftedMoment (L+j.val-1) u| := by
      rw [shiftedMoment_linearCombination_eq_polynomial (by omega) c hu.1 hu.2,
        abs_mul, abs_of_nonneg (pow_nonneg hu.1.le _)]
      exact mul_le_mul_of_nonneg_left hQ (pow_nonneg hu.1.le _)
    have hV : (∏ i, min |u-v i| (1/3))*(∏ i, (1+Real.exp (4*v i))) ≤
        ∏ i, |Real.exp (4*u)-Real.exp (4*v i)| := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun i _ => clippedDistance_mul_vandermondeScale_le hu.1.le (hv i))
    have hE : Real.exp (4*u) ≤ 4 := by
      have hex : 4*u ≤ (2:ℝ)*Real.log 2 := by linarith only [hu.2, Real.log_two_gt_d9]
      have heq : Real.exp (2*Real.log 2) = (4:ℝ) := by
        rw [show 2*Real.log 2 = Real.log 2+Real.log 2 by ring,
          Real.exp_add, Real.exp_log (by norm_num)]
        norm_num
      exact (Real.exp_le_exp.2 hex).trans_eq heq
    have hw : Real.exp (-4*X) ≤ thetaOrthantWeight X u := by
      unfold thetaOrthantWeight
      apply Real.exp_le_exp.2
      linarith only [hu.1, mul_le_mul_of_nonneg_left hE hX]
    calc
      _ = (u^(L-1)*(|b j₀| * ∏ i : Fin roots.length, w u (roots.get i))) *
          ((∏ i, min |u-v i| (1/3))*(∏ i, (1+Real.exp (4*v i)))) *
          Real.exp (-4*X) := by dsimp [H,model]; ring
      _ ≤ _ := by
        unfold shiftSliceDensity
        have hu₀ := hu.1.le
        have hN : 0 ≤ ∏ i, min |u-v i| (1/3) := by positivity
        exact mul_le_mul (mul_le_mul hm hV (by positivity) (abs_nonneg _)) hw
          (Real.exp_nonneg _) (by positivity)
  have hs : s ⊆ Ioi (0:ℝ) := fun _ hu => hu.1
  calc
    _ = (H*Real.exp (-4*X))*(Real.exp (-9*(S:ℝ))/3) := by
      rw [Real.exp_sub, show -4*X = -(4*X) by ring, Real.exp_neg]
      dsimp [H,b]
      ring
    _ ≤ (H*Real.exp (-4*X)) * ∫ u in s, model u :=
      mul_le_mul_of_nonneg_left hM (by positivity)
    _ = ∫ u in s, (H*Real.exp (-4*X))*model u := (integral_const_mul _ _).symm
    _ ≤ ∫ u in s, shiftSliceDensity L c v X u :=
      integral_mono_ae (hIntM.const_mul _) (hInt.mono_set hs)
        ((ae_restrict_mem measurableSet_Ioc).mono hpoint)
    _ ≤ _ := setIntegral_mono_set hInt (Eventually.of_forall (shiftSliceDensity_nonneg _ _ _ _))
      (Eventually.of_forall hs)

#print axioms shiftSlice_finite_central_mass_lower

end Nuttall
