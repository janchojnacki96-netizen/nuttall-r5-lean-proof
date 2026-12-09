import Nuttall.ShiftSliceLogDistance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FunProp

namespace Nuttall

open Filter MeasureTheory Set
open scoped BigOperators

private theorem log_three_le : Real.log 3 ≤ (6/5:ℝ) := by
  apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 3)).2
  have h₁ : (27/10:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h₂ : (6/5:ℝ) ≤ Real.exp (1/5) := by linarith only [Real.add_one_le_exp (1/5:ℝ)]
  calc
    _ ≤ (27/10:ℝ)*(6/5) := by norm_num
    _ ≤ Real.exp 1*Real.exp (1/5) :=
      mul_le_mul h₁ h₂ (by norm_num) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; norm_num

/-- The model for the central slice is the common power times clipped
root distances and clipped Vandermonde distances. Jensen gives an
exponent linear in the rank bound. -/
theorem integral_clipped_central_model_lower {a d n S : ℕ}
    (ha : a+d ≤ 2*S) (hd : d ≤ S) (hn : n ≤ S)
    (roots : Fin d → ℝ) (nodes : Fin n → ℝ) :
    Real.exp (-9*(S:ℝ))/3 ≤
      ∫ u in Ioc (0:ℝ) (1/3), u^a * (∏ i, (1/2:ℝ)*min |u-roots i| (1/3)) *
        ∏ i, min |u-nodes i| (1/3) := by
  classical
  let b : ℝ := 1/3
  let s := Ioc (0:ℝ) b
  let ι := Fin a ⊕ (Fin d ⊕ Fin n)
  let f : ι → ℝ → ℝ := Sum.elim (fun _ u => u)
    (Sum.elim (fun i u => (1/2:ℝ)*min |u-roots i| b) (fun i u => min |u-nodes i| b))
  let c : ι → ℝ := Sum.elim (fun _ => -11/5)
    (Sum.elim (fun _ => -18/5) (fun _ => -29/10))
  have hb : 0 < b := by norm_num [b]
  have hpos (z : ℝ) : ∀ᵐ u ∂volume.restrict s, 0 < min |u-z| b := by
    filter_upwards [ae_mono (Measure.restrict_le_self (s := s)) (volume.ae_ne z)] with u hu
    exact lt_min (abs_pos.mpr (sub_ne_zero.mpr hu)) hb
  have hfpos : ∀ i, ∀ᵐ u ∂volume.restrict s, 0 < f i u := by
    rintro (i | (i | i))
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hu => hu.1
    · exact (hpos (roots i)).mono fun _ hu => mul_pos (by norm_num) hu
    · exact hpos (nodes i)
  have hfcont : ∀ i, Continuous (f i) := by
    rintro (i | (i | i)) <;> dsimp only [f, Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hprod : IntegrableOn (fun u => ∏ i, f i u) s := by
    apply (continuous_finsetProd Finset.univ (fun i _ => hfcont i)).continuousOn.integrableOn_Icc.mono_set
    exact Ioc_subset_Icc_self
  have hlog2 : Real.log 2 ≤ (7/10:ℝ) := Real.log_two_lt_d9.le.trans (by norm_num)
  have hlogb : Real.log b = -Real.log 3 := by dsimp [b]; rw [one_div, Real.log_inv]
  have hlogb₂ : Real.log (b/2) = -Real.log 2-Real.log 3 := by
    rw [show b/2 = (2*3:ℝ)⁻¹ by norm_num [b], Real.log_inv,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hlogHalf : Real.log (1/2:ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hzlog := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := b)).1
  have hzmean : b*(-11/5) ≤ ∫ u in s, Real.log u := by
    rw [← intervalIntegral.integral_of_le hb.le, integral_log_from_zero, hlogb]
    nlinarith only [mul_le_mul_of_nonneg_left log_three_le hb.le]
  have hmean : ∀ i, IntegrableOn (fun u => Real.log (f i u)) s ∧
      b*c i ≤ ∫ u in s, Real.log (f i u) := by
    rintro (i | (i | i))
    · exact ⟨hzlog, hzmean⟩
    · have h := log_scaled_clipped_distance (by norm_num : 0 < (1/2:ℝ)) hb (roots i)
      refine ⟨h.1, le_trans ?_ h.2⟩
      apply mul_le_mul_of_nonneg_left _ hb.le
      change (-18/5:ℝ) ≤ Real.log (1/2:ℝ)+Real.log (b/2)-1
      rw [hlogHalf, hlogb₂]
      linarith only [hlog2, log_three_le]
    · have h := log_scaled_clipped_distance (a := 1) (by norm_num) hb (nodes i)
      simp only [one_mul, Real.log_one, zero_add] at h
      refine ⟨h.1, le_trans ?_ h.2⟩
      apply mul_le_mul_of_nonneg_left _ hb.le
      change (-29/10:ℝ) ≤ Real.log (b/2)-1
      rw [hlogb₂]
      linarith only [hlog2, log_three_le]
  have h := integral_prod_lower_of_log_integrals hb f c hfpos hprod
    (fun i => (hmean i).1) (fun i => (hmean i).2)
  have hexp : -9*(S:ℝ) ≤ ∑ i, c i := by
    simp only [ι, c, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have ha' : (a:ℝ)+d ≤ 2*(S:ℝ) := by exact_mod_cast ha
    have hd' : (d:ℝ) ≤ S := by exact_mod_cast hd
    have hn' : (n:ℝ) ≤ S := by exact_mod_cast hn
    linarith only [ha',hd',hn']
  calc
    _ = b*Real.exp (-9*(S:ℝ)) := by dsimp [b]; ring
    _ ≤ b*Real.exp (∑ i, c i) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hb.le
    _ ≤ _ := by
      simpa only [ι, f, s, b, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc] using h

#print axioms integral_clipped_central_model_lower

end Nuttall
