import Nuttall.LimitTwoMellinContour
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Fixed-parameter horizontal and vertical tail control for the
exact frozen Mellin deformation. This is not a saddle-uniform bound. -/
namespace Nuttall.LimitTwo

open Complex Filter Set MeasureTheory
open scoped Topology Interval

private theorem continuousOn_mellinModeVerticalPowConst (a : ℕ) :
    ContinuousOn (fun x => mellinModeVerticalPowConst x a) (Iio (5:ℝ)) := by
  have HG (v : ℝ) (hv : 0 ≤ v) :
      ContinuousOn (fun x : ℝ => Real.Gamma ((5-x)/4+v)) (Iio (5:ℝ)) := by
    intro x hx
    have hx' : x < 5 := hx
    have HH : 0 < (5-x)/4+v := by linarith only [hx',hv]
    have HD : ContinuousAt Real.Gamma ((5-x)/4+v) :=
      (Real.differentiableAt_Gamma (fun n h => by linarith only [HH,h,Nat.cast_nonneg (α:=ℝ) n])).continuousAt
    exact (ContinuousAt.comp (f:=fun x : ℝ => (5-x)/4+v) HD (by fun_prop)).continuousWithinAt
  have H0 : ContinuousOn (fun x : ℝ => Real.Gamma ((5-x)/4)) (Iio (5:ℝ)) := by
    simpa only [add_zero] using HG 0 le_rfl
  have H1 := HG ((a+3:ℕ):ℝ) (by positivity)
  have H2 : Continuous (fun x : ℝ => 2*(|x|+1)^a*(|1+x|+1)) := by fun_prop
  unfold mellinModeVerticalPowConst
  exact (H2.continuousOn.mul (H0.add (H1.const_mul _))).div_const _

/-- Uniform in the real part in a fixed compact band, with all
physical parameters held fixed. -/
theorem frozenMellin_integrand_compact_band_bound {S : Finset ℕ} {q a : ℕ} {t Z σ : ℝ}
    (hZ : 0<Z) {ν : ℝ} (hν : 0<ν) :
    ∃ C : ℝ, 0≤C ∧ ∀ x ∈ Icc σ 0, ∀ y : ℝ, ν ≤ ‖(x:ℂ)+(y:ℂ)*Complex.I‖ →
      ‖frozenMellinIntegrand S q a t Z ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤ C*(1+y^2)⁻¹ := by
  let A (x : ℝ) := mellinModeVerticalPowConst x a*Z^((x-1)/4)*Real.exp (x*t)
  let P := ∑ l ∈ S, |thetaDifferentialCoefficient q t l| * ν⁻¹^l
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => by positivity
  have HA : ContinuousOn A (Icc σ 0) := by
    unfold A
    have HQ : Continuous (fun x : ℝ => Z^((x-1)/4)*Real.exp (x*t)) := by
      simp_rw [Real.rpow_def_of_pos hZ]
      fun_prop
    have HE : Icc σ (0:ℝ) ⊆ Iio 5 := fun x hx => hx.2.trans_lt (by norm_num)
    exact ((continuousOn_mellinModeVerticalPowConst a).mono HE |>.mul HQ.continuousOn).congr
      fun _ _ => by rw [Pi.mul_apply]; ring
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image HA
  refine ⟨max 0 B*P,by positivity,?_⟩
  intro x hx y hy
  let z : ℂ := (x:ℂ)+(y:ℂ)*Complex.I
  have hInv : ‖z⁻¹‖ ≤ ν⁻¹ := by
    rw [norm_inv]
    exact (inv_le_inv₀ (hν.trans_le hy) hν).mpr hy
  have hPsi : ‖frozenThetaInverseSymbol S q t z‖ ≤ P := by
    unfold frozenThetaInverseSymbol P
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hInv _) (abs_nonneg _)
  have hC := (mellinModeFactor_vertical_pow_bound_explicit (hx.2.trans_lt (by norm_num)) a).2 Z hZ y
  have hExp : ‖Complex.exp (z*(t:ℂ))‖ = Real.exp (x*t) := by
    rw [Complex.norm_exp]
    congr 1
    simp [z,Complex.mul_re,Complex.add_re,Complex.mul_im]
  have hAB : A x ≤ max 0 B := (hB ⟨x,hx,rfl⟩).trans (le_max_right _ _)
  change ‖frozenMellinIntegrand S q a t Z z‖ ≤ _
  rw [show frozenMellinIntegrand S q a t Z z =
      (z^a*mellinModeFactor Z z)*frozenThetaInverseSymbol S q t z*Complex.exp (z*(t:ℂ)) by
       unfold frozenMellinIntegrand; ring,norm_mul,norm_mul,hExp]
  calc
    _ ≤ (mellinModeVerticalPowConst x a*Z^((x-1)/4)*(1+y^2)⁻¹)*P*Real.exp (x*t) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hC hPsi (norm_nonneg _) (by
          have HP := (mellinModeFactor_vertical_pow_bound_explicit (hx.2.trans_lt (by norm_num)) a).1
          positivity)) (Real.exp_pos _).le
    _ = A x*P*(1+y^2)⁻¹ := by unfold A; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB hP) (by positivity)

/-- The end joins vanish at either end of the finite square bend. -/
theorem tendsto_frozenMellin_horizontal_atTop {S : Finset ℕ} {q a : ℕ} {t Z σ : ℝ}
    (hZ : 0<Z) (hσ : σ≤0) :
    Tendsto (fun y : ℝ => mellinHorizontal (frozenMellinIntegrand S q a t Z) σ 0 y) atTop (𝓝 0) := by
  obtain ⟨C,hC,H⟩ := frozenMellin_integrand_compact_band_bound (S:=S) (q:=q) (a:=a) (t:=t) (σ:=σ) hZ (by norm_num : 0<(1:ℝ))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hInv : Tendsto (fun y : ℝ => (1+y^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun y => by linarith)
      (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)))
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (by
    simpa [mul_assoc] using hInv.const_mul (C*|0-σ|))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  have hY : 1≤|y| := hy.trans (le_abs_self _)
  have HH := intervalIntegral.norm_integral_le_of_norm_le_const (a:=σ) (b:=0)
    (fun x hx => H x (Ioc_subset_Icc_self (by rwa [uIoc_of_le hσ] at hx)) y
      (hY.trans (by simpa [Complex.add_im,Complex.mul_im] using
        Complex.abs_im_le_norm ((x:ℂ)+(y:ℂ)*Complex.I))))
  exact HH.trans_eq (by rw [zero_sub,abs_neg]; ring)

theorem tendsto_frozenMellin_horizontal_neg_atTop {S : Finset ℕ} {q a : ℕ} {t Z σ : ℝ}
    (hZ : 0<Z) (hσ : σ≤0) :
    Tendsto (fun y : ℝ => mellinHorizontal (frozenMellinIntegrand S q a t Z) σ 0 (-y)) atTop (𝓝 0) := by
  obtain ⟨C,hC,H⟩ := frozenMellin_integrand_compact_band_bound (S:=S) (q:=q) (a:=a) (t:=t) (σ:=σ) hZ (by norm_num : 0<(1:ℝ))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hInv : Tendsto (fun y : ℝ => (1+y^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun y => by linarith)
      (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)))
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ (by
    simpa [mul_assoc] using hInv.const_mul (C*|0-σ|))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
  have hY : 1≤|-y| := by rw [abs_neg]; exact hy.trans (le_abs_self _)
  have HH := intervalIntegral.norm_integral_le_of_norm_le_const (a:=σ) (b:=0)
    (fun x hx => H x (Ioc_subset_Icc_self (by rwa [uIoc_of_le hσ] at hx)) (-y)
      (hY.trans (by simpa [Complex.add_im,Complex.mul_im] using
        Complex.abs_im_le_norm ((x:ℂ)+((-y:ℝ):ℂ)*Complex.I))))
  rw [neg_sq] at HH
  exact HH.trans_eq (by rw [zero_sub,abs_neg]; ring)


theorem frozenMellin_integrableOn_vertical_of_dist_zero {S : Finset ℕ} {q a : ℕ}
    {t Z σ ν : ℝ} (hZ : 0<Z) (hσ : σ≤0) (hν : 0<ν) {s : Set ℝ} (hs : MeasurableSet s)
    (HN : ∀ y ∈ s, ν ≤ ‖(σ:ℂ)+(y:ℂ)*Complex.I‖) :
    IntegrableOn (fun y : ℝ => frozenMellinIntegrand S q a t Z ((σ:ℂ)+(y:ℂ)*Complex.I)) s := by
  let g (y : ℝ) := (σ:ℂ)+(y:ℂ)*Complex.I
  let f := frozenMellinIntegrand S q a t Z
  obtain ⟨C,hC,HC⟩ := frozenMellin_integrand_compact_band_bound
    (S:=S) (q:=q) (a:=a) (t:=t) (σ:=σ) hZ hν
  have HG : Continuous g := by unfold g; fun_prop
  have HF : ContinuousOn (fun y => f (g y)) s := by
    intro y hy
    have hN : g y≠0 := norm_pos_iff.mp (hν.trans_le (HN y hy))
    have hR : (g y).re < 5 := by
      have H : σ<5 := hσ.trans_lt (by norm_num)
      simpa [g,Complex.add_re,Complex.mul_re] using H
    apply ContinuousAt.continuousWithinAt
    exact ContinuousAt.comp (f:=g) (differentiableAt_frozenMellinIntegrand hZ hN hR).continuousAt HG.continuousAt
  exact (integrable_inv_one_add_sq.const_mul C).integrableOn.mono'
    (HF.aestronglyMeasurable hs) ((ae_restrict_iff' hs).mpr (Eventually.of_forall
      fun y hy => HC σ ⟨le_rfl,hσ⟩ y (HN y hy)))

/-- Exact infinite deformation of the actual frozen Mellin integral.
The tails are on the positive and negative imaginary rays and both
finite horizontal detour pieces are retained. No saddle estimate is
used to shift the line. -/
theorem frozenMellin_contour_left_detour {S : Finset ℕ} {q a : ℕ} {t Z : ℝ} (hZ : 0<Z)
    {L σ B : ℝ} (hLσ : L<σ) (hσ : σ<0) (hB : 0<B) :
    let f := frozenMellinIntegrand S q a t Z
    Complex.I • (∫ y : ℝ, f ((σ:ℂ)+(y:ℂ)*Complex.I)) =
      Complex.I • (∫ y in Iic (-B), f ((y:ℂ)*Complex.I)) -
      mellinHorizontal f L 0 (-B) + Complex.I • mellinVertical f L (-B) B +
      mellinHorizontal f L 0 B + Complex.I • (∫ y in Ioi B, f ((y:ℂ)*Complex.I)) := by
  intro f
  have hOrig : Integrable (fun y : ℝ => f ((σ:ℂ)+(y:ℂ)*Complex.I)) := by
    rw [← integrableOn_univ]
    apply frozenMellin_integrableOn_vertical_of_dist_zero hZ hσ.le (neg_pos.mpr hσ)
      MeasurableSet.univ
    intro y hy
    have E : -σ=|((σ:ℂ)+(y:ℂ)*Complex.I).re| := by simp [Complex.add_re,Complex.mul_re,abs_of_neg hσ]
    exact E.le.trans (Complex.abs_re_le_norm _)
  have hLow : IntegrableOn (fun y : ℝ => f ((y:ℂ)*Complex.I)) (Iic (-B)) := by
    have H := frozenMellin_integrableOn_vertical_of_dist_zero (S:=S) (q:=q) (a:=a) (t:=t)
      hZ (show (0:ℝ)≤0 by norm_num) hB measurableSet_Iic (s:=Iic (-B)) (fun y hy => by
        have H : B≤|y| := by linarith only [show y≤-B from hy,neg_le_abs y]
        simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using H)
    simpa using H
  have hUp : IntegrableOn (fun y : ℝ => f ((y:ℂ)*Complex.I)) (Ioi B) := by
    have H := frozenMellin_integrableOn_vertical_of_dist_zero (S:=S) (q:=q) (a:=a) (t:=t)
      hZ (show (0:ℝ)≤0 by norm_num) hB measurableSet_Ioi (s:=Ioi B) (fun y hy => by
        have H : B≤|y| := (le_of_lt (show B<y from hy)).trans (le_abs_self y)
        simpa [norm_mul,Complex.norm_real,Real.norm_eq_abs] using H)
    simpa using H
  have HF := (intervalIntegral_tendsto_integral hOrig tendsto_neg_atTop_atBot tendsto_id).const_smul Complex.I
  have HLo := (intervalIntegral_tendsto_integral_Iic (-B) hLow tendsto_neg_atTop_atBot).const_smul Complex.I
  have HUp := (intervalIntegral_tendsto_integral_Ioi B hUp tendsto_id).const_smul Complex.I
  have Hneg := tendsto_frozenMellin_horizontal_neg_atTop (S:=S) (q:=q) (a:=a) (t:=t) hZ hσ.le
  have Hpos := tendsto_frozenMellin_horizontal_atTop (S:=S) (q:=q) (a:=a) (t:=t) hZ hσ.le
  have HH := (((((HLo.sub_const (mellinHorizontal f L 0 (-B))).add_const
    (Complex.I • mellinVertical f L (-B) B)).add_const (mellinHorizontal f L 0 B)).add HUp).add Hneg).sub Hpos
  have HE : (fun H : ℝ => Complex.I • mellinVertical f σ (-H) H) =ᶠ[atTop]
    (fun H : ℝ => Complex.I • mellinVertical f 0 (-H) (-B) - mellinHorizontal f L 0 (-B) +
      Complex.I • mellinVertical f L (-B) B + mellinHorizontal f L 0 B +
      Complex.I • mellinVertical f 0 B H + mellinHorizontal f σ 0 (-H)-mellinHorizontal f σ 0 H) := by
    filter_upwards [eventually_gt_atTop B] with H hH
    exact frozenMellin_contour_left_detour_finite hZ hLσ hσ hB hH
  have HH' : Tendsto (fun H : ℝ => Complex.I • mellinVertical f σ (-H) H) atTop
      (𝓝 (Complex.I • (∫ y in Iic (-B), f ((y:ℂ)*Complex.I)) -
      mellinHorizontal f L 0 (-B) + Complex.I • mellinVertical f L (-B) B +
      mellinHorizontal f L 0 B + Complex.I • (∫ y in Ioi B, f ((y:ℂ)*Complex.I)))) := by
    have HT : Tendsto
      (fun H : ℝ => Complex.I • mellinVertical f 0 (-H) (-B) - mellinHorizontal f L 0 (-B) +
        Complex.I • mellinVertical f L (-B) B + mellinHorizontal f L 0 B +
        Complex.I • mellinVertical f 0 B H + mellinHorizontal f σ 0 (-H)-mellinHorizontal f σ 0 H) atTop
      (𝓝 (Complex.I • (∫ y in Iic (-B), f ((y:ℂ)*Complex.I)) -
        mellinHorizontal f L 0 (-B) + Complex.I • mellinVertical f L (-B) B +
        mellinHorizontal f L 0 B + Complex.I • (∫ y in Ioi B, f ((y:ℂ)*Complex.I)))) := by
      simpa [mellinVertical] using HH
    exact HT.congr' HE.symm
  exact tendsto_nhds_unique HF HH'


/-- Exact complex contour integral over the square bend, including
the orientation of all three finite pieces. -/
noncomputable def bentFrozenMellinIntegral (f : ℂ → ℂ) (L B : ℝ) : ℂ :=
  Complex.I • (∫ y in Iic (-B), f ((y:ℂ)*Complex.I)) -
      mellinHorizontal f L 0 (-B) + Complex.I • mellinVertical f L (-B) B +
      mellinHorizontal f L 0 B + Complex.I • (∫ y in Ioi B, f ((y:ℂ)*Complex.I))

/-- The near-mode entry point itself has the exact bent representation.
The original strict x mask is unchanged, and remains applied only at
the physical evaluation point. -/
theorem maskedNearThetaMode_eq_bent_mellin {L σ B : ℝ} (hLσ : L<σ) (hσ : σ<0) (hB : 0<B)
    (S : Finset ℕ) (q a n : ℕ) (t δ : ℝ) :
    (maskedNearThetaMode S q a n t δ:ℂ) =
      if 0 < n ∧ |Real.log ((Real.pi*Real.exp (4*t)*(n:ℝ)^2)/((a:ℝ)*(2/Real.pi)))| < δ then
        (1/(2*Real.pi):ℝ) •
          (Complex.I⁻¹*bentFrozenMellinIntegral
            (frozenMellinIntegrand S q a t ((n:ℝ)^2*Real.pi)) L B)
      else 0 := by
  rw [maskedNearThetaMode_eq_mellinLine hσ]
  split
  next H =>
    have hn : (0:ℝ)<n := by exact_mod_cast H.1
    let Z : ℝ := (n:ℝ)^2*Real.pi
    have hZ : 0<Z := by unfold Z; positivity [Real.pi_pos]
    let f := frozenMellinIntegrand S q a t Z
    have HE : Complex.I • (∫ y : ℝ, f ((σ:ℂ)+(y:ℂ)*Complex.I)) =
      bentFrozenMellinIntegral f L B := frozenMellin_contour_left_detour hZ hLσ hσ hB
    unfold mellinLineTimeIntegral
    simp only [pow_zero,one_mul]
    change (1/(2*Real.pi):ℝ) • (∫ y : ℝ, f ((σ:ℂ)+(y:ℂ)*Complex.I)) =
      (1/(2*Real.pi):ℝ) • (Complex.I⁻¹*bentFrozenMellinIntegral f L B)
    rw [← HE,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ Complex.I_ne_zero,one_mul]
  next H => rfl

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.tendsto_frozenMellin_horizontal_atTop
#print axioms Nuttall.LimitTwo.tendsto_frozenMellin_horizontal_neg_atTop
#print axioms Nuttall.LimitTwo.frozenMellin_contour_left_detour
#print axioms Nuttall.LimitTwo.maskedNearThetaMode_eq_bent_mellin
