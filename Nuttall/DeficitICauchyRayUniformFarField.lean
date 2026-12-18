import Nuttall.DeficitICauchyAnalyticRow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Far-field estimates up to both banks of an affine vertical ray

For the local symmetric interval the constant-density Cauchy
integral is bounded by an arctangent, not by an absolute-integral
estimate which would diverge as the transverse offset tends to zero.
The rest uses ordinary scalar integrability and elementary gaps.
All constants below are for one fixed density.
-/

noncomputable section

open Set Metric Complex Filter MeasureTheory
open scoped Interval Topology

namespace Nuttall.DeficitI

/-- Kernel in centered vertical/horizontal coordinates. -/
def cauchyRayBankDenom (σ x s : ℝ) : ℂ :=
  ((σ*s:ℝ):ℂ)*I-(x:ℂ)

theorem cauchyRayBankDenom_horizontal (σ x s : ℝ) :
    |x| ≤ ‖cauchyRayBankDenom σ x s‖ := by
  simpa [cauchyRayBankDenom,Complex.mul_re,Complex.sub_re] using
    Complex.abs_re_le_norm (cauchyRayBankDenom σ x s)

theorem cauchyRayBankDenom_vertical {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x s : ℝ) :
    |s| ≤ ‖cauchyRayBankDenom σ x s‖ := by
  have H := Complex.abs_im_le_norm (cauchyRayBankDenom σ x s)
  rcases hσ with hr | hr <;>
    simpa [cauchyRayBankDenom,hr,Complex.mul_im,Complex.sub_im] using H

private theorem cauchyRayBankDenom_ne {σ x : ℝ} (hx : x ≠ 0) (s : ℝ) :
    cauchyRayBankDenom σ x s ≠ 0 :=
  norm_ne_zero_iff.mp (((abs_pos.mpr hx).trans_le (cauchyRayBankDenom_horizontal σ x s))).ne'

/-- The symmetric constant-density kernel integral has a real value.
For physical source tangent σ I, multiply the formula by σ I;
its norm is unchanged. Both signs of the transverse x are allowed. -/
theorem cauchyRayBank_constant_exact {σ x : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hx : x ≠ 0) :
    (∫ s in (-1:ℝ)..1, (cauchyRayBankDenom σ x s)⁻¹) =
      (((-2*x/|x|)*Real.arctan (1/|x|):ℝ):ℂ) := by
  let F (s : ℝ) := (cauchyRayBankDenom σ x s)⁻¹
  let u := |x|
  let G (s : ℝ) := -2*x/(x^2+s^2)
  have hu : 0 < u := abs_pos.mpr hx
  have hσ2 : σ*σ = 1 := by rcases hσ with hrs | hrs <;> rw [hrs] <;> norm_num
  have hC : Continuous F := by
    have H : Continuous (cauchyRayBankDenom σ x) := by unfold cauchyRayBankDenom; fun_prop
    exact H.inv₀ (cauchyRayBankDenom_ne hx)
  have hpair (s : ℝ) : F s + F (-s) = (G s:ℂ) := by
    let A := cauchyRayBankDenom σ x s
    let B := cauchyRayBankDenom σ x (-s)
    have hAB : A*B = ((x^2+s^2:ℝ):ℂ) := by
      unfold A B cauchyRayBankDenom
      push_cast
      have hh : (σ:ℂ)*(σ:ℂ) = 1 := by exact_mod_cast hσ2
      linear_combination -(s:ℂ)^2*I^2*hh - (s:ℂ)^2*Complex.I_sq
    have hsum : A+B = ((-2*x:ℝ):ℂ) := by unfold A B cauchyRayBankDenom; push_cast; ring
    change A⁻¹+B⁻¹ = _
    rw [inv_add_inv (cauchyRayBankDenom_ne hx s) (cauchyRayBankDenom_ne hx (-s)),hAB,hsum]
    unfold G
    push_cast
    rfl
  have hneg : ∫ s in (0:ℝ)..1, F (-s) = ∫ s in (-1:ℝ)..0, F s := by
    simpa only [neg_zero] using (intervalIntegral.integral_comp_neg (f:=F) (a:=(0:ℝ)) (b:=1))
  have hsplit : ∫ s in (-1:ℝ)..1, F s = ∫ s in (0:ℝ)..1, (F s+F (-s)) := by
    have hnC : Continuous (fun x => F (-x)) := hC.comp continuous_neg
    rw [intervalIntegral.integral_add (hC.intervalIntegrable (0:ℝ) 1)
      (hnC.intervalIntegrable (0:ℝ) 1),hneg,add_comm]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hC.intervalIntegrable (-1:ℝ) 0) (hC.intervalIntegrable (0:ℝ) 1)).symm
  have hGs (s : ℝ) : 0 < x^2+s^2 := by positivity
  have hGc : Continuous G := by
    unfold G
    have hc : Continuous (fun s : ℝ => x^2+s^2) := by fun_prop
    exact continuous_const.div hc (fun s => (hGs s).ne')
  let P (s : ℝ) := (-2*x/u)*Real.arctan (s/u)
  have hP (s : ℝ) : HasDerivAt P (G s) s := by
    have H := ((Real.hasDerivAt_arctan (s/u)).comp s ((hasDerivAt_id' s).div_const u)).const_mul (-2*x/u)
    have hE : (-2*x/u)*((1/(1+(s/u)^2))*(1/u)) = G s := by
      unfold G
      rw [← sq_abs x]
      change _ = -2*x/(u^2+s^2)
      field_simp [hu.ne']
    simpa only [P,id_eq,hE,Function.comp_def] using H
  have hInt : (∫ s in (0:ℝ)..1, G s) = (-2*x/u)*Real.arctan (1/u) := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hP s) (hGc.intervalIntegrable (0:ℝ) 1)
    simpa [P] using H
  have hGi : IntervalIntegrable G volume 0 1 := hGc.intervalIntegrable 0 1
  have hCast := Complex.ofRealCLM.intervalIntegral_comp_comm hGi
  change ∫ s in (-1:ℝ)..1, F s = _
  rw [hsplit]
  simp_rw [hpair]
  calc
    (∫ s in (0:ℝ)..1, (G s:ℂ)) = Complex.ofRealCLM (∫ s in (0:ℝ)..1,G s) := hCast
    _ = _ := congrArg (fun x : ℝ => (x:ℂ)) hInt

theorem cauchyRayBank_constant_norm {σ x : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hx : x ≠ 0) :
    ‖∫ s in (-1:ℝ)..1, (cauchyRayBankDenom σ x s)⁻¹‖ ≤ Real.pi := by
  have hu : 0 < |x| := abs_pos.mpr hx
  have ha : 0 ≤ Real.arctan (1/|x|) := Real.arctan_nonneg.mpr (by positivity)
  rw [cauchyRayBank_constant_exact hσ hx,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_div,
    abs_abs,abs_mul,show |(-2:ℝ)| = 2 by norm_num,mul_div_assoc,div_self hu.ne',mul_one,
    abs_of_nonneg ha]
  linarith only [Real.arctan_lt_pi_div_two (1/|x|)]

/-- Subtract the central density before taking norms. The resulting
local bound holds all the way up to either bank, independently of
the magnitude or sign of the nonzero transverse offset. -/
theorem cauchyRayBank_local_subtraction
    {σ x Y K : ℝ} {g g₁ : ℝ → ℂ}
    (hσ : σ = 1 ∨ σ = -1) (hx : x ≠ 0) (hK : 0 ≤ K)
    (hg : ∀ t ∈ Icc (Y-1) (Y+1), HasDerivAt g (g₁ t) t)
    (hD : ∀ t ∈ Icc (Y-1) (Y+1), ‖g₁ t‖ ≤ K) :
    ‖∫ t in Y-1..Y+1, g t/(cauchyRayBankDenom σ x (t-Y))‖ ≤
      2*K+Real.pi*‖g Y‖ := by
  let S := Icc (Y-1) (Y+1)
  let F (t : ℝ) := (cauchyRayBankDenom σ x (t-Y))⁻¹
  have hY : Y ∈ S := ⟨by linarith,by linarith⟩
  have hEnds : Y-1 ≤ Y+1 := by linarith
  have hGc : ContinuousOn g S := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hFc : Continuous F := by
    have H : Continuous (fun t => cauchyRayBankDenom σ x (t-Y)) := by unfold cauchyRayBankDenom; fun_prop
    exact H.inv₀ (fun t => cauchyRayBankDenom_ne hx (t-Y))
  let D (t : ℝ) := (g t-g Y)*F t
  have hDc : ContinuousOn D S := (hGc.sub continuousOn_const).mul hFc.continuousOn
  have hDiff (t : ℝ) (ht : t ∈ S) : ‖D t‖ ≤ K := by
    have hg₀ := (convex_Icc (Y-1) (Y+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hg t ht).hasDerivWithinAt) hD hY ht
    have hgap := cauchyRayBankDenom_vertical hσ x (t-Y)
    have hpos : 0 < ‖cauchyRayBankDenom σ x (t-Y)‖ :=
      norm_pos_iff.mpr (cauchyRayBankDenom_ne hx _)
    change ‖(g t-g Y)*F t‖ ≤ _
    rw [norm_mul,show ‖F t‖ = ‖cauchyRayBankDenom σ x (t-Y)‖⁻¹ from norm_inv _,← div_eq_mul_inv]
    apply (div_le_iff₀ hpos).mpr
    exact hg₀.trans (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hgap) hK)
  have hDi : ‖∫ t in Y-1..Y+1, D t‖ ≤ 2*K := by
    have H' := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := Y-1) (b := Y+1) (f := D) (C := K)
      (fun t ht => hDiff t (by
        rw [uIoc_of_le hEnds] at ht
        exact Ioc_subset_Icc_self ht))
    rw [abs_of_nonneg (by linarith : 0 ≤ Y+1-(Y-1)),
      show Y+1-(Y-1)=2 by ring] at H'
    simpa only [mul_comm] using H'
  have hFi : ‖∫ t in Y-1..Y+1,F t‖ ≤ Real.pi := by
    unfold F
    rw [intervalIntegral.integral_comp_sub_right (f := fun s => (cauchyRayBankDenom σ x s)⁻¹) Y]
    rw [show Y-1-Y = -1 by ring,show Y+1-Y = 1 by ring]
    exact cauchyRayBank_constant_norm hσ hx
  have heq : (∫ t in Y-1..Y+1, g t/(cauchyRayBankDenom σ x (t-Y))) =
      (∫ t in Y-1..Y+1,D t) + g Y*(∫ t in Y-1..Y+1,F t) := by
    simp_rw [show ∀ t, g t/(cauchyRayBankDenom σ x (t-Y)) = D t+g Y*F t by
      intro t; unfold D F; rw [div_eq_mul_inv]; ring]
    rw [intervalIntegral.integral_add (hDc.intervalIntegrable_of_Icc hEnds)
      ((hFc.const_mul (g Y)).intervalIntegrable _ _),intervalIntegral.integral_const_mul]
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,mul_comm Real.pi]
  exact add_le_add hDi (mul_le_mul_of_nonneg_left hFi (norm_nonneg _))

/-- Ordinary L¹ kernel estimate for a positive uniform source gap. -/
theorem cauchySourceTransform_integrable_norm_of_gap
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {γ g : α → ℂ} (hγ : Measurable γ) (hg : Integrable g μ)
    {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ᵐ t ∂μ, δ ≤ ‖γ t-z‖) :
    Integrable (fun t => g t/(γ t-z)) μ ∧
    ‖cauchySourceTransform μ γ g z‖ ≤ (∫ t, ‖g t‖ ∂μ)/δ := by
  let F (t : α) := g t/(γ t-z)
  have hK : AEStronglyMeasurable F μ := by
    simpa only [F,div_eq_mul_inv,Pi.mul_def,Pi.inv_apply,Pi.sub_apply] using
      hg.aestronglyMeasurable.mul
        ((hγ.sub (measurable_const (a := z))).inv.aestronglyMeasurable)
  have hd : ∀ᵐ t ∂μ, ‖F t‖ ≤ ‖g t‖/δ := by
    filter_upwards [hgap] with t ht
    simpa only [F,norm_div] using div_le_div_of_nonneg_left (norm_nonneg (g t)) hδ ht
  exact ⟨(hg.norm.div_const δ).mono' hK hd,
    (norm_integral_le_of_norm_le (hg.norm.div_const δ) hd).trans_eq (by rw [integral_div])⟩

/-- Fixed-density tail assumptions, deliberately weaker than
exponential C¹ decay. Everything may depend on the fixed parameters
of the density, and no global regularity at t=0 is required. -/
structure CauchyRayFarFieldData (g g₁ : ℝ → ℂ) (T C : ℝ) : Prop where
  T_nonneg : 0 ≤ T
  C_nonneg : 0 ≤ C
  l1 : IntegrableOn g (Ioi 0) volume
  deriv : ∀ t > T, HasDerivAt g (g₁ t) t
  value : ∀ t > T, ‖g t‖ ≤ C/t^2
  slope : ∀ t > T, ‖g₁ t‖ ≤ C/t^2

/-- Arbitrary fixed exponential value and slope bounds imply the
algebraic tail assumptions, using the quadratic exponential term. -/
theorem CauchyRayFarFieldData.of_exponential
    {g g₁ : ℝ → ℂ} {T A c : ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hc : 0 < c)
    (hg : IntegrableOn g (Ioi 0) volume)
    (hD : ∀ t > T, HasDerivAt g (g₁ t) t)
    (hV : ∀ t > T, ‖g t‖ ≤ A*Real.exp (-(c*t)))
    (hG : ∀ t > T, ‖g₁ t‖ ≤ A*Real.exp (-(c*t))) :
    CauchyRayFarFieldData g g₁ T (2*A/c^2) := by
  have H (t : ℝ) (ht : T < t) : A*Real.exp (-(c*t)) ≤ (2*A/c^2)/t^2 := by
    have ht' := hT.trans_lt ht
    have hexp := Real.pow_div_factorial_le_exp (c*t) (by positivity) 2
    norm_num at hexp
    rw [Real.exp_neg,← one_div]
    calc
      _ ≤ A*(1/((c*t)^2/2)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hexp) hA
      _ = _ := by field_simp [hc.ne',ht'.ne']
  refine ⟨hT,by positivity,hg,hD,?_,?_⟩
  · exact fun t ht => (hV t ht).trans (H t ht)
  · exact fun t ht => (hG t ht).trans (H t ht)

private theorem cauchyRayBank_invSq_tail {a C : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => C/t^2) (Ioi a) volume ∧
      (∫ t in Ioi a, C/t^2) = C/a := by
  have H : ∀ t ∈ Ioi a, C*t^(-2:ℝ) = C/t^2 := by
    intro t ht
    rw [show (-2:ℝ) = -(2:ℝ) by norm_num,
      Real.rpow_neg (ha.trans (mem_Ioi.mp ht)).le,Real.rpow_two,div_eq_mul_inv]
  have hi : IntegrableOn (fun t : ℝ => C*t^(-2:ℝ)) (Ioi a) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha).const_mul C
  refine ⟨hi.congr_fun H measurableSet_Ioi,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi H,integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha]
  norm_num
  rw [Real.rpow_neg_one,div_eq_mul_inv]

/-- Fixed-density estimate up both banks; x is arbitrary nonzero.
No denominator cutoff between the source and the actual ray is needed
for the bound. The shift Y is arclength from the tip. -/
theorem cauchyRayBank_farField
    {g g₁ : ℝ → ℂ} {T C σ x Y : ℝ}
    (A : CauchyRayFarFieldData g g₁ T C)
    (hσ : σ = 1 ∨ σ = -1) (hx : x ≠ 0) (hY : 2*(T+1) ≤ Y) :
    ‖∫ t in Ioi 0, g t/cauchyRayBankDenom σ x (t-Y)‖ ≤
      (2*(∫ t in Ioi 0, ‖g t‖)+(6+Real.pi)*C)/Y := by
  let G := ∫ t in Ioi 0, ‖g t‖
  let F (t : ℝ) := g t/cauchyRayBankDenom σ x (t-Y)
  let U := Ioc (Y-1) (Y+1)
  let S := Ioi (Y/2) \ U
  have hY₀ : 0 < Y := by linarith only [hY,A.T_nonneg]
  have hY₂ : (2:ℝ) ≤ Y := by linarith only [hY,A.T_nonneg]
  have hYp : 0 < Y/2 := by positivity
  have h1 : Y-1 ≤ Y+1 := by linarith
  have hF : IntegrableOn F (Ioi 0) volume := by
    have hc : Measurable (fun t : ℝ => (((σ*(t-Y):ℝ):ℂ)*I)) := by fun_prop
    exact (cauchySourceTransform_integrable_norm_of_gap hc A.l1 (abs_pos.mpr hx)
      (z := (x:ℂ)) (ae_of_all _ fun t => cauchyRayBankDenom_horizontal σ x (t-Y))).1
  have hg (t : ℝ) (ht : t ∈ Icc (Y-1) (Y+1)) : T < t := by
    linarith only [A.T_nonneg,hY,ht.1]
  have hK : ∀ t ∈ Icc (Y-1) (Y+1), ‖g₁ t‖ ≤ 2*C/Y := by
    intro t ht
    have ht₂ : Y/2 ≤ t := by linarith only [hY₂,ht.1]
    have ht1 : 1 ≤ t := by linarith only [hY₂,ht₂]
    have hts : Y/2 ≤ t^2 := by
      have H := mul_nonneg (by linarith only [ht1] : 0 ≤ t) (sub_nonneg.mpr ht1)
      nlinarith only [ht₂,H]
    calc
      _ ≤ C/t^2 := A.slope t (hg t ht)
      _ ≤ C/(Y/2) := div_le_div_of_nonneg_left A.C_nonneg hYp hts
      _ = _ := by ring
  have hLocal := cauchyRayBank_local_subtraction hσ hx (by positivity [A.C_nonneg])
    (fun t ht => A.deriv t (hg t ht)) hK
  have hgy : ‖g Y‖ ≤ C/Y := by
    have H := A.value Y (by linarith only [A.T_nonneg,hY])
    exact H.trans (div_le_div_of_nonneg_left A.C_nonneg hY₀ (by
      have H' := mul_nonneg hY₀.le (show 0 ≤ Y-1 by linarith only [hY₂])
      nlinarith only [H']))
  have hLoc : ‖∫ t in U,F t‖ ≤ (4+Real.pi)*C/Y := by
    have H := hLocal.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hgy Real.pi_pos.le))
    change ‖∫ t in Ioc (Y-1) (Y+1), F t‖ ≤ _
    rw [← intervalIntegral.integral_of_le h1]
    exact H.trans_eq (by ring)
  have hinner : ‖∫ t in (0:ℝ)..Y/2,F t‖ ≤ 2*G/Y := by
    have hS : Ioc (0:ℝ) (Y/2) ⊆ Ioi 0 := fun _ h => h.1
    have hGAll : IntegrableOn (fun t => ‖g t‖) (Ioi 0) volume := A.l1.norm
    have hG := hGAll.mono_set hS
    have H := norm_integral_le_of_norm_le (hG.div_const (Y/2)) (f := F) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hgap := cauchyRayBankDenom_vertical hσ x (t-Y)
      have hd : Y/2 ≤ ‖cauchyRayBankDenom σ x (t-Y)‖ := by
        have hneg : t-Y ≤ 0 := by linarith only [ht.2,hY₀]
        rw [abs_of_nonpos hneg] at hgap
        linarith only [ht.2,hgap]
      simpa only [F,norm_div] using div_le_div_of_nonneg_left (norm_nonneg (g t)) hYp hd)
    rw [intervalIntegral.integral_of_le hYp.le]
    refine H.trans ?_
    rw [integral_div]
    have hmono : (∫ t in Ioc (0:ℝ) (Y/2), ‖g t‖) ≤ G :=
      setIntegral_mono_set A.l1.norm (ae_of_all _ fun _ => norm_nonneg _) hS.eventuallySubset
    convert div_le_div_of_nonneg_right hmono hYp.le using 1
    ring
  have hcomp (t : ℝ) (ht : t ∈ S) : 1 ≤ ‖cauchyRayBankDenom σ x (t-Y)‖ := by
    have hgap := cauchyRayBankDenom_vertical hσ x (t-Y)
    refine le_trans ?_ hgap
    by_contra! h
    have H := abs_lt.mp h
    exact ht.2 ⟨by linarith only [H.1],by linarith only [H.2]⟩
  have hSsub : S ⊆ Ioi (Y/2) := sdiff_subset
  have hsMeas : MeasurableSet S := measurableSet_Ioi.diff measurableSet_Ioc
  obtain ⟨hMi,hMe⟩ := cauchyRayBank_invSq_tail (C := C) hYp
  have hTail : ‖∫ t in S,F t‖ ≤ 2*C/Y := by
    have H := norm_integral_le_of_norm_le (hMi.mono_set hSsub) (f := F) (by
      filter_upwards [ae_restrict_mem hsMeas] with t ht
      have ht0 : Y/2 < t := hSsub ht
      have htT : T < t := by linarith only [hY,ht0]
      have hh := hcomp t ht
      rw [show ‖F t‖ = ‖g t‖/‖cauchyRayBankDenom σ x (t-Y)‖ from norm_div _ _]
      exact ((div_le_iff₀ (lt_of_lt_of_le (by norm_num) hh)).2
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (norm_nonneg (g t)))).trans
        (A.value t htT))
    refine H.trans ?_
    have hm : (∫ t in S,C/t^2) ≤ ∫ t in Ioi (Y/2),C/t^2 :=
      setIntegral_mono_set hMi (ae_of_all _ fun _ => by positivity [A.C_nonneg]) hSsub.eventuallySubset
    rw [hMe] at hm
    exact hm.trans_eq (by ring)
  have hUsub : U ⊆ Ioi (Y/2) := by
    intro t ht
    have ht₀ : Y-1 < t := ht.1
    change Y/2 < t
    linarith only [hY₂,ht₀]
  have hsplit₁ := intervalIntegral.integral_Ioi_sub_Ioi hF hYp.le
  have hsplit₂ := setIntegral_sdiff measurableSet_Ioc
    (hF.mono_set (Ioi_subset_Ioi hYp.le)) hUsub
  change (∫ t in S,F t) = (∫ t in Ioi (Y/2),F t)-(∫ t in U,F t) at hsplit₂
  have heq : (∫ t in Ioi 0, F t) =
      (∫ t in (0:ℝ)..Y/2,F t)+(∫ t in U,F t)+(∫ t in S,F t) := by
    linear_combination hsplit₁-hsplit₂
  change ‖∫ t in Ioi 0, F t‖ ≤ _
  rw [heq]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  exact (add_le_add (add_le_add hinner hLoc) hTail).trans_eq (by ring)

/-- Uniform far field away from the closed actual ray, with no restriction
on approach angle or on transverse distance. The threshold is expressed
in modulus relative to the ray tip o. -/
theorem cauchySourceTransform_verticalRay_farField
    {g g₁ : ℝ → ℂ} {T C σ : ℝ}
    (A : CauchyRayFarFieldData g g₁ T C) (hσ : σ = 1 ∨ σ = -1)
    {o w : ℂ} (hlarge : 4*(T+1) ≤ ‖w-o‖)
    (hoff : w ∉ (cauchySeparatedLine o ((σ:ℂ)*I)) '' Ici 0) :
    ‖cauchySourceTransform cauchyRayMeasure (cauchySeparatedLine o ((σ:ℂ)*I)) g w‖ ≤
      (4*(∫ t in Ioi 0, ‖g t‖)+(12+2*Real.pi)*C)/‖w-o‖ := by
  let R := ‖w-o‖
  let x := (w-o).re
  let Y := σ*(w-o).im
  let G := ∫ t in Ioi 0, ‖g t‖
  let γ := cauchySeparatedLine o ((σ:ℂ)*I)
  have hRp : 0 < R := by linarith only [hlarge,A.T_nonneg]
  have hRhalf : 0 < R/2 := by positivity
  have hG : 0 ≤ G := integral_nonneg (fun _ => norm_nonneg _)
  have hσabs : |σ| = 1 := by rcases hσ with hr | hr <;> simp [hr]
  have hYeq : |Y| = |(w-o).im| := by unfold Y; rw [abs_mul,hσabs,one_mul]
  have hW : R ≤ |x|+|Y| := by
    rw [hYeq]
    exact Complex.norm_le_abs_re_add_abs_im (w-o)
  have hden (t : ℝ) : γ t-w = cauchyRayBankDenom σ x (t-Y) := by
    unfold γ cauchySeparatedLine cauchyRayBankDenom x Y
    rcases hσ with hp | hp <;> rw [hp] <;> apply Complex.ext <;>
      simp [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.sub_im,Complex.add_im] <;> ring
  have hγ : Measurable γ := by unfold γ cauchySeparatedLine; fun_prop
  have hF {δ : ℝ} (hd : 0 < δ) (hg : ∀ t > 0, δ ≤ ‖γ t-w‖) :
      ‖cauchySourceTransform cauchyRayMeasure γ g w‖ ≤ G/δ := by
    apply (cauchySourceTransform_integrable_norm_of_gap hγ A.l1 hd ?_).2
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    exact hg t ht
  have hfar (hg : ∀ t > 0, R/2 ≤ ‖γ t-w‖) :
      ‖cauchySourceTransform cauchyRayMeasure γ g w‖ ≤ (4*G+(12+2*Real.pi)*C)/R := by
    refine (hF hRhalf hg).trans ?_
    have hnum : 2*G ≤ 4*G+(12+2*Real.pi)*C := by
      have H := mul_nonneg (by positivity : 0 ≤ 12+2*Real.pi) A.C_nonneg
      linarith only [H,hG]
    calc
      G/(R/2) = 2*G/R := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hnum hRp.le
  by_cases hx : R/2 ≤ |x|
  · apply hfar
    intro t _
    rw [hden]
    exact hx.trans (cauchyRayBankDenom_horizontal σ x (t-Y))
  · have hY : R/2 ≤ |Y| := by linarith only [hW,lt_of_not_ge hx]
    by_cases hsg : 0 ≤ Y
    · have hYlarge : 2*(T+1) ≤ Y := by rw [abs_of_nonneg hsg] at hY; linarith only [hY,hlarge]
      have hY' : R/2 ≤ Y := by simpa only [abs_of_nonneg hsg] using hY
      have hxp : x ≠ 0 := by
        intro heq
        have h := hden Y
        rw [sub_self,cauchyRayBankDenom,heq] at h
        have hs : γ Y-w = 0 := h.trans (by simp)
        exact hoff ⟨Y,hsg,sub_eq_zero.mp hs⟩
      have H := cauchyRayBank_farField A hσ hxp hYlarge
      change ‖∫ t in Ioi (0:ℝ), g t/(γ t-w)‖ ≤ _
      simp only [hden]
      apply H.trans
      have hN : 0 ≤ 2*G+(6+Real.pi)*C := by positivity [Real.pi_pos,A.C_nonneg]
      refine (div_le_div_of_nonneg_left hN hRhalf hY').trans_eq ?_
      ring
    · apply hfar
      intro t ht
      rw [hden]
      have H := cauchyRayBankDenom_vertical hσ x (t-Y)
      rw [abs_of_nonneg (by linarith only [ht,lt_of_not_ge hsg])] at H
      rw [abs_of_neg (lt_of_not_ge hsg)] at hY
      linarith only [H,hY,ht]

/-- The uniform estimate in absolute physical target modulus. -/
theorem cauchySourceTransform_verticalRay_farField_absolute
    {g g₁ : ℝ → ℂ} {T C σ : ℝ}
    (A : CauchyRayFarFieldData g g₁ T C) (hσ : σ = 1 ∨ σ = -1)
    {o w : ℂ} (hlarge : 2*‖o‖+4*(T+1) ≤ ‖w‖)
    (hoff : w ∉ (cauchySeparatedLine o ((σ:ℂ)*I)) '' Ici 0) :
    ‖cauchySourceTransform cauchyRayMeasure (cauchySeparatedLine o ((σ:ℂ)*I)) g w‖ ≤
      (8*(∫ t in Ioi 0, ‖g t‖)+(24+4*Real.pi)*C)/‖w‖ := by
  let G := ∫ t in Ioi 0, ‖g t‖
  have hG : 0 ≤ G := integral_nonneg (fun _ => norm_nonneg _)
  have H := norm_add_le (w-o) o
  rw [sub_add_cancel] at H
  have hR : 4*(T+1) ≤ ‖w-o‖ := by linarith only [H,hlarge,norm_nonneg o]
  have hhalf : ‖w‖/2 ≤ ‖w-o‖ := by linarith only [H,hlarge,A.T_nonneg]
  have hp : 0 < ‖w‖/2 := by linarith only [hlarge,A.T_nonneg,norm_nonneg o]
  have hN : 0 ≤ 4*G+(12+2*Real.pi)*C := by positivity [Real.pi_pos,A.C_nonneg]
  refine (cauchySourceTransform_verticalRay_farField A hσ hR hoff).trans ?_
  exact (div_le_div_of_nonneg_left hN hp hhalf).trans_eq (by ring)

/-- Exact algebra behind the higher-order far field after moment
cancellation. It applies also to a disjoint union of source pieces
encoded in a single measure space. The actual residual uses the
density γ^p g, so its tail estimate can be established separately. -/
theorem cauchySourceTransform_eq_div_pow_of_zero_moments
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {γ g : α → ℂ} {z : ℂ} (hz : z ≠ 0) {p : ℕ}
    (hgap : ∀ᵐ t ∂μ, γ t-z ≠ 0)
    (hrow : ∀ j ≤ p, Integrable (fun t => (γ t)^j*g t/(γ t-z)) μ)
    (hMom : ∀ j < p, Integrable (fun t => (γ t)^j*g t) μ ∧
      (∫ t, (γ t)^j*g t ∂μ) = 0) :
    cauchySourceTransform μ γ g z =
      cauchySourceTransform μ γ (fun t => (γ t)^p*g t) z / z^p := by
  let F (j : ℕ) (t : α) := (γ t)^j*g t/(γ t-z)
  let M (j : ℕ) (t : α) := (γ t)^j*g t
  let I₀ (j : ℕ) := ∫ t, F j t ∂μ
  have hstep (j : ℕ) (hj : j < p) : I₀ (j+1) = z*I₀ j := by
    have H : F (j+1) =ᵐ[μ] (fun t => M j t+z*F j t) := by
      filter_upwards [hgap] with t ht
      unfold F M
      rw [pow_succ]
      field_simp [ht]
      ring
    unfold I₀
    rw [integral_congr_ae H,integral_add (hMom j hj).1
      ((hrow j hj.le).const_mul z),integral_const_mul,(hMom j hj).2,zero_add]
  have hpower : ∀ j ≤ p, I₀ j = z^j*I₀ 0 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [hstep j (by exact hj),ih (Nat.le_of_succ_le hj),pow_succ']
      ring
  have h0 : I₀ 0 = cauchySourceTransform μ γ g z := by simp [I₀,F,cauchySourceTransform]
  have H := hpower p le_rfl
  change _ = I₀ p/z^p
  apply (eq_div_iff (pow_ne_zero _ hz)).mpr
  rw [H,h0,mul_comm]

end Nuttall.DeficitI
