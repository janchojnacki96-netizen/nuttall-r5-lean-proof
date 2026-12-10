import Nuttall.DeficitIPhysicalEndpointChart
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Uniform analytic input for the physical endpoint chart

The compact scales are derived from the exact saddle equations.  The
bounds for the Airy coordinate use the physical multiplier, the correct
sheet factor, and the same analytic branch as the B endpoint module.
The endpoint estimate does not require the real part of the tip to be
strictly positive.  These phase estimates are separate from containment
of the Mellin weight in its analyticity region.
-/
noncomputable section

open Set Metric Complex
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointMultiplier
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open scoped NNReal Interval

namespace Nuttall.DeficitI

def endpointRMin (C : ℝ) : ℝ := min 2 (Real.exp (C - 1))
def endpointRMax (C : ℝ) : ℝ := max 2 (3 * Real.exp (C - 1))
def endpointUMin (C : ℝ) : ℝ := endpointRMin C / 3
def endpointHMin (C E : ℝ) : ℝ := endpointRMin C / (2 * (2 + E * endpointRMax C))
def endpointBMin (C E : ℝ) : ℝ := Real.sqrt (4 * endpointUMin C * endpointHMin C E)

theorem endpointRMin_pos (C : ℝ) : 0 < endpointRMin C :=
  lt_min (by norm_num) (Real.exp_pos _)

theorem endpointRMax_pos (C : ℝ) : 0 < endpointRMax C :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _ : (2 : ℝ) ≤ _)

theorem endpointUMin_pos (C : ℝ) : 0 < endpointUMin C := by
  unfold endpointUMin
  exact div_pos (endpointRMin_pos C) (by norm_num)

theorem endpointHMin_pos {C E : ℝ} (hE : 0 ≤ E) : 0 < endpointHMin C E := by
  unfold endpointHMin
  have := endpointRMax_pos C
  exact div_pos (endpointRMin_pos C) (by positivity)

theorem endpointBMin_pos {C E : ℝ} (hE : 0 ≤ E) : 0 < endpointBMin C E := by
  unfold endpointBMin
  exact Real.sqrt_pos_of_pos
    (mul_pos (mul_pos (by norm_num) (endpointUMin_pos C)) (endpointHMin_pos hE))

/-- The parameter box survives X at either edge of the complex window
and the limiting ε=0.  In particular the tips do not coalesce. -/
theorem endpointSaddle_box
    {C E R u h b lam ε : ℝ}
    (hR : 0 < R) (hu : 0 < u) (hb : 0 ≤ b)
    (he : 0 ≤ ε) (heE : ε ≤ E)
    (hl : (1/2 : ℝ) ≤ lam) (hL : lam ≤ 4/3)
    (hs : h = lam * R / (2 + ε * R))
    (hsum : u = R - h) (hb₂ : b^2 = 4*u*h)
    (hsolve : 2 / R = 1 + ε * (Real.log u + 1 - C)) :
    endpointRMin C ≤ R ∧ R ≤ endpointRMax C ∧
      endpointUMin C ≤ u ∧ u ≤ endpointRMax C ∧
      endpointHMin C E ≤ h ∧ h ≤ endpointRMax C ∧
      endpointBMin C E ≤ b ∧ b ≤ endpointRMax C := by
  have hE : 0 ≤ E := he.trans heE
  have hlam : 0 < lam := by linarith
  have hden : 0 < (2 + ε * R) := by positivity
  have hh : 0 < h := by rw [hs]; positivity
  have hu₁ : u ≤ R := by linarith
  have hh₂ : h ≤ (2/3) * R := by
    rw [hs, div_le_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_right hL hR.le
    have H := mul_nonneg (show 0 ≤ (2/3 : ℝ) * R by positivity)
      (mul_nonneg he hR.le)
    nlinarith only [H, hmul]
  have hu₂ : R / 3 ≤ u := by linarith
  have hmin : endpointRMin C ≤ R := by
    by_cases H : Real.exp (C-1) ≤ R
    · exact (min_le_right _ _).trans H
    · have hlog : Real.log u ≤ C - 1 := by
        rw [← Real.log_exp (C-1)]
        exact Real.log_le_log hu (hu₁.trans (le_of_not_ge H))
      have hsolve' : 2 / R ≤ 1 := by
        rw [hsolve]
        have := mul_nonpos_of_nonneg_of_nonpos he
          (show Real.log u + 1 - C ≤ 0 by linarith)
        linarith
      have H' := (div_le_iff₀ hR).mp hsolve'
      exact (min_le_left _ _).trans (by linarith)
  have hmax : R ≤ endpointRMax C := by
    by_cases H : R ≤ 3 * Real.exp (C-1)
    · exact H.trans (le_max_right _ _)
    · have hlog : C - 1 ≤ Real.log u := by
        rw [← Real.log_exp (C-1)]
        exact Real.log_le_log (Real.exp_pos _)
          ((show Real.exp (C-1) ≤ R/3 by linarith [le_of_not_ge H]).trans hu₂)
      have hsolve' : 1 ≤ 2 / R := by
        rw [hsolve]
        have := mul_nonneg he (show 0 ≤ Real.log u + 1 - C by linarith)
        linarith
      have H' := (le_div_iff₀ hR).mp hsolve'
      exact (by linarith : R ≤ 2).trans (le_max_left _ _)
  have hU : endpointUMin C ≤ u := (div_le_div_of_nonneg_right hmin
    (by norm_num : (0 : ℝ) ≤ 3)).trans hu₂
  have hH : endpointHMin C E ≤ h := by
    unfold endpointHMin
    rw [hs, ← div_div]
    exact div_le_div₀
      (by have := endpointRMin_pos C; positivity)
      (by nlinarith only [mul_le_mul hl hmin (endpointRMin_pos C).le hlam.le])
      hden
      (by linarith [mul_le_mul heE hmax hR.le hE])
  have hbmin : endpointBMin C E ≤ b := by
    unfold endpointBMin
    rw [← Real.sqrt_sq hb]
    apply Real.sqrt_le_sqrt
    rw [hb₂]
    have hprod := mul_le_mul hU hH (endpointHMin_pos hE).le hu.le
    nlinarith only [hprod]
  have hbmax : b ≤ R := by
    have hhmu : u+h = R := by linarith
    have H' : b^2 ≤ R^2 := by rw [← hhmu]; nlinarith only [hb₂, sq_nonneg (u-h)]
    exact (sq_le_sq₀ hb hR.le).mp H'
  exact ⟨hmin,hmax,hU,hu₁.trans hmax,hH,(by linarith : h ≤ R).trans hmax,
    hbmin,hbmax.trans hmax⟩

def endpointChartLower (bmin Rmax : ℝ) : ℝ :=
  min 1 ((Real.sqrt bmin * bmin / Rmax^3)^2)

/-- Uniform nonzero center derivative of the very same physical L as
in B.  The elementary constant avoids any branch of real cube roots. -/
theorem endpointPhysicalChart_deriv_lower
    {a b u h R ε σ bmin Rmax : ℝ}
    (ha : 0 ≤ a) (hbmin : 0 < bmin) (hb : bmin ≤ b)
    (hu : 0 < u) (hh : 0 ≤ h) (hR : 0 < R) (hRmax : R ≤ Rmax)
    (he : 0 ≤ ε) (hσ : σ = 1 ∨ σ = -1)
    (hgeom : a^2+b^2 = R^2) :
    let A := endpointPoint a b σ
    let B₀ := endpointFactor b σ
    let H := endpointH (2*(A-(a:ℂ))) B₀ (fun ξ => phaseM u h R ε (A+ξ))
    let κ := (σ:ℂ)*(Real.pi:ℂ)*Complex.I
    0 < endpointChartLower bmin Rmax ∧
      endpointChartLower bmin Rmax ≤ ‖deriv (chartL H κ) 0‖ ∧
      2 * (Real.sqrt bmin * bmin / Rmax^3) ≤ (H 0).re := by
  intro A B₀ H κ
  have hb' : 0 < b := hbmin.trans_le hb
  have hRmax' : 0 < Rmax := hR.trans_le hRmax
  have hTilt := endpoint_B0_phaseM_lower ha hb' hu hh hR he hσ
  have hnormA : 0 < |A.im| := by
    rcases hσ with hs | hs <;> simp [A,endpointPoint,hs,abs_of_pos hb',hb']
  have hM : AnalyticAt ℂ (fun ξ => phaseM u h R ε (A+ξ)) 0 :=
    phaseM_analytic_at_endpoint hu hh ha hnormA
  have hH : AnalyticAt ℂ H 0 := endpointH_analytic hM
  have hHval : H 0 = B₀ * phaseM u h R ε A := by simp [H,endpointH,rootFactor_zero]
  have hHpos : 0 < (H 0).re := by
    rw [hHval]
    exact hTilt.1.trans_le hTilt.2
  obtain ⟨_,_,hd,_⟩ := endpoint_chart_local κ hH hHpos
  let c : ℝ := Real.sqrt bmin * bmin / Rmax^3
  have hc : 0 < c := by dsimp [c]; positivity
  have hlo : 2*c ≤ (H 0).re := by
    rw [hHval]
    refine le_trans ?_ hTilt.2
    have hm : Real.sqrt bmin * bmin ≤ Real.sqrt b * (a+b) :=
      mul_le_mul (Real.sqrt_le_sqrt hb) (by linarith) hbmin.le (Real.sqrt_nonneg _)
    have hRc : R^3 ≤ Rmax^3 := by gcongr
    have H' := div_le_div₀ (show 0 ≤ Real.sqrt b * (a+b) by positivity) hm
      (show 0 < R^3 by positivity) hRc
    have heq : Real.sqrt b * ((2 / R) * ((a + b) / R^2))
        = 2 * (Real.sqrt b * (a + b) / R^3) := by
      field_simp [hR.ne']
    rw [hgeom, heq]
    exact mul_le_mul_of_nonneg_left H' (by norm_num)
  have hQ : c ≤ ‖chartQ H 0‖ := by
    have hQre : (chartQ H 0).re = (H 0).re/2 := by
      rw [chartQ_zero, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.div_ofReal_re]
    exact (by rw [hQre]; linarith : c ≤ (chartQ H 0).re).trans (Complex.re_le_norm _)
  have hQne : chartQ H 0 ≠ 0 := by
    intro heq
    rw [heq,norm_zero] at hQ
    linarith
  have hκ : Complex.exp (-κ) = -1 := by
    rcases hσ with hs | hs <;>
      simp [κ,hs,Complex.exp_neg_pi_mul_I, Complex.exp_pi_mul_I]
  have hcub : (chartScale H κ 0)^3 = -(chartQ H 0) := by
    unfold chartScale
    rw [← Complex.exp_nat_mul _ 3,
      show ((3:ℕ):ℂ)*((Complex.log (chartQ H 0)-κ)/3) =
        Complex.log (chartQ H 0)+(-κ) by ring,
      Complex.exp_add, Complex.exp_log hQne, hκ]
    ring
  have hcubNorm : ‖deriv (chartL H κ) 0‖^3 = ‖chartQ H 0‖^2 := by
    rw [hd.deriv, ← norm_pow]
    rw [show ((chartScale H κ 0)^2)^3 = ((chartScale H κ 0)^3)^2 by ring]
    rw [hcub, norm_pow, norm_neg]
  change 0 < min 1 (c^2) ∧ min 1 (c^2) ≤ _ ∧ _
  refine ⟨lt_min (by norm_num) (sq_pos_of_pos hc), ?_, hlo⟩
  by_contra! hfail
  let n := ‖deriv (chartL H κ) 0‖
  have hn : 0 ≤ n := norm_nonneg _
  have hn₁ : n ≤ 1 := hfail.le.trans (min_le_left _ _)
  have hn₂ : n^2 ≤ 1 := by
    exact (pow_le_pow_left₀ hn hn₁ 2).trans_eq (one_pow 2)
  have hn₃ : n^3 ≤ n := by
    nlinarith only [mul_le_mul_of_nonneg_left hn₂ hn]
  have hnc : c^2 ≤ n^3 := by rw [hcubNorm]; gcongr
  exact (not_lt_of_ge ((min_le_right 1 _).trans (hnc.trans hn₃))) hfail

open Filter MeasureTheory

private theorem endpointIoc_subset : uIoc (0:ℝ) 1 ⊆ Icc 0 1 := by
  rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact Ioc_subset_Icc_self

/-- Differentiate an ordinary finite parameter integral on an *entire*
open set given bounds there, rather than shrink a disk for each point. -/
private theorem endpointIntegral_analytic
    {S : Set ℂ} (hS : IsOpen S) {f f' : ℂ → ℝ → ℂ} {B : ℝ}
    (hf : ∀ z ∈ S, ContinuousOn (f z) (Icc 0 1))
    (hf' : ∀ z ∈ S, ContinuousOn (f' z) (Icc 0 1))
    (hder : ∀ z ∈ S, ∀ t ∈ Icc 0 1, HasDerivAt (fun y => f y t) (f' z t) z)
    (hbound : ∀ z ∈ S, ∀ t ∈ Icc 0 1, ‖f' z t‖ ≤ B) :
    AnalyticOnNhd ℂ (fun z => ∫ t in (0:ℝ)..1, f z t) S := by
  have H (z : ℂ) (hz : z ∈ S) :
      HasDerivAt (fun z => ∫ t in (0:ℝ)..1, f z t)
        (∫ t in (0:ℝ)..1, f' z t) z := by
    have hn := hS.mem_nhds hz
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := f) (F' := f') (bound := fun _ => B) hn
      (by
        filter_upwards [hn] with y hy
        exact ((hf y hy).mono endpointIoc_subset).aestronglyMeasurable measurableSet_uIoc)
      ((hf z hz).intervalIntegrable_of_Icc (by norm_num))
      (((hf' z hz).mono endpointIoc_subset).aestronglyMeasurable measurableSet_uIoc)
      (ae_of_all _ fun t ht y hy => hbound y hy t (endpointIoc_subset ht))
      (continuous_const.intervalIntegrable 0 1)
      (ae_of_all _ fun t ht y hy => hder y hy t (endpointIoc_subset ht))).2
  exact (show DifferentiableOn ℂ (fun z => ∫ t in (0:ℝ)..1, f z t) S
    from fun z hz => (H z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hS

/-- The true meromorphic-looking formula for M is analytic and bounded
on the entire fixed phase disk, even at Re A = 0. -/
theorem endpointPhaseMultiplier_uniformDisk
    {u h R ε d : ℝ} {A : ℂ}
    (hu : 0 < u) (hh : 0 ≤ h) (hR : 0 < R) (he : 0 ≤ ε)
    (hd : 0 < d) (ha : 0 ≤ A.re) (hdu : 2*d ≤ u) (hdb : 2*d ≤ |A.im|) :
    AnalyticOnNhd ℂ (fun z => phaseM u h R ε (A+z)) (ball 0 (d/2)) ∧
    ∀ z ∈ ball (0:ℂ) (d/2), ‖phaseM u h R ε (A+z)‖ ≤ (2/R+ε)/(d/2) := by
  let S := ball (0:ℂ) (d/2)
  let D (z : ℂ) (t : ℝ) := phaseDenom u h (A+z) t
  have hgap (z : ℂ) (hz : z ∈ S) (t : ℝ) (ht : t ∈ Icc 0 1) :
      d/2 ≤ ‖D z t‖ :=
    phaseDenom_disk_lower hu hh ha hdu hdb (by simpa using mem_ball_iff_norm.mp hz) ht
  have hDne (z : ℂ) (hz : z ∈ S) (t : ℝ) (ht : t ∈ Icc 0 1) : D z t ≠ 0 := by
    intro h
    have H := hgap z hz t ht
    rw [h, norm_zero] at H
    linarith
  have hAne (z : ℂ) (hz : z ∈ S) : A+z ≠ 0 := by
    simpa [D, phaseDenom] using hDne z hz 1 (by norm_num)
  have hnormA (z : ℂ) (hz : z ∈ S) : d/2 ≤ ‖A+z‖ := by
    simpa [D, phaseDenom] using hgap z hz 1 (by norm_num)
  have hDc (z : ℂ) : ContinuousOn (D z) (Icc 0 1) := by unfold D phaseDenom; fun_prop
  have hInt : AnalyticOnNhd ℂ (fun z => ∫ t in (0:ℝ)..1, (D z t)⁻¹) S := by
    apply endpointIntegral_analytic isOpen_ball
      (f' := fun z t => -(t:ℂ)/(D z t)^2) (B := 1/(d/2)^2)
    · exact fun z hz => (hDc z).inv₀ (hDne z hz)
    · intro z hz
      have ht : ContinuousOn (fun t : ℝ => -(t:ℂ)) (Icc 0 1) := by fun_prop
      exact ht.div₀ ((hDc z).pow 2) (fun t ht => pow_ne_zero _ (hDne z hz t ht))
    · intro z hz t ht
      have hl := ((hasDerivAt_id' z).const_add A).const_mul (t:ℂ)
      rw [mul_one] at hl
      have hD : HasDerivAt (fun y => D y t) (t:ℂ) z :=
        hl.const_add (((1-t)*(u+h*t) : ℝ):ℂ)
      exact hD.inv (hDne z hz t ht)
    · intro z hz t ht
      rw [norm_div, norm_neg, norm_pow, Complex.norm_of_nonneg ht.1]
      exact (div_le_div_of_nonneg_right ht.2 (sq_nonneg _)).trans
        (one_div_le_one_div_of_le (by positivity)
          ((sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr (hgap z hz t ht)))
  constructor
  · intro z hz
    have hlin : AnalyticAt ℂ (fun z : ℂ => A+z) z := analyticAt_const.add analyticAt_id
    exact (analyticAt_const.mul (hlin.inv (hAne z hz))).add
      (analyticAt_const.mul (hInt z hz))
  · intro z hz
    have hi : ‖∫ t in (0:ℝ)..1, (D z t)⁻¹‖ ≤ 1/(d/2) := by
      have H := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0:ℝ)) (b := 1) (f := fun t => (D z t)⁻¹) (C := 1/(d/2)) (by
          intro t ht
          rw [norm_inv, ← one_div]
          exact one_div_le_one_div_of_le (by positivity) (hgap z hz t (endpointIoc_subset ht)))
      simpa using H
    have hAi : ‖(A+z)⁻¹‖ ≤ 1/(d/2) := by
      rw [norm_inv, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (hnormA z hz)
    change ‖((2/R:ℝ):ℂ)*(A+z)⁻¹+(ε:ℂ)*(∫ t in (0:ℝ)..1, (D z t)⁻¹)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by positivity : 0 ≤ 2/R),
      Complex.norm_of_nonneg he]
    rw [add_div]
    rw [show 2/R/(d/2)+ε/(d/2) = (2/R)*(1/(d/2))+ε*(1/(d/2)) by ring]
    exact add_le_add (mul_le_mul_of_nonneg_left hAi (by positivity))
      (mul_le_mul_of_nonneg_left hi he)

/-- Cauchy's estimate uniformly on an inner half disk, for any order. -/
private theorem endpointCauchyEstimate
    {F : ℂ → ℂ} {r B : ℝ} (hr : 0 < r)
    (hF : AnalyticOnNhd ℂ F (ball 0 r))
    (hB : ∀ z ∈ ball (0:ℂ) r, ‖F z‖ ≤ B)
    (n : ℕ) {z : ℂ} (hz : z ∈ closedBall (0:ℂ) (r/2)) :
    ‖iteratedDeriv n F z‖ ≤ n.factorial * B / (r/4)^n := by
  have hsub : closedBall z (r/4) ⊆ ball (0:ℂ) r := by
    intro w hw
    rw [mem_ball, mem_closedBall] at *
    linarith [dist_triangle w z (0:ℂ)]
  have hdiff : DifferentiableOn ℂ F (closedBall z (r/4)) :=
    hF.differentiableOn.mono hsub
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by positivity)
    (hdiff.diffContOnCl_ball subset_rfl) (fun w hw => hB w (hsub (sphere_subset_closedBall hw)))

private theorem endpointRadial_scale (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖(t:ℂ)^2‖ ≤ 1 := by
  rw [norm_pow, Complex.norm_of_nonneg ht.1]
  nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr ht.2), ht.2]

private theorem endpointRadial_mem {z : ℂ} {r : ℝ}
    (hz : z ∈ ball (0:ℂ) r) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (t:ℂ)^2*z ∈ ball (0:ℂ) r := by
  simp only [mem_ball_iff_norm, sub_zero] at hz ⊢
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (endpointRadial_scale t ht)).trans_lt hz

/-- Radial coefficient with analyticity and two control bounds on the
same inner disk.  A Cauchy estimate controls variation from the tip. -/
private theorem endpointChartQ_uniform
    {H : ℂ → ℂ} {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hH : AnalyticOnNhd ℂ H (ball 0 r))
    (hB : ∀ z ∈ ball (0:ℂ) r, ‖H z‖ ≤ K) :
    AnalyticOnNhd ℂ (chartQ H) (ball 0 (r/2)) ∧
    ∀ z ∈ ball (0:ℂ) (r/2),
      ‖chartQ H z‖ ≤ (3/2)*K ∧
      ‖chartQ H z-chartQ H 0‖ ≤ (3/2)*(K/(r/4))*‖z‖ := by
  let S := ball (0:ℂ) (r/2)
  let J (z : ℂ) (t : ℝ) := (t:ℂ)^2 * H ((t:ℂ)^2*z)
  let J₁ (z : ℂ) (t : ℝ) := (t:ℂ)^2 * (deriv H ((t:ℂ)^2*z) * (t:ℂ)^2)
  have hsub : S ⊆ ball (0:ℂ) r := ball_subset_ball (by linarith)
  have hDc (z : ℂ) (hz : z ∈ S) :
      ContinuousOn (fun t : ℝ => (t:ℂ)^2*z) (Icc 0 1) := by fun_prop
  have htc : ContinuousOn (fun t : ℝ => (t:ℂ)^2) (Icc 0 1) := by fun_prop
  have Hcont (z : ℂ) (hz : z ∈ S) : ContinuousOn (J z) (Icc 0 1) :=
    htc.mul (hH.continuousOn.comp (hDc z hz)
      (fun t ht => hsub (endpointRadial_mem hz ht)))
  have hb₁ (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (r/2)) : ‖deriv H z‖ ≤ K/(r/4) := by
    simpa using endpointCauchyEstimate hr hH hB 1 hz
  have Ha : AnalyticOnNhd ℂ (fun z => ∫ t in (0:ℝ)..1, J z t) S := by
    apply endpointIntegral_analytic isOpen_ball (f' := J₁) (B := K/(r/4)) Hcont
    · intro z hz
      exact htc.mul ((hH.deriv.continuousOn.comp (hDc z hz)
        (fun t ht => hsub (endpointRadial_mem hz ht))).mul htc)
    · intro z hz t ht
      have h := (hH _ (hsub (endpointRadial_mem hz ht))).differentiableAt.hasDerivAt
      have htder : HasDerivAt (fun y : ℂ => (t:ℂ)^2*y) ((t:ℂ)^2) z := by
        simpa using (hasDerivAt_id' z).const_mul ((t:ℂ)^2)
      exact (h.comp z htder).const_mul ((t:ℂ)^2)
    · intro z hz t ht
      have t₁ := endpointRadial_scale t ht
      have d₁ := hb₁ _ (ball_subset_closedBall (endpointRadial_mem hz ht))
      unfold J₁
      rw [norm_mul,norm_mul]
      exact (mul_le_mul t₁ (mul_le_mul d₁ t₁ (norm_nonneg _) (by positivity))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)).trans_eq (by ring)
  have hEq (z : ℂ) : chartQ H z = (3/2:ℂ)*(∫ t in (0:ℝ)..1, J z t) := by
    unfold chartQ radialJ J
    ring
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [show chartQ H = (fun z => (3/2:ℂ)*(∫ t in (0:ℝ)..1, J z t)) from funext hEq]
    exact analyticAt_const.mul (Ha z hz)
  · intro z hz
    have hn : ‖(3/2:ℂ)‖ = (3/2:ℝ) := by
      rw [show (3/2:ℂ) = ((3/2:ℝ):ℂ) by push_cast; norm_cast,
        Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
    have hi : ‖∫ t in (0:ℝ)..1, J z t‖ ≤ K := by
      simpa using (intervalIntegral.norm_integral_le_of_norm_le_const (C := K)
        (f := J z) (a := (0:ℝ)) (b := 1) (fun t ht => by
          unfold J
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (endpointRadial_scale t (endpointIoc_subset ht))
            (norm_nonneg _)).trans (by
              simpa using hB _ (hsub (endpointRadial_mem hz (endpointIoc_subset ht))))))
    refine ⟨by rw [hEq, norm_mul, hn]; gcongr, ?_⟩
    have H0 : (0:ℂ) ∈ S := mem_ball_self (by positivity)
    have hcom {y : ℂ} (hy : y ∈ S) : ‖H y-H 0‖ ≤ K/(r/4)*‖y‖ := by
      have Hr : closedBall (0:ℂ) (r/2) ⊆ ball 0 r :=
        closedBall_subset_ball (by linarith)
      have hd x hx := (hH x (Hr hx)).differentiableAt.hasDerivAt
      have h := (convex_closedBall (0:ℂ) (r/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx => (hd x hx).hasDerivWithinAt) (fun x hx => hb₁ x hx)
        (ball_subset_closedBall H0) (ball_subset_closedBall hy)
      simpa using h
    have hj : ‖∫ t in (0:ℝ)..1, (J z t-J 0 t)‖ ≤ K/(r/4)*‖z‖ := by
      simpa using (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := K/(r/4)*‖z‖) (f := fun t => J z t-J 0 t)
        (a := (0:ℝ)) (b := 1) (by
          intro t ht
          have ht' := endpointIoc_subset ht
          have hcomp := hcom (endpointRadial_mem hz ht')
          have hscl := endpointRadial_scale t ht'
          rw [show J z t-J 0 t = (t:ℂ)^2*(H ((t:ℂ)^2*z)-H 0) by simp [J, mul_sub] ]
          rw [norm_mul]
          refine (mul_le_mul_of_nonneg_right hscl (norm_nonneg _)).trans ?_
          rw [one_mul]
          refine hcomp.trans ?_
          rw [norm_mul]
          gcongr
          exact mul_le_of_le_one_left (norm_nonneg _) hscl))
    rw [hEq, hEq, ← mul_sub,
      ← intervalIntegral.integral_sub
        ((Hcont z hz).intervalIntegrable_of_Icc (by norm_num))
        ((Hcont 0 H0).intervalIntegrable_of_Icc (by norm_num)),
      norm_mul, hn]
    convert mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 3/2) using 1; ring

private theorem endpointRoot_disk
    {c B₀ : ℂ} {b bmax r : ℝ} (hb : 0 < b) (hbM : b ≤ bmax)
    (hr : r ≤ b) (hc : ‖c‖ = 2*b) (hB : B₀^2 = c) :
    AnalyticOnNhd ℂ (rootFactor c B₀) (ball 0 r) ∧
    ∀ z ∈ ball (0:ℂ) r, ‖rootFactor c B₀ z‖ ≤ 1+3*bmax := by
  have hc0 : c ≠ 0 := by
    intro heq
    rw [heq,norm_zero] at hc
    linarith
  have hpos (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : 0 < (1+z/c).re := by
    have H : ‖z‖ < r := by simpa [mem_ball_iff_norm] using hz
    have hsmall : ‖z/c‖ < 1 := by
      rw [norm_div, hc, div_lt_iff₀ (by positivity)]
      linarith
    have hRe := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hsmall)
    rw [Complex.add_re, Complex.one_re]
    linarith [hRe.1]
  constructor
  · intro z hz
    have hLin : AnalyticAt ℂ (fun w : ℂ => 1+w/c) z := by fun_prop
    have hLog := hLin.clog (Complex.mem_slitPlane_iff.mpr (Or.inl (hpos z hz)))
    exact analyticAt_const.mul (analyticAt_cexp.comp (hLog.div_const))
  · intro z hz
    have hne : 1+z/c ≠ 0 := by
      intro heq
      have := hpos z hz
      rw [heq,Complex.zero_re] at this
      linarith
    have hsq : ‖rootFactor c B₀ z‖^2 = ‖c+z‖ := by
      rw [← norm_pow, rootFactor_square hc0 hB hne]
    have hn : ‖z‖ < r := by simpa [mem_ball_iff_norm] using hz
    have hsum : ‖c+z‖ ≤ 3*bmax := (norm_add_le _ _).trans (by linarith)
    nlinarith only [hsq, hsum, sq_nonneg (‖rootFactor c B₀ z‖-1)]

private theorem endpointChartL_disk
    {H : ℂ → ℂ} {κ : ℂ} {r K c : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) (hc : 0 < c)
    (hH : AnalyticOnNhd ℂ H (ball 0 r))
    (hB : ∀ z ∈ ball (0:ℂ) r, ‖H z‖ ≤ K)
    (hH0 : 2*c ≤ (H 0).re) (hκ : Complex.exp (-κ) = -1) :
    let s := min (r/2) (c/(2*(1+(3/2)*(K/(r/4)))))
    0 < s ∧
    AnalyticOnNhd ℂ (chartL H κ) (ball 0 s) ∧
    (∀ z ∈ ball (0:ℂ) s, 0 < (chartQ H z).re) ∧
    ∀ z ∈ ball (0:ℂ) s, ‖chartL H κ z‖ ≤ s * max 1 ((3/2)*K) := by
  intro s
  let C := (3/2)*(K/(r/4))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hd : 0 < 2*(1+C) := by positivity
  have hs : 0 < s := lt_min (by positivity) (div_pos hc hd)
  have hsub : ball (0:ℂ) s ⊆ ball 0 (r/2) := ball_subset_ball (min_le_left _ _)
  obtain ⟨hQ, hQb⟩ := endpointChartQ_uniform hr hK hH hB
  have hQ0 : c ≤ (chartQ H 0).re := by
    rw [chartQ_zero, show (2:ℂ) = ((2:ℝ):ℂ) by norm_num, Complex.div_ofReal_re]
    linarith
  have hQr (z : ℂ) (hz : z ∈ ball (0:ℂ) s) : 0 < (chartQ H z).re := by
    have hn : ‖z‖ < s := by simpa [mem_ball_iff_norm] using hz
    have hln : ‖z‖ ≤ c/(2*(1+C)) := hn.le.trans (min_le_right _ _)
    have hhalf : C*‖z‖ ≤ c/2 := by
      have H' := (le_div_iff₀ hd).mp hln
      nlinarith only [H', norm_nonneg z]
    have hdiff := (hQb z (hsub hz)).2.trans hhalf
    have hr' := (Complex.abs_re_le_norm _).trans hdiff
    rw [Complex.sub_re] at hr'
    linarith only [hQ0, (abs_le.mp hr').1, hc]
  refine ⟨hs, ?_, hQr, ?_⟩
  · intro z hz
    have hlog := (analyticAt_clog
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hQr z hz)))).comp (hQ z (hsub hz))
    have hS : AnalyticAt ℂ (chartScale H κ) z :=
      analyticAt_cexp.comp ((hlog.sub analyticAt_const).div_const)
    exact analyticAt_id.mul (hS.pow 2)
  · intro z hz
    have hn : ‖z‖ ≤ s := by
      have H' : ‖z‖ < s := by simpa [mem_ball_iff_norm] using hz
      exact H'.le
    have hne : chartQ H z ≠ 0 := by
      intro heq
      have := hQr z hz
      rw [heq,Complex.zero_re] at this
      linarith
    have hcub : (chartScale H κ z)^3 = -(chartQ H z) := by
      unfold chartScale
      rw [← Complex.exp_nat_mul _ 3,
        show ((3:ℕ):ℂ)*((Complex.log (chartQ H z)-κ)/3) =
          Complex.log (chartQ H z)+(-κ) by ring,
        Complex.exp_add, Complex.exp_log hne, hκ]
      ring
    let x := ‖chartScale H κ z‖
    have hnormcub : x^3 = ‖chartQ H z‖ := by
      dsimp [x]
      rw [← norm_pow, hcub, norm_neg]
    have hxsq : x^2 ≤ max 1 ((3/2)*K) := by
      by_cases hx : x ≤ 1
      · exact ((sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hx).trans
          (by simp)
      · have H' : x^2 ≤ x^3 := by
          nlinarith only [mul_nonneg (show 0 ≤ x-1 by linarith) (sq_nonneg x)]
        exact H'.trans ((hnormcub.le.trans (hQb z (hsub hz)).1).trans (le_max_right _ _))
    unfold chartL
    rw [norm_mul, norm_pow]
    exact mul_le_mul hn hxsq (sq_nonneg _) hs.le

/-- Uniform input for the actual physical Airy charts of §6.  This
allows ε=0, a=0, both endpoints, and the full compact λ interval.
No compactness of the family of individually chosen inverse germs
is assumed.  Return derivative closeness at 1/9, precisely enough to
give inverse derivative closeness at 1/8 in the D quantitative
inverse theorem.  The scaled Airy variable is obtained later by
multiplication by q^(2/3). -/
theorem endpointPhysicalChart_uniformInput {C E : ℝ} (hE : 0 ≤ E) :
    ∃ r > 0, ∃ dmin > 0, ∃ K > 0,
    ∀ {a b u h R lam ε σ : ℝ},
      0 ≤ a → 0 ≤ b → 0 < u → 0 < R →
      0 ≤ ε → ε ≤ E → (1/2:ℝ) ≤ lam → lam ≤ 4/3 →
      (σ = 1 ∨ σ = -1) →
      h = lam * R / (2 + ε * R) →
      u = R - h → a = u - h → b^2 = 4*u*h →
      2/R = 1 + ε*(Real.log u + 1-C) →
      let A := endpointPoint a b σ
      let B₀ := endpointFactor b σ
      let H := endpointH (2*(A-(a:ℂ))) B₀ (fun ξ => phaseM u h R ε (A+ξ))
      let κ := (σ:ℂ)*(Real.pi:ℂ)*Complex.I
      let L := chartL H κ
      L 0 = 0 ∧ dmin ≤ ‖deriv L 0‖ ∧
      ∀ z ∈ closedBall (0:ℂ) r,
        AnalyticAt ℂ L z ∧ 0 < (chartQ H z).re ∧
        ‖deriv (deriv L) z‖ ≤ K ∧
        ‖deriv L z-deriv L 0‖ ≤ (1/9)*‖deriv L 0‖ := by
  let umin := endpointUMin C
  let bmin := endpointBMin C E
  let Rmin := endpointRMin C
  let Rmax := endpointRMax C
  let d := min umin bmin / 2
  let rH := d/2
  let KM := (2/Rmin+E)/(d/2)
  let KH := (1+3*Rmax)*KM
  let c₀ := Real.sqrt bmin * bmin / Rmax^3
  let rL := min (rH/2) (c₀/(2*(1+(3/2)*(KH/(rH/4)))))
  let KL := rL * max 1 ((3/2)*KH)
  let B := 2*KL/(rL/4)^2
  let dmin := endpointChartLower bmin Rmax
  let r := min (rL/2) (dmin/(9*B))
  have hu₀ : 0 < umin := endpointUMin_pos C
  have hb₀ : 0 < bmin := endpointBMin_pos hE
  have hR₀ : 0 < Rmin := endpointRMin_pos C
  have hRM : 0 < Rmax := endpointRMax_pos C
  have hd : 0 < d := div_pos (lt_min hu₀ hb₀) (by norm_num)
  have hrH : 0 < rH := by dsimp [rH]; positivity
  have hKM : 0 < KM := by dsimp [KM]; positivity
  have hKH : 0 < KH := by dsimp [KH]; positivity
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hrL : 0 < rL := by dsimp [rL]; positivity
  have hKL : 0 < KL := by
    unfold KL
    exact mul_pos hrL (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  have hB : 0 < B := by dsimp [B]; positivity
  have hdmin : 0 < dmin := lt_min (by norm_num) (sq_pos_of_pos hc₀)
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, hr, dmin, hdmin, B, hB, ?_⟩
  intro a b u h R lam ε σ ha hb hu hR he heE hlam hlM hσ hs hsum hab hb₂ hg A B₀ H κ L
  obtain ⟨hrlo, hrhi, hulo, _, hhlo, _, hblo, _⟩ :=
    endpointSaddle_box hR hu hb he heE hlam hlM hs hsum hb₂ hg
  have hh : 0 ≤ h := (endpointHMin_pos hE).le.trans hhlo
  have hbb : 0 < b := hb₀.trans_le hblo
  have hgeom : a^2+b^2 = R^2 := by
    rw [hab, hb₂, show R=u+h by linarith]
    ring
  have hdl : 2*d ≤ u := by
    dsimp [d]
    linarith [(min_le_left umin bmin).trans hulo]
  have hAabs : |A.im| = b := by
    rcases hσ with hs | hs <;> simp [A, endpointPoint, hs, abs_of_nonneg hb]
  have hdb : 2*d ≤ |A.im| := by
    rw [hAabs]
    dsimp [d]
    linarith [(min_le_right umin bmin).trans hblo]
  obtain ⟨hMa, hMb⟩ := endpointPhaseMultiplier_uniformDisk hu hh hR he hd
    (show 0 ≤ A.re from ha) hdl hdb
  have hMbound (z : ℂ) (hz : z ∈ ball (0:ℂ) rH) : ‖phaseM u h R ε (A+z)‖ ≤ KM := by
    refine (hMb z hz).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact add_le_add (div_le_div_of_nonneg_left (by norm_num) hR₀ hrlo) heE
  let e := 2*(A-(a:ℂ))
  have heC : e = (2 * σ*b:ℝ)*Complex.I := by
    apply Complex.ext
    · simp [e,A,endpointPoint,Complex.mul_re]
    · simp [e,A,endpointPoint,Complex.mul_im]; ring
  have heN : ‖e‖ = 2*b := by
    rw [heC, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
    rcases hσ with hs | hs <;>
      simp [hs, abs_of_nonneg hb]
  have hBs : B₀^2 = e := by
    rcases hσ with hs | hs <;>
      apply Complex.ext <;> simp [heC,B₀,endpointFactor,hs,pow_two,Complex.mul_re,Complex.mul_im] <;>
      nlinarith only [Real.sq_sqrt hb]
  have hbR : b ≤ Rmax := (sq_le_sq₀ hb hR.le).mp (by nlinarith only [sq_nonneg a,hgeom]) |>.trans hrhi
  have hrHb : rH ≤ b := by
    dsimp [rH]
    linarith [abs_nonneg A.im]
  obtain ⟨hra, hrb⟩ := endpointRoot_disk hbb hbR hrHb heN hBs
  have hHa : AnalyticOnNhd ℂ H (ball 0 rH) := fun z hz => (hra z hz).mul (hMa z hz)
  have hHb (z : ℂ) (hz : z ∈ ball (0:ℂ) rH) : ‖H z‖ ≤ KH := by
    change ‖rootFactor e B₀ z * phaseM u h R ε (A+z)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hrb z hz) (hMbound z hz) (norm_nonneg _) (by positivity)
  have hκ : Complex.exp (-κ) = -1 := by
    rcases hσ with hs | hs <;>
      simp [κ,hs,Complex.exp_neg_pi_mul_I, Complex.exp_pi_mul_I]
  obtain ⟨_, hLder, hH0⟩ := endpointPhysicalChart_deriv_lower ha hb₀ hblo hu hh hR hrhi he hσ hgeom
  obtain ⟨_, hLa, hQa, hLb⟩ := endpointChartL_disk hrH hKH.le hc₀ hHa hHb hH0 hκ
  have hL₂ (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (rL/2)) :
      ‖deriv (deriv L) z‖ ≤ B := by
    simpa [B, iteratedDeriv_succ, iteratedDeriv_one] using
      endpointCauchyEstimate hrL hLa hLb 2 hz
  have hrsub : closedBall (0:ℂ) r ⊆ closedBall 0 (rL/2) :=
    closedBall_subset_closedBall (min_le_left _ _)
  have houter : closedBall (0:ℂ) (rL/2) ⊆ ball 0 rL := closedBall_subset_ball (by linarith)
  refine ⟨by simp [L,chartL], hLder, fun z hz => ⟨hLa z (houter (hrsub hz)),
    hQa z (houter (hrsub hz)), hL₂ z (hrsub hz), ?_⟩⟩
  have hchange :=
    (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => ((hLa.deriv z (houter (hrsub hz))).differentiableAt.hasDerivAt).hasDerivWithinAt)
      (fun z hz => hL₂ z (hrsub hz)) (mem_closedBall_self hr.le) hz
  have hstep : B*‖z‖ ≤ dmin/9 := by
    have H' : ‖z‖ ≤ r := by simpa [mem_closedBall_iff_norm] using hz
    have H'' := (le_div_iff₀ (show 0 < 9*B by positivity)).mp
      (H'.trans (min_le_right (rL/2) (dmin/(9*B))))
    nlinarith only [H'']
  exact (by simpa using hchange : ‖deriv L z-deriv L 0‖ ≤ B*‖z‖).trans
    (hstep.trans (by linarith only [hLder]))

end Nuttall.DeficitI
