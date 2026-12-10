import Nuttall.DeficitIRightStripPhase
import Nuttall.DeficitIEndpointChartUniformInput
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Signed exterior vertical rays for the physical phase (§6, (3))

The lower physical ray is not obtained by evaluating the upper
principal branch on the negative real radicand. The sign of its
vertical square root is kept explicitly. The decay constant is
uniform over the actual compact saddle box.
-/

noncomputable section

open Set Metric Complex Filter MeasureTheory
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.EndpointLogDifference
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LocalGDerivative
open scoped Interval Topology

namespace Nuttall.DeficitI

/-- Uniform real contribution from the first short portion of the
actual integral defining M. This also covers a=0, where a trivial
lower bound on the rational term would give zero. -/
theorem exteriorPhaseM_re_lower
    {a y u h R ε u₀ U : ℝ} {w : ℂ}
    (hu₀ : 0 < u₀) (hu : u₀ ≤ u) (hh : 0 ≤ h) (hR : 0 < R)
    (he : 0 ≤ ε) (ha : 0 ≤ a) (hy : 0 < y)
    (hwre : w.re = a) (hwim : |w.im| = y) (hU : u+h+a ≤ U) :
    ε*u₀/(4*(U^2+1)*(1+y)) ≤ (phaseM u h R ε w).re := by
  let D := phaseDenom u h w
  let s₀ := 1/(2*(1+y))
  let c := u₀/(2*(U^2+1))
  have hs₀ : 0 < s₀ := by unfold s₀; positivity
  have hs₁ : s₀ ≤ 1/2 := by
    unfold s₀
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hc : 0 ≤ c := by unfold c; positivity
  have hu' := hu₀.trans_le hu
  have hU₀ : 0 ≤ U := by linarith
  have hDr (s : ℝ) : (D s).re = (1-s)*(u+h*s)+s*a := by
    simp [D,phaseDenom,Complex.mul_re,hwre]
  have hDi (s : ℝ) : (D s).im = s*w.im := by simp [D,phaseDenom,Complex.mul_im]
  have hDr₀ (s : ℝ) (hs : s ∈ Icc 0 1) : 0 ≤ (D s).re := by
    rw [hDr]
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr hs.2) (add_nonneg hu'.le (mul_nonneg hh hs.1)))
      (mul_nonneg hs.1 ha)
  have hD₀ (s : ℝ) (hs : s ∈ Icc 0 1) : D s ≠ 0 := by
    intro heq
    have H := hDi s
    rw [heq,Complex.zero_im] at H
    have him : w.im ≠ 0 := abs_pos.mp (hwim.symm ▸ hy)
    have hS : s = 0 := (mul_eq_zero.mp H.symm).resolve_right him
    have H' := hDr s
    rw [heq,Complex.zero_re,hS] at H'
    simp at H'
    linarith
  let F (s : ℝ) := ((D s)⁻¹).re
  have hF₀ (s : ℝ) (hs : s ∈ Icc 0 1) : 0 ≤ F s := by
    unfold F
    rw [Complex.inv_re]
    exact div_nonneg (hDr₀ s hs) (Complex.normSq_nonneg _)
  have hFlo (s : ℝ) (hs : s ∈ Icc 0 s₀) : c ≤ F s := by
    have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1,by linarith [hs.2]⟩
    have hlo : u₀/2 ≤ (D s).re := by
      rw [hDr]
      calc
        u₀/2 ≤ u/2 := by linarith
        _ ≤ (1-s)*u := by
          have H := mul_nonneg hu'.le (show 0 ≤ 1/2-s by linarith [hs.2])
          nlinarith only [H]
        _ ≤ _ := by
          exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hh hs.1))
            (sub_nonneg.mpr hs'.2)).trans (le_add_of_nonneg_right (mul_nonneg hs.1 ha))
    have hup : (D s).re ≤ U := by
      rw [hDr]
      have h₁ := mul_le_of_le_one_right (add_nonneg hu'.le (mul_nonneg hh hs.1))
        (show 1-s ≤ 1 by linarith [hs.1])
      have h₂ := mul_le_of_le_one_left hh hs'.2
      have h₃ := mul_le_of_le_one_left ha hs'.2
      linarith only [h₁,h₂,h₃,hU]
    have hi : |(D s).im| ≤ 1 := by
      rw [hDi,abs_mul,abs_of_nonneg hs.1,hwim]
      have H := (le_div_iff₀ (show 0 < 2*(1+y) by positivity)).mp hs.2
      nlinarith only [H,hs.1]
    have hN : Complex.normSq (D s) ≤ U^2+1 := by
      rw [Complex.normSq_apply]
      have Hr := (sq_le_sq₀ (hDr₀ s hs') hU₀).mpr hup
      have Hi := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mpr hi
      rw [sq_abs] at Hi
      nlinarith only [Hr,Hi]
    unfold F c
    rw [Complex.inv_re,← div_div]
    exact div_le_div₀ ((hDr₀ s hs')) hlo (Complex.normSq_pos.mpr (hD₀ s hs')) hN
  have hcont : ContinuousOn D (Icc 0 1) := by unfold D phaseDenom; fun_prop
  have hi : IntervalIntegrable (fun s => (D s)⁻¹) volume 0 1 :=
    (hcont.inv₀ hD₀).intervalIntegrable_of_Icc (by norm_num)
  have hFc : ContinuousOn F (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn ((hcont.inv₀ hD₀))
  have hFi : IntervalIntegrable F volume 0 1 := hFc.intervalIntegrable_of_Icc (by norm_num : (0:ℝ) ≤ 1)
  have hIs : Icc (0:ℝ) s₀ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by linarith)
  have hpart : s₀*c ≤ ∫ s in (0:ℝ)..s₀, F s := by
    have H := intervalIntegral.integral_mono_on (μ := volume) hs₀.le
      (continuous_const.intervalIntegrable (0:ℝ) s₀)
      ((hFc.mono hIs).intervalIntegrable_of_Icc hs₀.le) hFlo
    simpa [intervalIntegral.integral_const,smul_eq_mul] using H
  have hwhole : s₀*c ≤ ∫ s in (0:ℝ)..1, F s := by
    apply hpart.trans (intervalIntegral.integral_mono_interval le_rfl hs₀.le (by linarith) ?_ hFi)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hS
    exact hF₀ s (Ioc_subset_Icc_self hS)
  let J := ∫ s in (0:ℝ)..1, (D s)⁻¹
  have hJ : J.re = ∫ s in (0:ℝ)..1, F s := by
    simpa only [J,F,Complex.reCLM_apply] using (Complex.reCLM.intervalIntegral_comp_comm hi).symm
  have hwr : 0 ≤ w⁻¹.re := by
    rw [Complex.inv_re,hwre]
    exact div_nonneg ha (Complex.normSq_nonneg _)
  change _ ≤ (((2/R:ℝ):ℂ)*w⁻¹+(ε:ℂ)*J).re
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have H := mul_le_mul_of_nonneg_left hwhole he
  rw [← hJ] at H
  have h₀ := mul_nonneg (by positivity : 0 ≤ 2/R) hwr
  have heq : ε*u₀/(4*(U^2+1)*(1+y)) = ε*(s₀*c) := by
    unfold s₀ c
    field_simp [show 1+y ≠ 0 by positivity, show U^2+1 ≠ 0 by positivity]; ring
  rw [heq]
  linarith only [H,h₀]

/-- Exterior ray at outward distance t from the physical endpoint. -/
def exteriorPhaseRayPoint (a b σ t : ℝ) : ℂ :=
  (a:ℂ)+((σ*(b+t):ℝ):ℂ)*I

/-- The continued right-side root on a neighborhood of the selected
exterior ray, completed by zero at the tip. -/
def exteriorPhaseRoot (a b σ : ℝ) (w : ℂ) : ℂ :=
  ((σ:ℂ)*I)*(-radicand a b w)^((1/2:ℝ):ℂ)

def exteriorPhysicalPhase (a b u h R lam ε σ : ℝ) (w : ℂ) : ℂ :=
  phaseWithRoot a u h R lam ε w (exteriorPhaseRoot a b σ w)

private theorem exterior_sign_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ*σ = 1 := by
  rcases hσ with hs | hs <;> rw [hs] <;> norm_num

private theorem exterior_ray_im {a b σ t : ℝ} :
    (exteriorPhaseRayPoint a b σ t).im = σ*(b+t) := by
  simp [exteriorPhaseRayPoint,Complex.mul_im]

private theorem exterior_ray_re {a b σ t : ℝ} :
    (exteriorPhaseRayPoint a b σ t).re = a := by
  simp [exteriorPhaseRayPoint,Complex.mul_re]

private theorem exterior_ray_radicand {a b σ t : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    -radicand a b (exteriorPhaseRayPoint a b σ t) = ((t*(2*b+t):ℝ):ℂ) := by
  have H : ((σ:ℂ))^2 = 1 := by
    have H' := exterior_sign_sq hσ
    rw [← pow_two] at H'
    exact_mod_cast H'
  unfold exteriorPhaseRayPoint radicand
  push_cast
  linear_combination -(I^2)*((b:ℂ)+(t:ℂ))^2*(H) -
    ((b:ℂ)+(t:ℂ))^2*Complex.I_sq

theorem exteriorPhaseRoot_sq {a b σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (w : ℂ) :
    exteriorPhaseRoot a b σ w ^ 2 = radicand a b w := by
  unfold exteriorPhaseRoot
  have hp : (((σ:ℂ)*I))^2 = -1 := by
    rcases hσ with hs | hs <;> simp [hs,Complex.I_sq,neg_mul]
  rw [mul_pow,hp]
  by_cases hz : radicand a b w = 0
  · rw [hz,neg_zero,Complex.zero_cpow (by norm_num)]
    norm_num
  · rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hz),pow_two,← Complex.exp_add]
    rw [show Complex.log (-radicand a b w)*((1/2:ℝ):ℂ)+
          Complex.log (-radicand a b w)*((1/2:ℝ):ℂ) = Complex.log (-radicand a b w)
        by push_cast; ring,Complex.exp_log (neg_ne_zero.mpr hz)]
    ring

/-- Signed value at points of the vertical line. The lower root is
negative imaginary, including the convention of the limiting cut. -/
theorem exteriorPhaseRoot_ray {a b σ t : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hb : 0 < b) (ht : 0 ≤ t) :
    exteriorPhaseRoot a b σ (exteriorPhaseRayPoint a b σ t) =
       ((σ:ℂ)*I)*((Real.sqrt (t*(2*b+t))):ℂ) := by
  unfold exteriorPhaseRoot
  rw [exterior_ray_radicand hσ, ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]

private theorem exterior_log_neg {z : ℂ} {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (h : 0 < σ*z.im) :
    Complex.log (-z) = Complex.log z - ((σ*Real.pi:ℝ):ℂ)*I := by
  apply Complex.ext
  · simp [Complex.log_re,Complex.mul_re,Complex.sub_re]
  · have H : (-z).arg = z.arg-σ*Real.pi := by
      rcases hσ with hs | hs
      · rw [hs,one_mul] at h ⊢
        exact Complex.arg_neg_eq_arg_sub_pi_of_im_pos h
      · rw [hs] at h ⊢
        rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (by linarith)]
        ring
    simpa [Complex.log_im,Complex.mul_im,Complex.sub_im] using H

/-- On the true right side the exterior root equals the existing
principal branch. This verifies which analytic continuation is used. -/
theorem exteriorPhaseRoot_eq_right {a b σ : ℝ} {w : ℂ}
    (hσ : σ = 1 ∨ σ = -1) (hx : a < w.re) (hy : 0 < σ*w.im) :
    exteriorPhaseRoot a b σ w = stripRoot a b w := by
  let z := radicand a b w
  have hi : z.im = 2*(w.re-a)*w.im := by
    unfold z radicand
    simp [pow_two,Complex.mul_im,Complex.add_im,Complex.sub_re,Complex.sub_im]
    ring
  have hsg : 0 < σ*z.im := by
    rw [hi]
    have H := mul_pos (sub_pos.mpr hx) hy
    nlinarith only [H]
  have hz : z ≠ 0 := by intro H; rw [H,Complex.zero_im,mul_zero] at hsg; linarith
  have hrot : Complex.exp (-((σ*Real.pi:ℝ):ℂ)*I/2) = -((σ:ℂ)*I) := by
    rcases hσ with hs | hs
    · rw [hs]
      rw [show -(((1:ℝ)*Real.pi:ℝ):ℂ)*I/2 = -(Real.pi:ℂ)/2*I by push_cast; ring]
      simpa only [Complex.ofReal_one,one_mul] using Complex.exp_neg_pi_div_two_mul_I
    · rw [hs]
      rw [show -(((-1:ℝ)*Real.pi:ℝ):ℂ)*I/2 = ((Real.pi:ℂ)/2)*I by push_cast; ring]
      simp
  have hsI : ((σ:ℂ)*I)*(-((σ:ℂ)*I)) = 1 := by
    rcases hσ with hs | hs <;> simp [hs,← pow_two,Complex.I_sq,neg_mul,mul_neg]
  change ((σ:ℂ)*I)*(-z)^((1/2:ℝ):ℂ) = Complex.exp (Complex.log z/2)
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hz),exterior_log_neg hσ hsg]
  rw [show (Complex.log z-((σ*Real.pi:ℝ):ℂ)*I)*((1/2:ℝ):ℂ) =
    Complex.log z/2+(-((σ*Real.pi:ℝ):ℂ)*I/2) by push_cast; ring,
    Complex.exp_add,hrot]
  calc
    _ = (((σ:ℂ)*I)*(-((σ:ℂ)*I)))*Complex.exp (Complex.log z/2) := by ring
    _ = _ := by rw [hsI,one_mul]

private theorem exterior_sheet_products {a b u h : ℝ} {w T : ℂ}
    (hu : 0 < u) (ha : a = u-h) (hb₂ : b^2 = 4*u*h) (hT : T^2 = radicand a b w) :
    let p := rootSheet a u w T
    let q := rootSheet a u w (-T)
    (u:ℂ)*(p+q) = (u:ℂ)-(h:ℂ)-w ∧
    (u:ℂ)*(p*q) = -(h:ℂ) ∧ (u:ℂ)*(p-q) = T := by
  intro p q
  have hu₀ : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have haC : (a:ℂ) = (u:ℂ)-(h:ℂ) := by exact_mod_cast ha
  have hbC : (b:ℂ)^2 = 4*(u:ℂ)*(h:ℂ) := by exact_mod_cast hb₂
  change T^2 = (w-(a:ℂ))^2+(b:ℂ)^2 at hT
  dsimp only [p,q,rootSheet]
  refine ⟨?_,?_,?_⟩
  · rw [haC]
    field_simp [hu₀]; ring
  · field_simp [hu₀]
    rw [hbC] at hT
    linear_combination -(hT)
  · field_simp [hu₀]; ring

private theorem exterior_root_sheets_clearance
    {a b u σ t : ℝ} (hu : 0 < u) (hb : 0 < b) (ht : 0 ≤ t) (hσ : σ = 1 ∨ σ = -1) :
    let w := exteriorPhaseRayPoint a b σ t
    let T := exteriorPhaseRoot a b σ w
    let p := rootSheet a u w T
    let q := rootSheet a u w (-T)
    p.re = 0 ∧ q.re = 0 ∧ p.im ≠ 0 ∧ q.im ≠ 0 ∧ 0 < -σ*q.im := by
  intro w T p q
  have hTeq : T = ((σ:ℂ)*I)*((Real.sqrt (t*(2*b+t))):ℂ) := exteriorPhaseRoot_ray hσ hb ht
  have hTre : T.re = 0 := by rw [hTeq]; simp [Complex.mul_re,Complex.mul_im]
  have hTim : T.im = σ*Real.sqrt (t*(2*b+t)) := by rw [hTeq]; simp [Complex.mul_re,Complex.mul_im]
  have hWr : w.re = a := exterior_ray_re
  have hWi : w.im = σ*(b+t) := exterior_ray_im
  have hPr : p.re = 0 := by
    unfold p rootSheet
    rw [show 2*(u:ℂ)=((2*u:ℝ):ℂ) by push_cast; ring,Complex.div_ofReal_re]
    simp [Complex.sub_re,Complex.add_re,hWr,hTre]
  have hQr : q.re = 0 := by
    unfold q rootSheet
    rw [show 2*(u:ℂ)=((2*u:ℝ):ℂ) by push_cast; ring,Complex.div_ofReal_re]
    simp [Complex.sub_re,Complex.add_re,hWr,hTre]
  have hwi : w.im ≠ 0 := by
    rw [show w.im = σ*(b+t) from exterior_ray_im]
    rcases hσ with hs | hs <;> rw [hs] <;> intro H <;> linarith
  have hT := exteriorPhaseRoot_sq (a := a) (b := b) hσ w
  refine ⟨hPr,hQr,rootSheet_im_ne_zero hu hb hwi hT,
    rootSheet_im_ne_zero hu hb hwi (by rw [neg_sq,hT]),?_⟩
  have heq : q.im = (-σ*(b+t)-σ*Real.sqrt (t*(2*b+t)))/(2*u) := by
    unfold q rootSheet
    rw [show 2*(u:ℂ)=((2*u:ℝ):ℂ) by push_cast; ring,Complex.div_ofReal_im]
    simp [Complex.add_im,Complex.sub_im,hWi,hTim]
    ring
  rw [heq, ← mul_div_assoc]
  apply div_pos _ (by positivity)
  have heq : -σ * (-σ*(b+t)-σ*Real.sqrt (t*(2*b+t))) =
      σ*σ*(b+t+Real.sqrt (t*(2*b+t))) := by ring
  rw [heq,exterior_sign_sq hσ,one_mul]
  positivity

/-- Explicit period normalization compared with the oriented strip
definition using log(-q). The difference is purely imaginary; the
physical exterior phase itself is normalized to zero at the tip. -/
theorem exteriorPhysicalPhase_eq_oriented_sub_period
    {a b u h R lam ε σ t : ℝ}
    (hu : 0 < u) (hb : 0 < b) (ht : 0 ≤ t) (hσ : σ = 1 ∨ σ = -1) :
    let w := exteriorPhaseRayPoint a b σ t
    let T := exteriorPhaseRoot a b σ w
    let p := rootSheet a u w T
    let q := rootSheet a u w (-T)
    exteriorPhysicalPhase a b u h R lam ε σ w =
      RightStripPhase.orientedG u h R lam ε 1 w p -
      RightStripPhase.orientedG u h R lam ε (-1) w q -
      ((lam*σ*Real.pi:ℝ):ℂ)*I := by
  intro w T p q
  have hclear := exterior_root_sheets_clearance (a := a) hu hb ht hσ
  have hn : -σ = 1 ∨ -σ = -1 := by rcases hσ with hs | hs <;> simp [hs]
  have hl := exterior_log_neg (z := q) hn hclear.2.2.2.2
  change localG u h R lam ε w p-localG u h R lam ε w q = _
  unfold RightStripPhase.orientedG localG
  simp only [one_mul,neg_mul]
  rw [hl]
  push_cast
  ring

private theorem exteriorRoot_continuousAt {a b σ : ℝ} {w : ℂ}
    (hRe : 0 ≤ (-radicand a b w).re) : ContinuousAt (exteriorPhaseRoot a b σ) w := by
  have H := Complex.continuousAt_cpow_const_of_re_pos (w:=((1/2:ℝ):ℂ))
    (Or.inl hRe) (by norm_num)
  have hc : ContinuousAt (fun z => -radicand a b z) w := by unfold radicand; fun_prop
  exact continuousAt_const.mul (H.comp (f := fun z => -radicand a b z) hc)

private theorem exteriorRoot_differentiableAt {a b σ : ℝ} {w : ℂ}
    (hRe : 0 < (-radicand a b w).re) : DifferentiableAt ℂ (exteriorPhaseRoot a b σ) w := by
  let d (z : ℂ) := -radicand a b z
  have hd : DifferentiableAt ℂ d w := by unfold d radicand; fun_prop
  have hs : d w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hRe)
  have h := (hd.clog hs).mul_const (((1/2:ℝ):ℂ))
  apply h.cexp.const_mul ((σ:ℂ)*I) |>.congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually_ne (Complex.slitPlane_ne_zero hs)] with z hz
  change ((σ:ℂ)*I)*(d z)^((1/2:ℝ):ℂ) = _
  rw [Complex.cpow_def_of_ne_zero hz]

private theorem exteriorLocalG_continuousAt
    {u h R lam ε : ℝ} {p : ℂ → ℂ} {w : ℂ}
    (hp : ContinuousAt p w) (hS : p w ∈ Complex.slitPlane)
    (hS₁ : 1-p w ∈ Complex.slitPlane) :
    ContinuousAt (fun z => localG u h R lam ε z (p z)) w := by
  have hl := (continuousAt_clog hS).comp hp
  have hl₁ := (continuousAt_clog hS₁).comp (f := fun z => 1-p z)
    (continuousAt_const.sub hp)
  unfold localG
  fun_prop

theorem exteriorPhysicalPhase_continuousAt_ray {a b u h R lam ε σ t : ℝ}
    (hu : 0 < u) (hb : 0 < b) (ht : 0 ≤ t) (hσ : σ = 1 ∨ σ = -1) :
    ContinuousAt (exteriorPhysicalPhase a b u h R lam ε σ)
      (exteriorPhaseRayPoint a b σ t) := by
  let w := exteriorPhaseRayPoint a b σ t
  let T := exteriorPhaseRoot a b σ
  let p (z : ℂ) := rootSheet a u z (T z)
  let q (z : ℂ) := rootSheet a u z (-T z)
  have hRe : 0 ≤ (-radicand a b w).re := by
    change 0 ≤ (-radicand a b (exteriorPhaseRayPoint a b σ t)).re
    rw [exterior_ray_radicand hσ,Complex.ofReal_re]
    positivity
  have hT := exteriorRoot_continuousAt (σ := σ) hRe
  have hp : ContinuousAt p w := by unfold p rootSheet; fun_prop
  have hq : ContinuousAt q w := by unfold q rootSheet; fun_prop
  obtain ⟨hPr,hQr,hPi,hQi,_⟩ := exterior_root_sheets_clearance (a := a) hu hb ht hσ
  exact (exteriorLocalG_continuousAt (u := u) (h := h) (R := R) (lam := lam) (ε := ε)
    hp (Complex.mem_slitPlane_iff.mpr (Or.inr hPi)) (Complex.mem_slitPlane_iff.mpr (Or.inl (by
      rw [Complex.sub_re,Complex.one_re,hPr]; norm_num)))).sub
    (exteriorLocalG_continuousAt hq (Complex.mem_slitPlane_iff.mpr (Or.inr hQi))
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.sub_re,Complex.one_re,hQr]; norm_num))))

theorem exteriorPhysicalPhase_tip_zero {a b u h R lam ε σ : ℝ}
    (hb : 0 < b) (hσ : σ = 1 ∨ σ = -1) :
    exteriorPhysicalPhase a b u h R lam ε σ (exteriorPhaseRayPoint a b σ 0) = 0 := by
  unfold exteriorPhysicalPhase
  rw [exteriorPhaseRoot_ray hσ hb le_rfl]
  simp [phaseWithRoot]

/-- The actual complex derivative, with the correct upper/lower root.
No logarithm is differentiated at the branch tip itself. -/
theorem exteriorPhysicalPhase_hasDerivAt_ray
    {a b u h R lam ε σ t : ℝ}
    (hu : 0 < u) (hb : 0 < b) (ht : 0 < t) (hσ : σ = 1 ∨ σ = -1)
    (hR : 0 < R) (ha : a = u-h) (hb₂ : b^2 = 4*u*h) (hs : R = u+h)
    (hl : lam = h*(2/R+ε)) :
    let w := exteriorPhaseRayPoint a b σ t
    let T := exteriorPhaseRoot a b σ w
    HasDerivAt (exteriorPhysicalPhase a b u h R lam ε σ) (T*phaseM u h R ε w) w := by
  intro w T
  let R₀ := exteriorPhaseRoot a b σ
  let p (z : ℂ) := rootSheet a u z (R₀ z)
  let q (z : ℂ) := rootSheet a u z (-R₀ z)
  have hRe : 0 < (-radicand a b w).re := by
    change 0 < (-radicand a b (exteriorPhaseRayPoint a b σ t)).re
    rw [exterior_ray_radicand hσ,Complex.ofReal_re]
    positivity
  have hT := exteriorRoot_differentiableAt (σ := σ) hRe
  have hp : DifferentiableAt ℂ p w := by unfold p rootSheet R₀; fun_prop
  have hq : DifferentiableAt ℂ q w := by unfold q rootSheet R₀; fun_prop
  obtain ⟨hPr,hQr,hPi,hQi,_⟩ := exterior_root_sheets_clearance (a := a) hu hb ht.le hσ
  have hpS : p w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hPi)
  have hqS : q w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hQi)
  have hp₁S : 1-p w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by
    rw [Complex.sub_re,Complex.one_re,hPr]; norm_num))
  have hq₁S : 1-q w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by
    rw [Complex.sub_re,Complex.one_re,hQr]; norm_num))
  have hrel : ∀ᶠ z in 𝓝 w, z = sheetMap u h (p z) ∧ z = sheetMap u h (q z) := by
    filter_upwards [hp.continuousAt.eventually_ne (Complex.slitPlane_ne_zero hpS),
      hq.continuousAt.eventually_ne (Complex.slitPlane_ne_zero hqS)] with z hp₀ hq₀
    obtain ⟨hS,hP,_⟩ := exterior_sheet_products hu ha hb₂ (exteriorPhaseRoot_sq hσ z)
    exact sheet_relation_of_products hp₀ hq₀ (phaseDenom_product hS hP)
  obtain ⟨hS,hP,hF⟩ := exterior_sheet_products hu ha hb₂ (exteriorPhaseRoot_sq hσ w)
  obtain ⟨hrat,hlog⟩ := sheet_log_difference hu
    (show (p w).re ≤ 1/2 by rw [hPr]; norm_num)
    (show (q w).re ≤ 1/2 by rw [hQr]; norm_num) hS hP hF
  have HP := localG_hasDerivAt_of_sheet hR hs hl (hasDerivAt_id' w)
    hp.hasDerivAt hpS hp₁S (hrel.mono fun _ H => H.1)
  have HQ := localG_hasDerivAt_of_sheet hR hs hl (hasDerivAt_id' w)
    hq.hasDerivAt hqS hq₁S (hrel.mono fun _ H => H.2)
  have H := HP.sub HQ
  simp only [one_mul] at H
  rw [sheetRate_difference hrat hlog] at H
  exact H

theorem exteriorPhysicalPhase_real_ray_deriv
    {a b u h R lam ε σ t : ℝ}
    (hu : 0 < u) (hb : 0 < b) (ht : 0 < t) (hσ : σ = 1 ∨ σ = -1)
    (hR : 0 < R) (ha : a = u-h) (hb₂ : b^2 = 4*u*h) (hs : R = u+h)
    (hl : lam = h*(2/R+ε)) :
    HasDerivAt
      (fun x : ℝ => (exteriorPhysicalPhase a b u h R lam ε σ (exteriorPhaseRayPoint a b σ x)).re)
      (-(Real.sqrt (t*(2*b+t)))*(phaseM u h R ε (exteriorPhaseRayPoint a b σ t)).re) t := by
  let W (z : ℂ) := (a:ℂ)+((σ:ℂ)*((b:ℂ)+z))*I
  have hW (z : ℝ) : W (z:ℂ) = exteriorPhaseRayPoint a b σ z := by
    unfold W exteriorPhaseRayPoint
    push_cast
    rfl
  have hd : HasDerivAt W ((σ:ℂ)*I) (t:ℂ) := by
    simpa [W] using ((((hasDerivAt_id' (t:ℂ)).const_add (b:ℂ)).const_mul (σ:ℂ)).mul_const I).const_add (a:ℂ)
  have H := exteriorPhysicalPhase_hasDerivAt_ray hu hb ht hσ hR ha hb₂ hs hl
  have H' := H.comp_of_eq (t:ℂ) hd (hW t).symm
  have H'' := H'.real_of_complex
  change HasDerivAt (fun x : ℝ => (exteriorPhysicalPhase a b u h R lam ε σ (W (x:ℂ))).re)
    ((exteriorPhaseRoot a b σ (exteriorPhaseRayPoint a b σ t)*
      phaseM u h R ε (exteriorPhaseRayPoint a b σ t)*((σ:ℂ)*I)).re) t at H''
  rw [exteriorPhaseRoot_ray hσ hb ht.le] at H''
  have hsI : ((σ:ℂ)*I)^2 = -1 := by
    rcases hσ with hr | hr <;> simp [hr,Complex.I_sq,neg_mul]
  let w := exteriorPhaseRayPoint a b σ t
  let S := Real.sqrt (t*(2*b+t))
  have hprod : (((σ:ℂ)*I)*(S:ℂ))*phaseM u h R ε w*((σ:ℂ)*I) =
      -(S:ℂ)*phaseM u h R ε w := by
    calc
      _ = ((σ:ℂ)*I)^2*(S:ℂ)*phaseM u h R ε w := by ring
      _ = _ := by rw [hsI]; ring
  change HasDerivAt _ ((((σ:ℂ)*I)*(S:ℂ))*phaseM u h R ε w*((σ:ℂ)*I)).re t at H''
  rw [hprod] at H''
  have HH : HasDerivAt
      (fun x : ℝ => (exteriorPhysicalPhase a b u h R lam ε σ (exteriorPhaseRayPoint a b σ x)).re)
      ((-(S:ℂ))*phaseM u h R ε w).re t :=
    H''.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp only [hW])
  simpa only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,neg_zero,
    zero_mul,sub_zero] using HH

private theorem exteriorRay_sqrt_lower
    {b b₀ B t : ℝ} (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hB : b ≤ B) (ht : 0 ≤ t) :
    (min 1 (Real.sqrt (2*b₀))/(B+2))*min (Real.sqrt t) 1 ≤
      Real.sqrt (t*(2*b+t))/(1+b+t) := by
  let c := min 1 (Real.sqrt (2*b₀))
  have hb' := hb₀.trans_le hb
  have hB' := hb'.trans_le hB
  have hc : 0 ≤ c := le_min (by norm_num) (Real.sqrt_nonneg _)
  have hc₁ : c ≤ 1 := min_le_left _ _
  have hc₂ : c ≤ Real.sqrt (2*b₀) := min_le_right _ _
  have hden : 0 < 1+b+t := by positivity
  have hsqrt : 0 ≤ Real.sqrt t := Real.sqrt_nonneg _
  by_cases h : t ≤ 1
  · have hs : Real.sqrt t ≤ 1 := by simpa using Real.sqrt_le_sqrt h
    rw [min_eq_left hs,div_mul_eq_mul_div]
    refine div_le_div₀ (Real.sqrt_nonneg _) ?_ hden (by linarith)
    calc
      c * Real.sqrt t ≤ Real.sqrt (2*b₀)*Real.sqrt t := mul_le_mul_of_nonneg_right hc₂ hsqrt
      _ = Real.sqrt (t*(2*b₀)) := by rw [Real.sqrt_mul ht]; ring
      _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) ht)
  · have ht₁ : 1 ≤ t := le_of_not_ge h
    have hs : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht₁
    rw [min_eq_right hs,mul_one]
    have hS : t ≤ Real.sqrt (t*(2*b+t)) :=
      Real.le_sqrt_of_sq_le (by nlinarith only [mul_nonneg hb'.le ht])
    refine (div_le_div_of_nonneg_right hc₁ (by positivity)).trans ?_
    have H : 1/(B+2) ≤ t/(1+b+t) := by
      apply (div_le_div_iff₀ (by positivity : 0 < B+2) hden).mpr
      have hh := mul_nonneg (by positivity : 0 ≤ B+1) (sub_nonneg.mpr ht₁)
      nlinarith only [hh,hB]
    exact H.trans (div_le_div_of_nonneg_right hS hden.le)

/-- Integrate the exact small/large distance profile. The derivative
hypothesis is only needed for t>0; continuity handles the tip. -/
theorem exteriorRay_integrate_rate
    {f f' : ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k) (hzero : f 0 = 0)
    (hcont : ContinuousOn f (Ici 0))
    (hD : ∀ t > 0, HasDerivAt f (f' t) t)
    (hb : ∀ t > 0, f' t ≤ -k*min (Real.sqrt t) 1) :
    ∀ t ≥ 0, f t ≤ -(2/3)*k*min (t^(3/2:ℝ)) t := by
  let Q (x : ℝ) := f x + (2/3)*k*x^(3/2:ℝ)
  have hQc : ContinuousOn Q (Icc 0 1) :=
    (hcont.mono (fun x hx => hx.1)).add
      ((Real.continuous_rpow_const (by norm_num : (0:ℝ) ≤ 3/2)).continuousOn.const_mul _)
  have hQder (x : ℝ) (hx : x ∈ interior (Icc (0:ℝ) 1)) :
      HasDerivAt Q (f' x+k*Real.sqrt x) x := by
    rw [interior_Icc] at hx
    have hder := ((hasDerivAt_id' x).rpow_const (p := (3/2:ℝ)) (Or.inr (by norm_num))).const_mul
      ((2/3)*k)
    have hder' : HasDerivAt (fun x : ℝ => (2/3)*k*x^(3/2:ℝ)) (k*Real.sqrt x) x := by
      simpa only [id_eq,one_mul,show (3/2 - 1:ℝ) = 1/2 by norm_num,
        ← Real.sqrt_eq_rpow,show ∀ z : ℝ, (2/3)*k*(3/2*z)=k*z from fun z => by ring] using hder
    exact (hD x hx.1).add hder'
  have hm : AntitoneOn Q (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hQc
      (fun x hx => (hQder x hx).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hQder x hx).deriv]
    rw [interior_Icc] at hx
    have hS : Real.sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt hx.2.le
    have H := hb x hx.1
    rw [min_eq_left hS] at H
    linarith only [H]
  have hsmall (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : f t ≤ -(2/3)*k*t^(3/2:ℝ) := by
    have hh := hm ⟨le_rfl,by norm_num⟩ ht ht.1
    have hQzero : Q 0 = 0 := by simp [Q,hzero,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
    rw [hQzero] at hh
    unfold Q at hh
    linarith only [hh]
  intro t ht
  by_cases h : t ≤ 1
  · have H : t^(3/2:ℝ) ≤ t := by
      by_cases ht₀ : t = 0
      · simp [ht₀]
      · simpa using Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne ht (Ne.symm ht₀)) h
          (by norm_num : (1:ℝ) ≤ 3/2)
    rw [min_eq_left H]
    exact hsmall t ⟨ht,h⟩
  · have h₁ : 1 ≤ t := le_of_not_ge h
    have Ht : t ≤ t^(3/2:ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num : (1:ℝ) ≤ 3/2)
    rw [min_eq_right Ht]
    have hF := hsmall 1 (by norm_num)
    rw [Real.one_rpow] at hF
    have hcont' : ContinuousOn f (Icc 1 t) := hcont.mono
      (fun x hx => (show (0:ℝ) ≤ 1 by norm_num).trans hx.1)
    have hf' : DifferentiableOn ℝ f (interior (Icc (1:ℝ) t)) := by
      intro x hx
      rw [interior_Icc] at hx
      exact (hD x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
    have hder : ∀ x ∈ interior (Icc (1:ℝ) t), deriv f x ≤ -k := by
      intro x hx
      rw [interior_Icc] at hx
      have h₀ : 0 < x := by linarith [hx.1]
      rw [(hD x h₀).deriv]
      have hS : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx.1.le
      simpa only [min_eq_right hS,mul_one] using hb x h₀
    have hdec := (convex_Icc (1:ℝ) t).image_sub_le_mul_sub_of_deriv_le
      hcont' hf' hder 1 ⟨le_rfl,h₁⟩ t ⟨h₁,le_rfl⟩ h₁
    nlinarith only [hF,hdec,mul_nonneg hk (sub_nonneg.mpr h₁)]

/-- Explicit positive constant for the entire exterior ray. -/
def exteriorRayDecayCoeff (u₀ U b₀ B : ℝ) : ℝ :=
  (2/3)*(u₀/(4*(U^2+1)))*(min 1 (Real.sqrt (2*b₀))/(B+2))

theorem exteriorRayDecayCoeff_pos {u₀ U b₀ B : ℝ}
    (hu₀ : 0 < u₀) (hb₀ : 0 < b₀) (hB : 0 ≤ B) :
    0 < exteriorRayDecayCoeff u₀ U b₀ B := by
  have H := lt_min (by norm_num : (0:ℝ) < 1) (Real.sqrt_pos_of_pos (by positivity : 0 < 2*b₀))
  unfold exteriorRayDecayCoeff
  exact mul_pos (by positivity) (div_pos H (by positivity))

/-- Manuscript equation (3), directly for the physical normalized
sheet phase on both vertical exterior rays. It is still valid at
a=0 and ε=0, without dividing by the small parameter. -/
theorem exteriorPhysicalPhase_decay
    {a b u h R lam ε σ u₀ U b₀ B t : ℝ}
    (hu₀ : 0 < u₀) (hu : u₀ ≤ u) (hh : 0 ≤ h) (hR : 0 < R)
    (he : 0 ≤ ε) (ha₀ : 0 ≤ a) (hσ : σ = 1 ∨ σ = -1)
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hB : b ≤ B) (hU : u+h+a ≤ U)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h) (hs : R = u+h)
    (hl : lam = h*(2/R+ε)) (ht : 0 ≤ t) :
    (exteriorPhysicalPhase a b u h R lam ε σ (exteriorPhaseRayPoint a b σ t)).re ≤
      -(exteriorRayDecayCoeff u₀ U b₀ B)*ε*min (t^(3/2:ℝ)) t := by
  let W := exteriorPhaseRayPoint a b σ
  let Φ := exteriorPhysicalPhase a b u h R lam ε σ
  let F (t : ℝ) := (Φ (W t)).re
  let F₁ (x : ℝ) := -(Real.sqrt (x*(2*b+x)))*(phaseM u h R ε (W x)).re
  let c₀ := u₀/(4*(U^2+1))
  let c₁ := min 1 (Real.sqrt (2*b₀))/(B+2)
  have hc₀ : 0 ≤ c₀ := by unfold c₀; positivity
  have hb' := hb₀.trans_le hb
  have hB' := hb'.trans_le hB
  have hu' := hu₀.trans_le hu
  have hc₁ : 0 ≤ c₁ := by
    unfold c₁
    exact div_nonneg (le_min (by norm_num) (Real.sqrt_nonneg _)) (by positivity)
  have hFc : ContinuousOn F (Ici 0) := by
    intro x hx
    have hc : ContinuousAt W x := by unfold W exteriorPhaseRayPoint; fun_prop
    have H := exteriorPhysicalPhase_continuousAt_ray (a := a) (h := h) (R := R)
      (lam := lam) (ε := ε) hu' hb' hx hσ
    exact (Complex.continuous_re.continuousAt.comp (H.comp (f := W) hc)).continuousWithinAt
  have hF₀ : F 0 = 0 := by
    unfold F Φ W
    rw [exteriorPhysicalPhase_tip_zero hb' hσ,Complex.zero_re]
  have hD (x : ℝ) (hx : 0 < x) : HasDerivAt F (F₁ x) x :=
    exteriorPhysicalPhase_real_ray_deriv hu' hb' hx hσ hR ha hb₂ hs hl
  have hder (x : ℝ) (hx : 0 < x) : F₁ x ≤ -(ε*(c₀*c₁))*min (Real.sqrt x) 1 := by
    have hWim : |(W x).im| = b+x := by
      change |(exteriorPhaseRayPoint a b σ x).im| = _
      rw [exterior_ray_im,abs_mul,abs_of_pos (add_pos hb' hx)]
      rcases hσ with hr | hr <;> simp [hr]
    have hM := exteriorPhaseM_re_lower hu₀ hu hh hR he ha₀ (add_pos hb' hx)
      exterior_ray_re hWim hU
    have h' : (ε*c₀)/(1+b+x) ≤ (phaseM u h R ε (W x)).re := by
      have hEq : ε*u₀/(4*(U^2+1)*(1+(b+x))) = (ε*c₀)/(1+b+x) := by
        unfold c₀
        field_simp [show 1+b+x ≠ 0 by positivity, show 1+(b+x) ≠ 0 by positivity,
          show U^2+1 ≠ 0 by positivity]; ring
      rw [hEq] at hM
      exact hM
    have hsqrt := exteriorRay_sqrt_lower hb₀ hb hB hx.le
    let S := Real.sqrt (x*(2*b+x))
    calc
      F₁ x ≤ -S*((ε*c₀)/(1+b+x)) :=
        mul_le_mul_of_nonpos_left h' (neg_nonpos.mpr (Real.sqrt_nonneg _))
      _ = -(ε*c₀)*(S/(1+b+x)) := by ring
      _ ≤ -(ε*c₀)*(c₁*min (Real.sqrt x) 1) :=
        mul_le_mul_of_nonpos_left hsqrt (neg_nonpos.mpr (mul_nonneg he hc₀))
      _ = _ := by ring
  have H := exteriorRay_integrate_rate (mul_nonneg he (mul_nonneg hc₀ hc₁)) hF₀ hFc hD hder t ht
  change F t ≤ _
  refine H.trans_eq ?_
  unfold exteriorRayDecayCoeff c₀ c₁
  ring

/-- Uniform in the exact saddle parameters of §5, including the
boundary values a=0, ε=0. Only the displayed ε factor depends on the
particular member of the parameter family. -/
theorem exteriorPhysicalPhase_decay_uniform {C E : ℝ} (hE : 0 ≤ E) :
    ∃ c > 0, ∀ {a b u h R lam ε σ t : ℝ},
      0 ≤ a → 0 ≤ b → 0 < u → 0 < R → 0 ≤ ε → ε ≤ E →
      (1/2:ℝ) ≤ lam → lam ≤ 4/3 → (σ = 1 ∨ σ = -1) →
      h = lam * R / (2 + ε * R) →
      u = R - h → a = u - h → b^2 = 4*u*h →
      2/R = 1 + ε*(Real.log u + 1-C) → 0 ≤ t →
      (exteriorPhysicalPhase a b u h R lam ε σ (exteriorPhaseRayPoint a b σ t)).re ≤
        -c*ε*min (t^(3/2:ℝ)) t := by
  let U := endpointRMax C
  let c := exteriorRayDecayCoeff (endpointUMin C) (2*U) (endpointBMin C E) U
  have hU : 0 < U := endpointRMax_pos C
  have hu₀ := endpointUMin_pos C
  have hb₀ : 0 < endpointBMin C E := endpointBMin_pos hE
  refine ⟨c,exteriorRayDecayCoeff_pos hu₀ hb₀ hU.le,?_⟩
  intro a b u h R lam ε σ t ha₀ hb hu hR he heE hl hL hσ hhS hsum ha hb₂ hsolve ht
  obtain ⟨_,hRhi,huLo,_,hhLo,_,hbLo,hbHi⟩ :=
    endpointSaddle_box hR hu hb he heE hl hL hhS hsum hb₂ hsolve
  have hh : 0 ≤ h := (endpointHMin_pos hE).le.trans hhLo
  have hs : R = u+h := by linarith
  have hl' : lam = h*(2/R+ε) := by
    have Hd := (eq_div_iff (show 2+ε*R ≠ 0 by positivity)).mp hhS
    apply mul_right_cancel₀ hR.ne'
    calc
      lam*R = h*(2+ε*R) := Hd.symm
      _ = h*(2/R+ε)*R := by field_simp [hR.ne']
  have hupp : u+h+a ≤ 2*U := by dsimp [U]; linarith
  exact exteriorPhysicalPhase_decay hu₀ huLo hh hR he ha₀ hσ hb₀ hbLo hbHi hupp ha hb₂ hs hl' ht

/-- Norm form of (3) outside the endpoint circle. Along the vertical
ray the outward distance t is the Euclidean radius from the tip. -/
theorem exteriorPhysicalPhase_exp_decay_of_bound
    {Φ : ℂ} {c q ε t ρ : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) (he : 0 ≤ ε)
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (ht : ρ ≤ t)
    (hΦ : Φ.re ≤ -c*ε*min (t^(3/2:ℝ)) t) :
    ‖Complex.exp ((q:ℂ)*Φ)‖ ≤ Real.exp (-c*(q*ε)*ρ^(3/2:ℝ)) := by
  have hmin : ρ^(3/2:ℝ) ≤ min (t^(3/2:ℝ)) t := by
    refine le_min (Real.rpow_le_rpow hρ ht (by norm_num)) ?_
    have H : ρ^(3/2:ℝ) ≤ ρ := by
      by_cases h0 : ρ = 0
      · simp [h0]
      · simpa using Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hρ (Ne.symm h0)) hρ₁
          (by norm_num : (1:ℝ) ≤ 3/2)
    exact H.trans ht
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply Real.exp_le_exp.mpr
  have H := hΦ.trans (mul_le_mul_of_nonpos_left hmin (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) he))
  calc
    _ ≤ q*(-c*ε*ρ^(3/2:ℝ)) := mul_le_mul_of_nonneg_left H hq
    _ = _ := by ring

/-- The selected exterior branch really extends B's right-side local
principal G difference on the corresponding upper or lower sector. -/
theorem exteriorPhysicalPhase_eq_rightLocalPhase
    {a b u h R lam ε σ : ℝ} {w : ℂ}
    (hσ : σ = 1 ∨ σ = -1) (hx : a < w.re) (hy : 0 < σ*w.im) :
    exteriorPhysicalPhase a b u h R lam ε σ w =
      Nuttall.DeficitI.EndpointNegativeRay.rightLocalPhase a b u h R lam ε w := by
  simp [exteriorPhysicalPhase,phaseWithRoot,Nuttall.DeficitI.EndpointNegativeRay.rightLocalPhase,
    rootSheet,sub_eq_add_neg,exteriorPhaseRoot_eq_right hσ hx hy]

theorem exteriorPhaseRayPoint_dist_tip {a b σ t : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (ht : 0 ≤ t) :
    ‖exteriorPhaseRayPoint a b σ t-exteriorPhaseRayPoint a b σ 0‖ = t := by
  have H : exteriorPhaseRayPoint a b σ t-exteriorPhaseRayPoint a b σ 0 =
      ((σ*t:ℝ):ℂ)*I := by unfold exteriorPhaseRayPoint; push_cast; ring
  have hσabs : |σ| = 1 := by rcases hσ with hs | hs <;> simp [hs]
  rw [H,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,hσabs,one_mul,abs_of_nonneg ht]

end Nuttall.DeficitI
