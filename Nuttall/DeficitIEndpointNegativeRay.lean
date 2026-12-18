import Nuttall.DeficitIPhysicalEndpointChart
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Nuttall.DeficitI.EndpointNegativeRay

open Complex Set Filter MeasureTheory Metric
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.PhysicalEndpointChart
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.BranchCompatibility
open scoped Interval Topology

noncomputable section

/-! Block 1: the actual upper-endpoint direction. -/

/-- Recover strict negativity from the existing
tilt inequality, including Re A = 0. -/
theorem phaseM_upper_im_neg
    {u h R ε : ℝ} {A : ℂ}
    (hu : 0 < u)
    (hh : 0 ≤ h)
    (hR : 0 < R)
    (he : 0 ≤ ε)
    (ha : 0 ≤ A.re)
    (hb : 0 < A.im) :
    (phaseM u h R ε A).im < 0 := by

  let M := phaseM u h R ε A

  have hA0 : A ≠ 0 := by
    intro H
    rw [H, Complex.zero_im] at hb
    exact (lt_irrefl _ hb)

  have hN := Complex.normSq_pos.mpr hA0

  let c : ℝ :=
    (2/R)*(A.im/Complex.normSq A)

  have hc : 0 < c := by
    dsimp [c]
    positivity

  let k : ℝ := (|M.re|+1)/c

  have hk : 0 < k := by
    dsimp [k]
    positivity

  have hkc : k*c = |M.re|+1 := by
    dsimp [k]
    exact div_mul_cancel₀ _ hc.ne'

  have H :=
    phaseM_endpoint_tilt_lower
      (R := R) (σ := k)
      hu hh ha (mul_pos hk hb) he

  change
    (2/R)*((A.re+k*A.im)/Complex.normSq A)
      ≤ M.re-k*M.im at H

  rw [show
      (2/R)*((A.re+k*A.im)/Complex.normSq A) =
        (2/R)*(A.re/Complex.normSq A)+k*c
      by dsimp [c]; ring,
    hkc] at H

  change M.im < 0
  by_contra! hM

  have H₁ := mul_nonneg hk.le hM

  have H₂ :
      0 ≤ (2/R)*(A.re/Complex.normSq A) :=
    mul_nonneg (by positivity)
      (div_nonneg ha hN.le)

  linarith [le_abs_self M.re]

/-- The actual Airy normalization determines
the inward direction, not merely a nonzero
derivative. -/
theorem upper_inverse_direction
    {Q : ℂ}
    (hQr : 0 < Q.re)
    (hQi : Q.im < Q.re) :
    let E := Complex.exp
      ((Complex.log Q-(Real.pi:ℂ)*Complex.I)/3)
    let D := -(E^2)⁻¹
    0 < D.re ∧ D.im < 0 := by

  intro E D

  have ha :
      |Q.arg| < Real.pi/2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr
      (Or.inl hQr)

  have hα : Q.arg < Real.pi/4 := by
    by_contra! H

    have ht :=
      Real.strictMonoOn_tan.monotoneOn
        (show Real.pi/4 ∈
          Ioo (-(Real.pi/2)) (Real.pi/2)
          by constructor <;> linarith [Real.pi_pos])
        (abs_lt.mp ha) H

    rw [Real.tan_pi_div_four,
      Complex.tan_arg] at ht

    have H' : Q.im/Q.re < 1 :=
      (div_lt_iff₀ hQr).2 (by simpa using hQi)

    exact (not_le_of_gt H') ht

  let F : ℂ :=
    (Complex.log Q-(Real.pi:ℂ)*Complex.I)/3

  let V : ℂ :=
    -(2*F) + -((Real.pi:ℂ)*Complex.I)

  have hD : D = Complex.exp V := by
    change -(Complex.exp F ^ 2)⁻¹ =
      Complex.exp V

    rw [show Complex.exp F ^ 2 =
        Complex.exp (2*F) by
          simpa using (Complex.exp_nat_mul F 2).symm]

    dsimp [V]
    rw [Complex.exp_add, Complex.exp_neg,
      Complex.exp_neg_pi_mul_I]
    ring

  have hFim : F.im = (Q.arg-Real.pi)/3 := by
    dsimp [F]
    rw [show (3:ℂ) = ((3:ℝ):ℂ) by norm_num,
      Complex.div_ofReal_im]
    simp [Complex.sub_im, Complex.mul_im,
      Complex.log_im]

  have hVim :
      V.im = -Real.pi/3-2*Q.arg/3 := by
    change (-(2*F)+
      -((Real.pi:ℂ)*Complex.I)).im = _
    simp [Complex.add_im, Complex.neg_im,
      Complex.mul_im, hFim] <;> ring

  have hlo : -(Real.pi/2) < V.im := by
    rw [hVim]
    linarith

  have hhi : V.im < 0 := by
    rw [hVim]
    linarith [(abs_lt.mp ha).1]

  rw [hD, Complex.exp_re, Complex.exp_im]

  exact ⟨
    mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo
        ⟨hlo, by linarith [Real.pi_pos]⟩),
    mul_neg_of_pos_of_neg
      (Real.exp_pos _)
      (Real.sin_neg_of_neg_of_neg_pi_lt
        hhi (by linarith [Real.pi_pos]))⟩

/-! Block 2: the negative ray and its tangent. -/

def negativeRay (A : ℂ) (Z : ℂ → ℂ)
    (t : ℝ) : ℂ :=
  A+Z (-(t:ℂ))

theorem negativeRay_hasDerivAt
    {A D : ℂ} {Z : ℂ → ℂ} {t : ℝ}
    (hd : HasDerivAt Z D (-(t:ℂ))) :
    HasDerivAt (negativeRay A Z) (-D) t := by

  have ht : HasDerivAt
      (fun x : ℝ => -(x:ℂ))
      (-1:ℂ) t := by
    convert ((hasDerivAt_id t).ofReal_comp).neg using 1 <;> rfl
  have hz := hd.comp t ht
  change HasDerivAt (fun x : ℝ => A + Z (-(x:ℂ))) (-D) t
  convert (hasDerivAt_const t A).add hz using 1 <;> simp [Function.comp_def, Pi.add_def]

/-- Linear inward bounds from the actual
derivative at zero. -/
theorem ray_linear_bounds
    {γ : ℝ → ℂ} {A D : ℂ}
    (hd : HasDerivAt γ D 0)
    (hzero : γ 0 = A)
    (hre : 0 < D.re)
    (him : D.im < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      (D.re/2)*t ≤ (γ t).re-A.re ∧
      (γ t).im-A.im ≤ (D.im/2)*t := by

  have H : Tendsto
      (fun t : ℝ => t⁻¹ • (γ t-A))
      (𝓝[>] (0:ℝ)) (𝓝 D) := by
    simpa [hzero] using
      hd.tendsto_slope_zero_right

  have HR : Tendsto
      (fun t : ℝ =>
        (t⁻¹ • (γ t-A)).re)
      (𝓝[>] (0:ℝ)) (𝓝 D.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp H

  have HI : Tendsto
      (fun t : ℝ =>
        (t⁻¹ • (γ t-A)).im)
      (𝓝[>] (0:ℝ)) (𝓝 D.im) :=
    Complex.continuous_im.continuousAt.tendsto.comp H

  have hR :
      ∀ᶠ t in 𝓝[>] (0:ℝ),
        D.re/2 < (t⁻¹ • (γ t-A)).re :=
    tendsto_const_nhds.eventually_lt HR
      (by linarith)

  have hI :
      ∀ᶠ t in 𝓝[>] (0:ℝ),
        (t⁻¹ • (γ t-A)).im < D.im/2 :=
    HI.eventually_lt tendsto_const_nhds
      (by linarith)

  have hpos :
      ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t :=
    self_mem_nhdsWithin

  filter_upwards [hR,hI,hpos] with t htR htI ht

  have hR' :
      D.re/2 < ((γ t).re-A.re)/t := by
    rw [Complex.smul_re, Complex.sub_re] at htR
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using htR

  have hI' :
      ((γ t).im-A.im)/t < D.im/2 := by
    rw [Complex.smul_im, Complex.sub_im] at htI
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using htI

  exact ⟨
    ((lt_div_iff₀ ht).mp hR').le,
    ((div_lt_iff₀ ht).mp hI').le⟩

/-! Block 3: square-root sheet and phase. -/

/-- Select the lift in the fourth quadrant. -/
theorem fourth_quadrant_sqrt
    {ξ : ℂ}
    (hr : 0 < ξ.re)
    (hi : ξ.im < 0) :
    ∃ v : ℂ, v^2 = ξ ∧
      0 < v.re ∧ v.im < 0 := by

  let v : ℂ := ξ ^ (1/2:ℂ)

  have hv : v^2 = ξ := by
    dsimp [v]
    rw [← Complex.cpow_mul_nat _ _ 2,
      show (1/2:ℂ)*((2:ℕ):ℂ)=1 by norm_num,
      Complex.cpow_one]

  have hRe := congrArg Complex.re hv
  have hIm := congrArg Complex.im hv

  simp only [pow_two, Complex.mul_re] at hRe
  simp only [pow_two, Complex.mul_im] at hIm

  have hn : v.re ≠ 0 := by
    intro H
    rw [H, zero_mul] at hRe
    nlinarith [sq_nonneg v.im]

  have hp : v.re*v.im < 0 := by
    nlinarith only [hIm, hi]

  rcases lt_or_gt_of_ne hn with hneg | hpos

  · have him : 0 < v.im := by
      by_contra! H
      exact (not_lt_of_ge
        (mul_nonneg_of_nonpos_of_nonpos
          hneg.le H)) hp
    exact ⟨-v, by simpa using hv,
      by simpa using neg_pos.mpr hneg,
      by simpa using neg_neg_of_pos him⟩

  · have him : v.im < 0 := by
      by_contra! H
      exact (not_lt_of_ge
        (mul_nonneg hpos.le H)) hp
    exact ⟨v,hv,hpos,him⟩

/-- A negative real square forces the cube
to have zero real part. -/
theorem negative_square_cube_re_zero
    {z : ℂ} {t : ℝ}
    (ht : 0 < t)
    (hs : z^2 = -(t:ℂ)) :
    (z^3).re = 0 := by

  have hR := congrArg Complex.re hs
  have hI := congrArg Complex.im hs

  simp only [pow_two, Complex.mul_re,
    Complex.neg_re, Complex.ofReal_re] at hR

  simp only [pow_two, Complex.mul_im,
    Complex.neg_im, Complex.ofReal_im,
    neg_zero] at hI

  have hprod : z.re*z.im = 0 := by
    nlinarith only [hI]

  have hre : z.re = 0 := by
    rcases mul_eq_zero.mp hprod with H | H
    · exact H
    · rw [H, mul_zero, sub_zero] at hR
      nlinarith [sq_nonneg z.re]

  rw [show z^3=z^2*z by ring,
    hs, Complex.mul_re]
  simp [hre]

/-- The right-strip expression of the actual
local phase, using the existing localG. -/
def rightLocalPhase
    (a b u h R lam ε : ℝ) (w : ℂ) : ℂ :=
  localG u h R lam ε w
    (((a:ℂ)-w+stripRoot a b w)/(2*(u:ℂ))) -
  localG u h R lam ε w
    (((a:ℂ)-w-stripRoot a b w)/(2*(u:ℂ)))

/-- Match the lifted root with the right
physical sheet, using both the square identity
and strict positivity of its real part. -/
theorem upper_lifted_root_eq
    {a b : ℝ} {A c B₀ ξ v : ℂ}
    (hA : (A-(a:ℂ))^2 = -(b:ℂ)^2)
    (hc : c = 2*(A-(a:ℂ)))
    (hc0 : c ≠ 0)
    (hB : B₀^2 = c)
    (hv : v^2 = ξ)
    (hvR : 0 < v.re)
    (hvI : v.im < 0)
    (hBR : 0 < (rootFactor c B₀ ξ).re)
    (hBI : 0 < (rootFactor c B₀ ξ).im)
    (hξ : 1+ξ/c ≠ 0)
    (hy : (A+ξ).im ∈ Ioo (-b) b) :
    v*rootFactor c B₀ ξ =
      stripRoot a b (A+ξ) := by

  let T := v*rootFactor c B₀ ξ

  have hT : 0 < T.re := by
    dsimp [T]
    rw [Complex.mul_re]
    exact sub_pos.mpr
      ((mul_neg_of_neg_of_pos hvI hBI).trans
        (mul_pos hvR hBR))

  have hTsq :
      T^2 = radicand a b (A+ξ) := by
    calc
      _ = ξ*(c+ξ) := by
        dsimp [T]
        rw [mul_pow, hv,
          rootFactor_square hc0 hB hξ]
      _ = _ := by
        rw [hc]
        unfold radicand
        linear_combination -hA

  obtain ⟨hsq,hpos⟩ :=
    stripRoot_data (a := a) hy

  have H :
      (T-stripRoot a b (A+ξ))*
      (T+stripRoot a b (A+ξ)) = 0 := by
    linear_combination hTsq-hsq

  rcases mul_eq_zero.mp H with H | H

  · exact sub_eq_zero.mp H

  · have H' := congrArg Complex.re H
    rw [Complex.add_re, Complex.zero_re] at H'
    linarith

/-! Block 4: actual physical endpoint ray. -/

theorem physical_upper_endpoint_negative_ray
    {a b u h R lam ε : ℝ}
    (ha0 : 0 ≤ a)
    (hb : 0 < b)
    (hu : 0 < u)
    (hh : 0 ≤ h)
    (hR : 0 < R)
    (he : 0 ≤ ε)
    (ha : a = u-h)
    (hb2 : b^2 = 4*u*h)
    (hRsum : R = u+h)
    (hlam : lam = h*(2/R+ε)) :

    let A := endpointPoint a b 1
    let c := 2*(A-(a:ℂ))
    let B₀ := endpointFactor b 1
    let κ := (Real.pi:ℂ)*Complex.I
    let H := endpointH c B₀
      (fun ξ => phaseM u h R ε (A+ξ))
    let L := chartL H κ
    let d := (chartScale H κ 0)^2
    let D := -d⁻¹

    0 < D.re ∧ D.im < 0 ∧

    ∃ Z : ℂ → ℂ,
      AnalyticAt ℂ Z 0 ∧
      Z 0 = 0 ∧
      HasDerivAt (negativeRay A Z) D 0 ∧

      ∃ η > 0, ∀ t ∈ Ioo 0 η,
        let w := negativeRay A Z t
        (D.re/2)*t ≤ w.re-a ∧
        w.im-b ≤ (D.im/2)*t ∧
        a < w.re ∧
        w.im ∈ Ioo (-b) b ∧
        L (w-A) = -(t:ℂ) ∧
        verticalRoot a b w = stripRoot a b w ∧
        (rightLocalPhase a b u h R lam ε w).re = 0 := by

  intro A c B₀ κ H L d D

  have HC :=
    physical_endpoint_chart
      (σ := 1) ha0 hb hu hh hR he
      (Or.inl rfl) ha hb2 hRsum hlam

  obtain ⟨hH0,hLa,hL0,hLd,hd0,
    Z,hZa,hZ0,hZd,r,hr,hchart,hphase,
    s,hs,himage⟩ := HC

  have hMim :=
    phaseM_upper_im_neg
      hu hh hR he
      (A := A) (by simpa [A, endpointPoint] using ha0)
      (by simpa [A, endpointPoint] using hb)

  have hQval :
      chartQ H 0 =
        B₀*phaseM u h R ε A/2 := by
    rw [chartQ_zero]
    simp [H, endpointH, rootFactor_zero]

  have hQr : 0 < (chartQ H 0).re := by
    rw [chartQ_zero,
      show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
      Complex.div_ofReal_re]
    positivity

  have hQdiff :
      (chartQ H 0).im-(chartQ H 0).re =
        Real.sqrt b*(phaseM u h R ε A).im := by
    rw [hQval,
      show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
      Complex.div_ofReal_re,
      Complex.div_ofReal_im,
      Complex.mul_re, Complex.mul_im]
    simp [B₀, endpointFactor] <;> ring

  have hQi :
      (chartQ H 0).im < (chartQ H 0).re := by
    have H' := mul_neg_of_pos_of_neg
      (Real.sqrt_pos.mpr hb) hMim
    linarith

  have hDir : 0 < D.re ∧ D.im < 0 :=
    upper_inverse_direction hQr hQi

  have hRay :
      HasDerivAt (negativeRay A Z) D 0 := by
    apply negativeRay_hasDerivAt
    simpa using hZd

  have hRay0 : negativeRay A Z 0 = A := by
    simp [negativeRay,hZ0]

  have hlin := ray_linear_bounds
    hRay hRay0 hDir.1 hDir.2

  have hA :
      (A-(a:ℂ))^2 = -(b:ℂ)^2 := by
    apply Complex.ext <;>
      simp [A, endpointPoint, pow_two,
        Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im]

  have hc0 : c ≠ 0 := by
    intro E
    have H' := congrArg Complex.im E
    simp [c, A, endpointPoint,
      Complex.mul_im, Complex.sub_im] at H'
    linarith

  have hB : B₀^2 = c := by
    apply Complex.ext <;>
      simp [B₀, c, A, endpointPoint,
        endpointFactor, pow_two,
        Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im] <;>
      nlinarith [Real.sq_sqrt hb.le]

  have hBa :
      AnalyticAt ℂ (rootFactor c B₀) 0 := by
    rw [show rootFactor c B₀ =
      endpointH c B₀ (fun _ => 1) by
        funext z; simp [endpointH] ]
    exact endpointH_analytic analyticAt_const

  have hBR :
      ∀ᶠ ξ in 𝓝 (0:ℂ),
        0 < (rootFactor c B₀ ξ).re :=
    continuousAt_const.eventually_lt
      (Complex.continuous_re.continuousAt.comp
        hBa.continuousAt)
      (by simp [rootFactor_zero,
        B₀, endpointFactor, hb])

  have hBI :
      ∀ᶠ ξ in 𝓝 (0:ℂ),
        0 < (rootFactor c B₀ ξ).im :=
    continuousAt_const.eventually_lt
      (Complex.continuous_im.continuousAt.comp
        hBa.continuousAt)
      (by simp [rootFactor_zero,
        B₀, endpointFactor, hb])

  have hroot :
      ∀ᶠ ξ in 𝓝 (0:ℂ), 1+ξ/c ≠ 0 := by
    have hc' : ContinuousAt
        (fun ξ : ℂ => 1+ξ/c) 0 := by fun_prop
    have H' := continuousAt_const.eventually_lt
      hc'.norm (by simp : (0:ℝ)<‖1+(0:ℂ)/c‖)
    exact H'.mono fun _ hz => norm_pos_iff.mp hz

  have hξsmall :
      ∀ᶠ ξ in 𝓝 (0:ℂ),
        ‖ξ‖ < b := by
    filter_upwards [
      Metric.ball_mem_nhds (0:ℂ) hb] with ξ hξ
    simpa [mem_ball,dist_eq_norm] using hξ

  have hξlocal :
      ∀ᶠ ξ in 𝓝 (0:ℂ),
        0 < (rootFactor c B₀ ξ).re ∧
        0 < (rootFactor c B₀ ξ).im ∧
        1+ξ/c ≠ 0 ∧ ‖ξ‖ < b := by
    filter_upwards [hBR,hBI,hroot,hξsmall]
      with ξ h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩

  have hξd : HasDerivAt
      (negativeRay 0 Z) D 0 := by
    apply negativeRay_hasDerivAt
    simpa using hZd

  have hξlim : Tendsto
      (fun t : ℝ => Z (-(t:ℂ)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H' :=
      hξd.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds :
          𝓝[>] (0:ℝ) ≤ 𝓝 0)
    have hhzero : negativeRay 0 Z 0 = 0 := by
      change 0 + Z (-(↑(0:ℝ):ℂ)) = 0
      simpa using hZ0
    rw [hhzero] at H'
    rw [show (fun t : ℝ => Z (-(t:ℂ))) = negativeRay 0 Z by
      funext t
      change _ = 0 + _
      rw [zero_add] ]
    exact H' 

  have htS :
      ∀ᶠ t in 𝓝[>] (0:ℝ), t < s :=
    mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds hs)

  have hlocal :
      ∀ᶠ t in 𝓝[>] (0:ℝ),
        t < s ∧
        (D.re/2)*t ≤ (negativeRay A Z t).re-A.re ∧
        (negativeRay A Z t).im-A.im ≤ (D.im/2)*t ∧
        0 < (rootFactor c B₀ (Z (-(t:ℂ)))).re ∧
        0 < (rootFactor c B₀ (Z (-(t:ℂ)))).im ∧
        1+Z (-(t:ℂ))/c ≠ 0 ∧
        ‖Z (-(t:ℂ))‖ < b := by

    filter_upwards [
      htS,hlin,hξlim.eventually hξlocal]
      with t hts hl hξ

    exact ⟨hts,hl.1,hl.2,
      hξ.1,hξ.2.1,hξ.2.2.1,hξ.2.2.2⟩

  obtain ⟨η,hη,hηball⟩ :=
    Metric.mem_nhdsWithin_iff.mp hlocal

  refine ⟨hDir.1,hDir.2,
    Z,hZa,hZ0,hRay,η,hη,?_⟩

  intro t ht w

  have htball :
      t ∈ ball (0:ℝ) η ∩ Ioi 0 := by
    constructor
    · rw [mem_ball,Real.dist_eq,sub_zero,
        abs_of_pos ht.1]
      exact ht.2
    · exact ht.1

  obtain ⟨hts,hlinR,hlinI,hBR',hBI',hn,hξb⟩ :=
    hηball htball

  let ξ := Z (-(t:ℂ))

  have hw : w = A+ξ := rfl

  have hx : a < w.re := by
    change (D.re/2)*t ≤ w.re-a at hlinR
    have H' : 0 < (D.re/2)*t := mul_pos (div_pos hDir.1 (by norm_num)) ht.1
    linarith

  have hy : w.im ∈ Ioo (-b) b := by
    constructor
    · have H' :=
        (Complex.abs_im_le_norm ξ).trans_lt hξb
      rw [hw,Complex.add_im]
      have hAb : A.im = b := by simp [A, endpointPoint]
      rw [hAb]
      linarith [(abs_lt.mp H').1]
    · have hAb : A.im = b := by simp [A, endpointPoint]
      rw [hAb] at hlinI
      change w.im-b ≤ (D.im/2)*t at hlinI
      have H' : (D.im/2)*t < 0 :=
        mul_neg_of_neg_of_pos
          (by linarith [hDir.2]) ht.1
      linarith

  have hξR : 0 < ξ.re := by
    rw [hw,Complex.add_re] at hx
    change a < a+ξ.re at hx
    linarith

  have hξI : ξ.im < 0 := by
    have H' := hy.2
    rw [hw,Complex.add_im] at H'
    have hAb : A.im = b := by simp [A, endpointPoint]
    rw [hAb] at H'
    linarith

  have hζ : -(t:ℂ) ∈ ball (0:ℂ) s := by
    rw [mem_ball,dist_eq_norm,sub_zero,
      norm_neg,Complex.norm_of_nonneg ht.1.le]
    exact hts

  obtain ⟨_,hξr,hLray⟩ :=
    himage (-(t:ℂ)) hζ

  obtain ⟨v,hv,hvR,hvI⟩ :=
    fourth_quadrant_sqrt hξR hξI

  have hvr : v ∈ ball (0:ℂ) r := by
    have H' : ‖v‖^2 = ‖ξ‖ := by
      rw [← norm_pow,hv]
    have H'' : ‖ξ‖ < r^2 := by
      simpa [mem_ball,dist_eq_norm] using hξr
    rw [mem_ball,dist_eq_norm,sub_zero]
    by_contra! Hbad
    nlinarith [mul_nonneg
      (sub_nonneg.mpr Hbad)
      (add_nonneg (norm_nonneg v) hr.le)]

  have hT :
      v*rootFactor c B₀ ξ =
        stripRoot a b w := by
    rw [hw]
    exact upper_lifted_root_eq
      hA rfl hc0 hB hv hvR hvI
      hBR' hBI' hn (by simpa [hw] using hy)

  obtain ⟨_,_,hSq,hCube⟩ := hphase v hvr
  simp only [Complex.ofReal_one, one_mul] at hSq hCube

  change coverL H κ v ^ 2 = L (v^2) at hSq
  change coverL H κ v ^ 3 = _ at hCube
  have hsquare :
      coverL H κ v ^ 2 = -(t:ℂ) := by
    rw [hSq,hv]
    simpa only [Complex.ofReal_one, one_mul] using hLray

  have hzero :=
    negative_square_cube_re_zero ht.1 hsquare

  rw [hCube] at hzero

  have hΦ :
      (physicalLocalPhase
        a u h R lam ε A c B₀ v).re = 0 := by
    norm_num [Complex.mul_re] at hzero
    linarith

  have hphaseEq :
      physicalLocalPhase
        a u h R lam ε A c B₀ v =
        rightLocalPhase a b u h R lam ε w := by
    unfold physicalLocalPhase liftedG
      liftedSheet rightLocalPhase
    rw [hv]
    simp only [one_mul,neg_one_mul,
      neg_mul,← sub_eq_add_neg]
    rw [hT]
    rfl

  have hLw : L (w-A) = -(t:ℂ) := by
    rw [hw,add_sub_cancel_left]
    simpa only [Complex.ofReal_one, one_mul] using hLray

  exact ⟨hlinR,(by
    change (negativeRay A Z t).im - b ≤ _
    have hAb : A.im = b := by simp [A, endpointPoint]
    rw [← hAb]
    exact hlinI),hx,hy,hLw,
    right_strip_root_eq hb hx hy,
    by rwa [hphaseEq] at hΦ⟩

#print axioms phaseM_upper_im_neg
#print axioms upper_inverse_direction
#print axioms ray_linear_bounds
#print axioms fourth_quadrant_sqrt
#print axioms negative_square_cube_re_zero
#print axioms upper_lifted_root_eq
#print axioms physical_upper_endpoint_negative_ray

end

end Nuttall.DeficitI.EndpointNegativeRay

