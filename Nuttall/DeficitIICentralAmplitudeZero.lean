import Nuttall.DeficitIIPhaseDerivative20
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set

noncomputable section

def d18Left (B e0 : ℝ) : ℝ :=
  e0 - 2*B^2*e0^3

theorem d18_left_bounds
    {B e0 : ℝ}
    (hB : 0 < B)
    (he : 0 < e0)
    (hsmall : 2*B^2*e0^2 ≤ 1/2) :
    e0/2 ≤ d18Left B e0 ∧
      d18Left B e0 < e0 := by
  constructor
  · have H :=
      mul_le_mul_of_nonneg_right hsmall he.le
    unfold d18Left
    nlinarith only [H]
  · unfold d18Left
    exact sub_lt_self _ (by positivity)

/-- Recover the left geometric bound from
the right rounding error and a partial derivative
lower bound at fixed lambda. -/
theorem d18_left_geometry
    (a da : ℝ → ℝ)
    {B e0 : ℝ}
    (hB : 0 < B)
    (he : 0 < e0)
    (hR : |a e0| ≤ B^2*e0^3/6)
    (hc : ContinuousOn a
      (Icc (d18Left B e0) e0))
    (hd : ∀ e ∈ Ioo (d18Left B e0) e0,
      HasDerivAt a (da e) e)
    (hpos : ∀ e ∈ Ioo (d18Left B e0) e0,
      (3/2 : ℝ) ≤ da e) :
    a (d18Left B e0) ≤ -2*B^2*e0^3 := by

  have hlt : d18Left B e0 < e0 := by
    unfold d18Left
    exact sub_lt_self _ (by positivity)

  obtain ⟨x,hx,hxEq⟩ :=
    exists_hasDerivAt_eq_slope a da hlt hc hd

  have hSlope := hpos x hx
  rw [hxEq] at hSlope

  have H :=
    (le_div_iff₀ (sub_pos.mpr hlt)).mp hSlope

  have hgap :
      e0-d18Left B e0 = 2*B^2*e0^3 := by
    unfold d18Left
    ring

  rw [hgap] at H

  nlinarith only [H,(abs_le.mp hR).2,
    show 0 ≤ B^2*e0^3 by positivity]

/-- Opposite signs of the real saddle action.
The fifth-order error comes from the actual
action expansion, not from an assumed sign. -/
theorem d18_action_endpoint_signs
    (a : ℝ → ℝ)
    (S : ℝ → ℂ)
    {B e0 E : ℝ}
    (hB : 0 < B)
    (he : 0 < e0)
    (hsmall : 2*B^2*e0^2 ≤ 1/2)
    (hE : 0 ≤ E)
    (hEs : E*e0 ≤ B^3/6)
    (haR : |a e0| ≤ B^2*e0^3/6)
    (haL : a (d18Left B e0) ≤ -2*B^2*e0^3)
    (hS : ∀ e ∈ Icc (d18Left B e0) e0,
      |(S e).re +
        B*e*(a e+(2/3)*B^2*e^3)| ≤ E*e^5) :
    B^3*e0^4/3 ≤ (S (d18Left B e0)).re ∧
      (S e0).re ≤ -(B^3*e0^4/3) := by

  let l := d18Left B e0
  obtain ⟨hhalf,hlt⟩ :=
    d18_left_bounds hB he hsmall
  change e0/2 ≤ l at hhalf
  change a l ≤ -2*B^2*e0^3 at haL

  have hl0 : 0 ≤ l :=
    (by positivity : 0 ≤ e0/2).trans hhalf

  have hErr (e : ℝ) (he' : e ∈ Icc l e0) :
      |(S e).re +
        B*e*(a e+(2/3)*B^2*e^3)|
        ≤ (B^3/6)*e0^4 := by

    have hp := pow_le_pow_left₀
      (hl0.trans he'.1) he'.2 5

    calc
      _ ≤ E*e^5 := hS e he'
      _ ≤ E*e0^5 :=
        mul_le_mul_of_nonneg_left hp hE
      _ = (E*e0)*e0^4 := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right hEs
          (by positivity)

  have hRL := hErr e0
    (right_mem_Icc.mpr hlt.le)

  have hLL := hErr l
    (left_mem_Icc.mpr hlt.le)

  have hRprod :=
    mul_le_mul_of_nonneg_left
      (abs_le.mp haR).1
      (show 0 ≤ B*e0 by positivity)

  have hl3 := pow_le_pow_left₀
    hl0 hlt.le 3

  have hLbracket :
      a l+(2/3)*B^2*l^3 ≤
        -(4/3)*B^2*e0^3 := by

    have H :=
      mul_le_mul_of_nonneg_left hl3
        (show 0 ≤ (2/3 : ℝ)*B^2 by positivity)

    linarith only [haL,H]

  have hLprod :=
    mul_le_mul_of_nonneg_left hLbracket
      (mul_nonneg hB.le hl0)

  have hLscale :=
    mul_le_mul_of_nonneg_left hhalf
      (show 0 ≤ (4/3 : ℝ)*B^3*e0^3
        by positivity)

  have hLp :
      B*l*(a l+(2/3)*B^2*l^3) ≤ -(2/3)*B^3*e0^4 := by
    calc
      _ ≤ B*l*(-(4/3)*B^2*e0^3) := hLprod
      _ = -((4/3 : ℝ)*B^3*e0^3*l) := by ring
      _ ≤ -((4/3 : ℝ)*B^3*e0^3*(e0/2)) := neg_le_neg hLscale
      _ = _ := by ring
  constructor
  · change B^3*e0^4/3 ≤ (S l).re
    have H := (abs_le.mp hLL).1
    nlinarith only [H,hLp,show 0 ≤ B^3*e0^4 by positivity]
  · nlinarith only [(abs_le.mp hRL).2,hRprod]

/-- Exactly the log amplitude from D15e.
Only its real part is used here, so no additional
principal-log branch restriction on P is needed. -/
def d18Amplitude
    (q : ℝ) (S P : ℝ → ℂ) (e : ℝ) : ℝ :=
  tempoLogAmplitude q e (S e) (Complex.log (P e))

/-- Actual amplitude-zero center by IVT.

P is the same prefactor supplied by D17,
not a replacement depending on the endpoints. -/
theorem d18_center_of_actions
    (S P : ℝ → ℂ)
    {B q e0 l C : ℝ}
    (hB : 0 < B)
    (hq : 1 ≤ q)
    (he0 : 0 < e0)
    (he1 : e0 ≤ 1)
    (hlt : l < e0)
    (hmesh : 1/q ≤ l)
    (hS : ContinuousOn S (Icc l e0))
    (hP : ContinuousOn P (Icc l e0))
    (hPne : ∀ e ∈ Icc l e0, P e ≠ 0)
    (hPlog : ∀ e ∈ Icc l e0,
      |Real.log ‖P e‖| ≤ C)
    (hSL : B^3*e0^4/3 ≤ (S l).re)
    (hSR : (S e0).re ≤ -(B^3*e0^4/3))
    (hscale :
      2*Real.log q+C ≤ (B^3/6)*q*e0^4) :
    (B^3/6)*q*e0^4 ≤ d18Amplitude q S P l ∧
    d18Amplitude q S P e0 ≤ -(B^3/6)*q*e0^4 ∧
    ∃ ec ∈ Ioo l e0,
      d18Amplitude q S P ec = 0 ∧
      |ec-e0| ≤ e0-l := by

  have hq0 : 0 < q := by linarith
  have hl0 : 0 < l :=
    (one_div_pos.mpr hq0).trans_le hmesh

  have hcost (e : ℝ) (he : e ∈ Icc l e0) :
      |-(Real.log q/2) -
        (3/2)*Real.log e + Real.log ‖P e‖|
        ≤ 2*Real.log q+C := by

    have hePos := hl0.trans_le he.1
    have hlogq := Real.log_nonneg hq
    have hloge := Real.log_nonpos
      hePos.le (he.2.trans he1)

    have hlo := Real.log_le_log
      (one_div_pos.mpr hq0)
      (hmesh.trans he.1)

    rw [one_div,Real.log_inv] at hlo

    obtain ⟨hpL,hpR⟩ := abs_le.mp (hPlog e he)

    exact abs_le.mpr
      ⟨by linarith only [hlogq,hloge,hlo,hpL],
       by linarith only [hlogq,hloge,hlo,hpR]⟩

  have hlMem := left_mem_Icc.mpr hlt.le
  have hrMem := right_mem_Icc.mpr hlt.le

  have hleft :
      (B^3/6)*q*e0^4 ≤ d18Amplitude q S P l := by

    have H := mul_le_mul_of_nonneg_left hSL hq0.le
    have hc := (abs_le.mp (hcost l hlMem)).1

    unfold d18Amplitude tempoLogAmplitude
    rw [Complex.log_re]
    nlinarith only [H,hc,hscale]

  have hright :
      d18Amplitude q S P e0 ≤
        -(B^3/6)*q*e0^4 := by

    have H := mul_le_mul_of_nonneg_left hSR hq0.le
    have hc := (abs_le.mp (hcost e0 hrMem)).2

    unfold d18Amplitude tempoLogAmplitude
    rw [Complex.log_re]
    nlinarith only [H,hc,hscale]

  have hmargin :
      0 < (B^3/6)*q*e0^4 := by positivity

  have hleft0 : 0 < d18Amplitude q S P l :=
    hmargin.trans_le hleft

  have hright0 : d18Amplitude q S P e0 < 0 := by
    linarith only [hright,hmargin]

  -- Continuity of log |P| follows from P != 0.
  have heLog : ContinuousOn Real.log (Icc l e0) := by
    intro e he
    exact (Real.continuousAt_log
      (hl0.trans_le he.1).ne').continuousWithinAt

  have hpLog :
      ContinuousOn (fun e => Real.log ‖P e‖)
        (Icc l e0) := by
    intro e he
    change ContinuousWithinAt (Real.log ∘ (fun x => ‖P x‖)) (Icc l e0) e
    have hne : ‖P e‖ ≠ 0 := norm_ne_zero_iff.mpr (hPne e he)
    have hlog : ContinuousAt Real.log ‖P e‖ := Real.continuousAt_log hne
    have hnorm : ContinuousWithinAt (fun x : ℝ => ‖P x‖) (Icc l e0) e := (hP e he).norm
    exact hlog.tendsto.comp hnorm

  have hAmp :
      ContinuousOn (d18Amplitude q S P)
        (Icc l e0) := by

    unfold d18Amplitude tempoLogAmplitude
    simp_rw [Complex.log_re]

    exact
      (((continuousOn_const.mul
        (Complex.continuous_re.comp_continuousOn hS)).sub continuousOn_const).sub
          (continuousOn_const.mul heLog)).add hpLog

  have hzeroMem :
      (0 : ℝ) ∈ (d18Amplitude q S P) '' Icc l e0 :=
    intermediate_value_Icc' hlt.le hAmp
      ⟨hright0.le,hleft0.le⟩

  obtain ⟨ec,hec,hzero⟩ := hzeroMem

  have hlc : l < ec := by
    apply lt_of_le_of_ne hec.1
    intro H
    rw [← H] at hzero
    exact hleft0.ne' hzero

  have hcr : ec < e0 := by
    apply lt_of_le_of_ne hec.2
    intro H
    rw [H] at hzero
    exact hright0.ne hzero

  refine ⟨hleft,hright,ec,⟨hlc,hcr⟩,hzero,?_⟩

  rw [abs_of_nonpos (sub_nonpos.mpr hec.2)]
  linarith only [hec.1]

end

end Nuttall.DeficitII
