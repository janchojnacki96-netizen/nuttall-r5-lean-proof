import Nuttall.DeficitIISignedEndpointMultiplier
import Nuttall.DeficitIPhysicalChartOutwardAxis
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open scoped ComplexConjugate

noncomputable section

set_option autoImplicit false

open private physicalArg_signed_bounds
  physicalArg_endpointFactor
  physicalAxis_of_q_arg
  physicalAxis_negative_re
  from Nuttall.DeficitIPhysicalChartOutwardAxis

/-- Uniform strictly positive inward speed
    for the actual signed inverse.

    The dimensionless margin is 1/486.
    Both endpoint signs use the same constant.

    No inward graph is assumed. -/
theorem a37_actual_signed_inward_speed
    {e lam σ r s dlo dhi K : ℝ}

    (S : TempoA16Saddle e lam)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hbudget : 384*|S.a| ≤ e)
    (hσ : σ = 1 ∨ σ = -1)
    (hhi : 0 < dhi) :

    let A := endpointPoint S.a S.b σ
    let B₀ := endpointFactor S.b σ
    let M := phaseM S.u S.h S.R e A

    let H := endpointH
      (2*(A-(S.a:ℂ))) B₀
      (fun ξ => phaseM S.u S.h S.R e (A+ξ))

    let κ := (σ:ℂ)*(Real.pi:ℂ)*I
    let L := chartL H κ

    let o := (σ:ℂ)*I
    let θ := -σ*Complex.arg M
    let μ : ℝ := 1/486

    ∀ D : PhysicalEndpointInverseCertificate
        A L r s dlo dhi K,

      0 < μ ∧

      μ ≤ Real.sin (2*θ/3) ∧

      μ*‖D.Z₁ 0‖ ≤ (-D.Z₁ 0).re ∧

      0 < μ*dhi⁻¹ ∧

      μ*dhi⁻¹ ≤ (-D.Z₁ 0).re ∧

      ‖D.Z₁ 0‖/2 ≤
        ((starRingEnd ℂ) (-o)*(-D.Z₁ 0)).re := by

  intro A B₀ M H κ L o θ μ D

  -- A19: the actual signed multiplier.

  obtain ⟨hMA,hMB,hRe,hIm,hHlo⟩ :=
    a19_signed_endpoint_input
      S he he1 hbudget hσ

  have hR : 0 < S.R := by
    linarith only [S.R_box.1]

  have hRate : 2/S.R ≤ 2 := by

    apply (div_le_iff₀ hR).2

    linarith only [S.R_box.1]

  have hMbound : ‖M‖ ≤ 24 := by

    have J :=
      hMB 0 (mem_ball_self
        (by norm_num : (0:ℝ)<1/16))

    calc
      ‖M‖ ≤ 8*(2/S.R+e) := by
        simpa [M] using J
      _ ≤ 24 := by
        linarith only [hRate,he1]

  have hMr : 0 ≤ M.re := by

    have J :
        0 ≤ e/(64*(1+S.b)) :=
      div_nonneg he
        (by linarith only [S.b_pos])

    exact J.trans
      (by simpa [M] using hRe)

  have hMi : (2/27:ℝ) ≤ -σ*M.im := by
    simpa [M] using hIm

  have hImPos : 0 < -σ*M.im :=
    (by norm_num : (0:ℝ)<2/27).trans_le hMi

  have hMne : M ≠ 0 := by

    intro E

    rw [E,Complex.zero_im,mul_zero] at hImPos

    exact (lt_irrefl 0) hImPos

  have hMpos : 0 < ‖M‖ :=
    norm_pos_iff.mpr hMne

  -- Existing Part I angular geometry,
  -- with the actual A19 quadrant.

  obtain ⟨hθ₀,hθ,hMArg⟩ :=
    physicalArg_signed_bounds hσ hMr hImPos

  obtain ⟨hBne,hBArg⟩ :=
    physicalArg_endpointFactor
      S.b_pos hσ

  have hSin :
      Real.sin θ =
        (-σ*M.im)/‖M‖ := by

    rcases hσ with E | E <;>
      simp [θ,E,Real.sin_neg,
        Complex.sin_arg,neg_div]

  have hSinLo : (1/324:ℝ) ≤ Real.sin θ := by

    rw [hSin]

    calc
      (1/324:ℝ) = (2/27)/24 := by norm_num
      _ ≤ (-σ*M.im)/‖M‖ :=
        div_le_div₀ hImPos.le
          hMi hMpos hMbound

  -- Concavity on the actual angular interval.

  have hConc :
      (2/3)*Real.sin θ ≤
        Real.sin (2*θ/3) := by

    have J := strictConcaveOn_sin_Icc.concaveOn.2
      (show (0:ℝ) ∈ Icc 0 Real.pi from
        ⟨le_rfl,Real.pi_pos.le⟩)
      (show θ ∈ Icc 0 Real.pi from
        ⟨hθ₀.le,
          by linarith only [hθ,Real.pi_pos]⟩)
      (show (0:ℝ) ≤ 1/3 by norm_num)
      (show (0:ℝ) ≤ 2/3 by norm_num)
      (show (1/3:ℝ)+2/3 = 1 by norm_num)

    simp only [
      smul_eq_mul,mul_zero,
      zero_add,Real.sin_zero] at J

    convert J using 1
    congr 1
    ring

  have hMargin :
      μ ≤ Real.sin (2*θ/3) := by

    calc
      μ = (2/3:ℝ)*(1/324) := by
        norm_num [μ]
      _ ≤ (2/3)*Real.sin θ :=
        mul_le_mul_of_nonneg_left
          hSinLo (by norm_num)
      _ ≤ _ := hConc

  have hμ : 0 < μ := by
    norm_num [μ]

  -- Exact argument of the physical chart Q.

  have hHval : H 0 = B₀*M := by
    simp [H,M,endpointH,rootFactor_zero]

  have hHpos : 0 < (H 0).re :=
    (by norm_num : (0:ℝ)<2/27).trans_le hHlo

  have hHa : AnalyticAt ℂ H 0 :=
    endpointH_analytic
      (hMA 0 (mem_ball_self
        (by norm_num : (0:ℝ)<1/16)))

  obtain ⟨_,_,hLd,_⟩ :=
    endpoint_chart_local κ hHa hHpos

  have hArgSum :
      Complex.arg B₀+Complex.arg M ∈
        Ioc (-Real.pi) Real.pi := by

    rw [hBArg,hMArg]

    change σ*(Real.pi/4)+(-σ)*θ ∈
      Ioc (-Real.pi) Real.pi

    rcases hσ with E | E <;>
      rw [E] <;>
      exact ⟨
        by linarith only [Real.pi_pos,hθ₀,hθ],
        by linarith only [Real.pi_pos,hθ₀,hθ]⟩

  have hQarg :
      Complex.arg (chartQ H 0) =
        σ*(Real.pi/4-θ) := by

    rw [chartQ_zero,hHval,div_eq_mul_inv,
      show (2:ℂ)⁻¹ = ((1/2:ℝ):ℂ)
        by push_cast; ring,
      Complex.arg_mul_real (by norm_num) (B₀*M),
      Complex.arg_mul hBne hMne hArgSum,
      hBArg,hMArg]

    ring

  -- The derivative of the SAME inverse D,
  -- not an independently chosen direction.

  have hV :
      D.Z₁ 0 =
        (Complex.exp
          ((Complex.log (chartQ H 0)-κ)/3)^2)⁻¹ := by

    rw [D.centerDerivative]

    change (deriv (chartL H κ) 0)⁻¹ = _

    rw [hLd.deriv]

    rfl

  have hAxis :=
    physicalAxis_of_q_arg
      hσ hθ₀.le hθ hQarg

  have hPolar :
      D.Z₁ 0 =
        (‖D.Z₁ 0‖:ℂ)*
          (o*Complex.exp
            (((σ*(2*θ/3):ℝ):ℂ)*I)) := by

    rw [hV]

    exact hAxis.2.2.1

  have hProj :
      ‖D.Z₁ 0‖/2 ≤
        ((starRingEnd ℂ) o*D.Z₁ 0).re := by

    rw [hV]

    exact hAxis.2.2.2

  -- Inward direction is minus the
  -- actual outward inverse derivative.

  have hX :=
    physicalAxis_negative_re
      (V:=D.Z₁ 0) (θ:=θ)
      hσ hPolar

  have hRelative :
      μ*‖D.Z₁ 0‖ ≤ (-D.Z₁ 0).re := by

    rw [hX,mul_comm μ]

    exact mul_le_mul_of_nonneg_left
      hMargin (norm_nonneg _)

  have hSpeed :
      μ*dhi⁻¹ ≤ (-D.Z₁ 0).re :=
    (mul_le_mul_of_nonneg_left
      D.centerSpeedLower hμ.le).trans hRelative

  -- The lower sign is retained in -o.
  -- Upper: -I. Lower: +I.

  have hVertical :
      ‖D.Z₁ 0‖/2 ≤
        ((starRingEnd ℂ) (-o)*(-D.Z₁ 0)).re := by

    simpa only [map_neg,neg_mul_neg]
      using hProj

  exact ⟨hμ,hMargin,hRelative,
    mul_pos hμ (inv_pos.mpr hhi),
    hSpeed,hVertical⟩

end
end Nuttall.DeficitII
