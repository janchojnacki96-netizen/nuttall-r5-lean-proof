import Nuttall.DeficitIICentralParameterLimit
import Nuttall.DeficitIUniformLiftedPhase
import Nuttall.DeficitIEndpointChartUniformInput
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LocalGDerivative
open Nuttall.DeficitI.EndpointLogDifference
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Uniform exact physical phase on the same
    signed endpoint charts as A19 and A20.

    The common lifted radius is chosen before
    the saddle and the endpoint sign.

    No inverse construction, graph identification,
    or assumption a >= 0. -/
theorem a21_uniform_signed_lifted_phase
    (r : ℝ) (hr : 0 < r) :
    ∃ τ > 0, τ^2 ≤ r ∧

    ∀ {e lam σ : ℝ}
      (S : TempoA16Saddle e lam),
      0 ≤ e →
      S.u ≤ 2 →
      1 ≤ S.b →
      S.b ≤ 3 →
      (σ = 1 ∨ σ = -1) →

      let A := endpointPoint S.a S.b σ
      let c := 2*(A-(S.a:ℂ))
      let B₀ := endpointFactor S.b σ

      let m := fun z : ℂ =>
        phaseM S.u S.h S.R e (A+z)

      let H := endpointH c B₀ m
      let κ := (σ:ℂ)*(Real.pi:ℂ)*I

      let Φ := physicalLocalPhase
        S.a S.u S.h S.R lam e A c B₀

      AnalyticOnNhd ℂ m (ball 0 (1/16)) →

      (∀ z ∈ closedBall (0:ℂ) r,
        0 < (chartQ H z).re) →

      (∀ s : ℂ, ‖s‖ = 1 →
        ∀ v ∈ ball (0:ℂ) τ,
          let p :=
            liftedSheet S.a S.u A c B₀ s v
          p.re ≤ 1/4 ∧
          1/8 ≤ |p.im| ∧
          p ∈ Complex.slitPlane ∧
          1-p ∈ Complex.slitPlane) ∧

      AnalyticOnNhd ℂ Φ (ball 0 τ) ∧
      Φ 0 = 0 ∧

      ∀ v ∈ ball (0:ℂ) τ,
        HasDerivAt Φ (2*v^2*H (v^2)) v ∧
        Φ v = liftedPhase H v ∧
        coverL H κ v ^ 2 = chartL H κ (v^2) ∧
        coverL H κ v ^ 3 = -(3/4:ℂ)*Φ v := by

  -- A fixed radius on the double cover.

  let τ : ℝ := min (1/100) (Real.sqrt r)

  have hτ : 0 < τ :=
    lt_min (by norm_num)
      (Real.sqrt_pos.mpr hr)

  have hτsmall : τ ≤ 1/100 :=
    min_le_left _ _

  have hτ1 : τ ≤ 1 := by
    linarith only [hτsmall]

  have hτr : τ^2 ≤ r := by
    have H :=
      (sq_le_sq₀ hτ.le
        (Real.sqrt_nonneg r)).mpr
          (show τ ≤ Real.sqrt r
            from min_le_right _ _)
    simpa only [Real.sq_sqrt hr.le] using H

  have hτH : τ^2 ≤ (1/16:ℝ) := by
    calc
      _ ≤ (1/100:ℝ)^2 :=
        (sq_le_sq₀ hτ.le
          (by norm_num)).mpr hτsmall
      _ ≤ _ := by norm_num

  have hτB :
      τ*(1+10) ≤ 2*(1/2:ℝ)*(1/8) := by
    linarith only [hτsmall]

  refine ⟨τ,hτ,hτr,?_⟩

  intro e lam σ S he hu hb hb₃ hσ
    A c B₀ m H κ Φ hm hChart

  have hu₀ : 0 < S.u := by
    linarith [S.u_lower]

  have hb₀ : 0 < S.b :=
    zero_lt_one.trans_le hb

  have hR : 0 < S.R := by
    linarith [S.R_box.1]

  have hRS : S.R = S.u+S.h := by
    linarith only [S.u_eq]

  -- A18a: exact physical lambda identity.

  have hLam : lam = S.h*(2/S.R+e) :=
    a18_lambda_eq S he

  -- Both physical tip identities, without a >= 0.

  obtain ⟨hAr,hAi,hcN,hBsq⟩ :=
    liftedTip_data
      (a:=S.a) hb₀.le hσ

  have hc₀ : c ≠ 0 := by
    apply norm_pos_iff.mp
    change 0 < ‖c‖
    rw [hcN]
    positivity

  have hA :
      (A-(S.a:ℂ))^2 =
        -(4*(S.u:ℂ)*(S.h:ℂ)) := by

    rcases hσ with E | E <;>
      apply Complex.ext <;>
      simp [A,endpointPoint,E,pow_two,
        Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im] <;>
      nlinarith only [S.b_eq]

  -- Literal root on A19's fixed physical disk.

  obtain ⟨hRoota,hRootb⟩ :=
    endpointRoot_disk
      (r:=1/16) (bmax:=3)
      hb₀ hb₃
      (by linarith only [hb])
      hcN hBsq

  have hHa :
      AnalyticOnNhd ℂ H (ball 0 (τ^2)) := by

    intro z hz

    have hz' :=
      ball_subset_ball hτH hz

    exact (hRoota z hz').mul (hm z hz')

  -- Both principal logarithms stay on the
  -- actual sheets throughout the uniform disk.

  have hGap
      (s : ℂ) (hs : ‖s‖ = 1)
      (v : ℂ) (hv : v ∈ ball (0:ℂ) τ) :
      let p :=
        liftedSheet S.a S.u A c B₀ s v
      p.re ≤ 1/4 ∧
      1/8 ≤ |p.im| ∧
      p ∈ Complex.slitPlane ∧
      1-p ∈ Complex.slitPlane := by

    have hv₂ :=
      lift_mem_ball_sq hτ hv

    have hroot :
        ‖rootFactor c B₀ (v^2)‖ ≤ 10 := by
      have J :=
        hRootb _
          (ball_subset_ball hτH hv₂)
      exact J.trans (by norm_num)

    have J :=
      liftedSheet_clearance
        (a:=S.a)
        (umin:=1/2) (U:=2)
        (bmin:=1)
        (r:=τ) (M:=10) (β:=1/8)
        (c:=c) (B₀:=B₀)
        (by norm_num)
        S.u_lower hu
        (by norm_num)
        (hb.trans_eq hAi.symm)
        hAr
        (by norm_num)
        (by norm_num)
        (by norm_num)
        hτ1 hτB hs hv hroot

    rcases J with ⟨j₁,j₂,j₃,j₄⟩
    exact ⟨j₁, by simpa only [show (1/8:ℝ) = (2:ℝ)⁻¹ * (4:ℝ)⁻¹ by norm_num] using j₂, j₃,j₄⟩

  have hΦa :
      AnalyticOnNhd ℂ Φ (ball 0 τ) := by

    intro v hv

    have hroot :=
      hRoota _
        (ball_subset_ball hτH
          (lift_mem_ball_sq hτ hv))

    have hp := hGap 1 (by simp) v hv
    have hq := hGap (-1) (by simp) v hv

    exact
      (liftedG_analyticAt_of_slit
        (h:=S.h) (R:=S.R)
        (lam:=lam) (ε:=e)
        hroot hp.2.2.1 hp.2.2.2).sub
      (liftedG_analyticAt_of_slit
        hroot hq.2.2.1 hq.2.2.2)

  -- Recover the exact local physical germ.
  -- These two Part I lemmas already allow signed a.

  obtain ⟨rG,hrG,hG⟩ :=
    liftedG_derivatives_local
      (A:=A) (c:=c) (B₀:=B₀)
      hu₀ hR hRS hLam
      S.a_eq hAr hA rfl hc₀ hBsq

  obtain ⟨rD,hrD,hD⟩ :=
    lifted_log_difference_local
      (A:=A) (c:=c) (B₀:=B₀)
      hu₀ S.a_eq hAr hA rfl hc₀ hBsq

  let rl := min rG (min rD τ)

  have hrl : 0 < rl :=
    lt_min hrG (lt_min hrD hτ)

  have hrlG : rl ≤ rG :=
    min_le_left _ _

  have hrlD : rl ≤ rD :=
    (min_le_right _ _).trans
      (min_le_left _ _)

  have hrlτ : rl ≤ τ :=
    (min_le_right _ _).trans
      (min_le_right _ _)

  have hrl₂ : rl^2 ≤ τ^2 :=
    (sq_le_sq₀ hrl.le hτ.le).mpr hrlτ

  have hLocalD :
      ∀ v ∈ ball (0:ℂ) rl,
        HasDerivAt Φ
          (2*v^2*H (v^2)) v := by

    intro v hv

    obtain ⟨hp,hq⟩ :=
      hG v (ball_subset_ball hrlG hv)

    obtain ⟨_,_,hrat,hlog⟩ :=
      hD v (ball_subset_ball hrlD hv)

    exact
      physical_phase_deriv_of_sheets
        hp hq hrat hlog

  -- FTC fixes the exact complex constant:
  -- the two physical sheets coincide at v = 0.

  have hEv :
      Φ =ᶠ[𝓝 (0:ℂ)] liftedPhase H := by

    filter_upwards [
      ball_mem_nhds (0:ℂ) hrl]
      with v hv

    exact physicalLocalPhase_eq_radial
      hrl hv hLocalD
      (hHa.continuousOn.mono
        (ball_subset_ball hrl₂))

  -- Extend the proved germ, not a postulated
  -- uniform local derivative identity.

  obtain ⟨hRadA,hRadD⟩ :=
    liftedPhase_analyticOnNhd_ball hτ hHa

  have hExact :=
    hΦa.eqOn_of_preconnected_of_eventuallyEq
      hRadA
      ((convex_ball (0:ℂ) τ).isPreconnected)
      (mem_ball_self hτ)
      hEv

  have hκ : Complex.exp (-κ) = -1 := by
    rcases hσ with E | E <;>
      simp [κ,E,Complex.exp_neg_pi_mul_I,
        Complex.exp_pi_mul_I]

  refine ⟨hGap,hΦa,
    physicalLocalPhase_zero
      S.a S.u S.h S.R lam e A c B₀,?_⟩

  intro v hv

  have hEq : Φ v = liftedPhase H v :=
    hExact hv

  have hEqEv :
      Φ =ᶠ[𝓝 v] liftedPhase H := by

    filter_upwards [
      isOpen_ball.mem_nhds hv]
      with z hz

    exact hExact hz

  have hv₂ :=
    lift_mem_ball_sq hτ hv

  have hQ :
      0 < (chartQ H (v^2)).re :=
    hChart _
      (closedBall_subset_closedBall hτr
        (ball_subset_closedBall hv₂))

  have hQne : chartQ H (v^2) ≠ 0 := by
    intro E
    rw [E,Complex.zero_re] at hQ
    exact (lt_irrefl _ hQ)

  refine ⟨
    (hRadD v hv).congr_of_eventuallyEq
      hEqEv,
    hEq,
    coverL_square H κ v,
    ?_⟩

  rw [hEq]

  exact coverL_cube hκ hQne

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.a21_uniform_signed_lifted_phase
