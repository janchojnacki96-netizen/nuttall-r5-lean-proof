import Nuttall.DeficitIISignedEndpointMultiplier
import Nuttall.DeficitIICentralParameterLimit
import Nuttall.DeficitIUniformLiftedPhase
import Batteries.Tactic.OpenPrivate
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

open private liftedTip_data
  liftedSheet_clearance liftedG_analyticAt_of_slit
  from Nuttall.DeficitIUniformLiftedPhase

/-- Uniform signed lifted phase on the actual
    endpoint chart.

    r is the physical radius from A20.
    tau is the double-cover radius.
    The actual displacement is v^2.

    No assumption a >= 0. -/
theorem a35_uniform_signed_lifted_phase
    {r : ℝ} (hr : 0 < r) :

    ∃ τ > 0, τ^2 ≤ r ∧

    ∀ {e lam σ : ℝ}
      (S : TempoA16Saddle e lam),

      0 ≤ e →
      e ≤ 1 →
      384*|S.a| ≤ e →
      (σ = 1 ∨ σ = -1) →

      let A := endpointPoint S.a S.b σ
      let c := 2*(A-(S.a:ℂ))
      let B₀ := endpointFactor S.b σ

      let H := endpointH c B₀
        (fun ξ => phaseM S.u S.h S.R e (A+ξ))

      let κ := (σ:ℂ)*(Real.pi:ℂ)*I

      let Φ := physicalLocalPhase
        S.a S.u S.h S.R lam e A c B₀

      -- Exact output of the common A20 disk.
      (∀ z ∈ closedBall (0:ℂ) r,
        0 < (chartQ H z).re) →

      AnalyticOnNhd ℂ Φ (ball 0 τ) ∧

      ∀ v ∈ ball (0:ℂ) τ,

        HasDerivAt Φ (2*v^2*H (v^2)) v ∧

        Φ v = liftedPhase H v ∧

        coverL H κ v^2 =
          chartL H κ (v^2) ∧

        coverL H κ v^3 =
          -(3/4:ℂ)*Φ v := by

  let τ := min (1/100:ℝ) (Real.sqrt r)

  have hτ : 0 < τ :=
    lt_min (by norm_num)
      (Real.sqrt_pos_of_pos hr)

  have hτsmall : τ ≤ 1/100 :=
    min_le_left _ _

  have hτr : τ^2 ≤ r := by

    have J :=
      (sq_le_sq₀ hτ.le
        (Real.sqrt_nonneg r)).mpr
        (min_le_right (1/100:ℝ) (Real.sqrt r))

    rwa [Real.sq_sqrt hr.le] at J

  have hτ16 : τ^2 ≤ 1/16 := by

    have J :=
      pow_le_pow_left₀ hτ.le hτsmall 2

    norm_num at J

    linarith only [J]

  refine ⟨τ,hτ,hτr,?_⟩

  intro e lam σ S he he1 hbudget hσ
    A c B₀ H κ Φ hQ

  obtain ⟨_,huU,_,hb1,hb3,_⟩ :=
    a19_saddle_box S he1 hbudget

  have hu : 0 < S.u :=
    (by norm_num : (0:ℝ)<1/2).trans_le
      S.u_lower

  have hR : 0 < S.R := by
    linarith [S.R_box.1]

  obtain ⟨hAr,hAi,hc,hB₀⟩ :=
    liftedTip_data (a:=S.a)
      S.b_pos.le hσ

  -- Actual root on the original physical sheet.

  obtain ⟨hRootA,hRootB⟩ :=
    endpointRoot_disk
      S.b_pos hb3
      ((by norm_num : (1:ℝ)/16 ≤ 1).trans hb1)
      hc hB₀

  obtain ⟨hMA,_,_,_,_⟩ :=
    a19_signed_endpoint_input
      S he he1 hbudget hσ

  have hHa :
      AnalyticOnNhd ℂ H (ball 0 (τ^2)) := by

    intro z hz

    have hz' := ball_subset_ball hτ16 hz

    exact (hRootA z hz').mul (hMA z hz')

  -- Both logarithms remain on their actual
  -- sheets throughout the SAME lifted disk.

  have hGap (s : ℂ) (hs : ‖s‖ = 1)
      (v : ℂ) (hv : v ∈ ball (0:ℂ) τ) :

      let p := liftedSheet
        S.a S.u A c B₀ s v

      p.re ≤ 1/4 ∧
      1/8 ≤ |p.im| ∧
      p ∈ Complex.slitPlane ∧
      1-p ∈ Complex.slitPlane := by

    have hv₂ :=
      lift_mem_ball_sq hτ hv

    have hRb :
        ‖rootFactor c B₀ (v^2)‖ ≤ 10 := by

      have J :=
        hRootB _ (ball_subset_ball hτ16 hv₂)

      norm_num at J

      exact J

    have hBudget :
        τ*(1+10) ≤ 2*(1/2:ℝ)*(1/8) := by
      linarith only [hτsmall]

    have hAim : (1:ℝ) ≤ |A.im| := by
      rw [hAi]
      exact hb1

    simpa only [show (1 / 2 : ℝ) * (1 / 4) = 1 / 8 by norm_num] using
      (liftedSheet_clearance
        (umin:=1/2) (U:=2)
        (bmin:=1) (r:=τ)
        (M:=10) (β:=1/8)
        (c:=c) (B₀:=B₀)
        (by norm_num)
        S.u_lower huU
        zero_lt_one hAim hAr
        (by norm_num) (by norm_num)
        (by norm_num)
        (hτsmall.trans (by norm_num))
        hBudget hs hv hRb)

  have hΦA :
      AnalyticOnNhd ℂ Φ (ball 0 τ) := by

    intro v hv

    have hRa :=
      hRootA _
        (ball_subset_ball hτ16
          (lift_mem_ball_sq hτ hv))

    have hp := hGap 1 (by simp) v hv
    have hm := hGap (-1) (by simp) v hv

    exact
      (liftedG_analyticAt_of_slit
        (h:=S.h) (R:=S.R)
        (lam:=lam) (ε:=e)
        hRa hp.2.2.1 hp.2.2.2).sub
      (liftedG_analyticAt_of_slit
        hRa hm.2.2.1 hm.2.2.2)

  -- Recover the exact local physical germ.
  -- These Part I lemmas already allow signed a.

  have hRS : S.R = S.u+S.h := by
    linarith only [S.u_eq]

  have hLam := a18_lambda_eq S he

  have hA :
      (A-(S.a:ℂ))^2 =
        -(4*(S.u:ℂ)*(S.h:ℂ)) := by

    rcases hσ with E | E <;>
      apply Complex.ext <;>
      simp [A,endpointPoint,E,pow_two,
        Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im] <;>
      nlinarith only [S.b_eq]

  have hc0 : c ≠ 0 := by

    intro E

    change ‖c‖ = 2 * S.b at hc
    rw [E,norm_zero] at hc

    linarith only [hc,S.b_pos]

  obtain ⟨rG,hrG,hG⟩ :=
    liftedG_derivatives_local
      (A:=A) (c:=c) (B₀:=B₀)
      hu hR hRS hLam S.a_eq
      hAr hA rfl hc0 hB₀

  obtain ⟨rD,hrD,hD⟩ :=
    lifted_log_difference_local
      (A:=A) (c:=c) (B₀:=B₀)
      hu S.a_eq hAr hA rfl hc0 hB₀

  let ρ := min τ (min rG rD)

  have hρ : 0 < ρ :=
    lt_min hτ (lt_min hrG hrD)

  have hρτ : ρ ≤ τ :=
    min_le_left _ _

  have hρG : ρ ≤ rG :=
    (min_le_right _ _).trans
      (min_le_left _ _)

  have hρD : ρ ≤ rD :=
    (min_le_right _ _).trans
      (min_le_right _ _)

  have hρ₂ : ρ^2 ≤ τ^2 :=
    pow_le_pow_left₀ hρ.le hρτ 2

  have hLocalDer :
      ∀ v ∈ ball (0:ℂ) ρ,
        HasDerivAt Φ (2*v^2*H (v^2)) v := by

    intro v hv

    obtain ⟨hp,hm⟩ :=
      hG v (ball_subset_ball hρG hv)

    obtain ⟨_,_,hrat,hlog⟩ :=
      hD v (ball_subset_ball hρD hv)

    exact physical_phase_deriv_of_sheets
      hp hm hrat hlog

  have hEv :
      Φ =ᶠ[𝓝 (0:ℂ)] liftedPhase H := by

    filter_upwards [ball_mem_nhds (0:ℂ) hρ]
      with v hv

    exact physicalLocalPhase_eq_radial
      hρ hv hLocalDer
      (hHa.continuousOn.mono
        (ball_subset_ball hρ₂))

  -- Extend the actual germ to the uniform disk.
  -- No new choice of sheet or inverse.

  obtain ⟨hRadA,hRadD⟩ :=
    liftedPhase_analyticOnNhd_ball hτ hHa

  have hExact :=
    hΦA.eqOn_of_preconnected_of_eventuallyEq
      hRadA
      ((convex_ball (0:ℂ) τ).isPreconnected)
      (mem_ball_self hτ)
      hEv

  have hκ : Complex.exp (-κ) = -1 := by

    rcases hσ with E | E <;>
      simp [κ,E,Complex.exp_neg_pi_mul_I,
        Complex.exp_pi_mul_I]

  refine ⟨hΦA,?_⟩

  intro v hv

  have heq : Φ v = liftedPhase H v :=
    hExact hv

  have hev :
      Φ =ᶠ[𝓝 v] liftedPhase H := by

    filter_upwards [isOpen_ball.mem_nhds hv]
      with z hz

    exact hExact hz

  have hQpos : 0 < (chartQ H (v^2)).re :=
    hQ _
      (closedBall_subset_closedBall hτr
        (ball_subset_closedBall
          (lift_mem_ball_sq hτ hv)))

  have hQne : chartQ H (v^2) ≠ 0 := by

    intro E

    rw [E,Complex.zero_re] at hQpos

    exact (lt_irrefl 0) hQpos

  refine ⟨
    (hRadD v hv).congr_of_eventuallyEq hev,
    heq,
    coverL_square H κ v,
    ?_⟩

  rw [heq]

  exact coverL_cube hκ hQne

end
end Nuttall.DeficitII
