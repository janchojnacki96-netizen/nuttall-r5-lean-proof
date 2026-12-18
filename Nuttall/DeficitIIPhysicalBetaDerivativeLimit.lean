import Nuttall.DeficitIIPhysicalBetaGap
import Nuttall.DeficitIIPhysicalBetaLogReflection
import Nuttall.DeficitIISaddlePrefactorLiteral
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI.TruncatedDeformation
open scoped ComplexConjugate Topology

noncomputable section

local notation "B" => (2*Real.log 2)

/-- Identify the derivative of the actual D62
logarithm with the regular D17 factor.

The stationary point is retained from C18. -/
theorem d65_exterior_derivative_scaled
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (ζ : ℂ)
    (he : 0 < e)

    (hstat :
      ζ*tempoSaddleH
        S.a S.b S.u S.h S.R e (ζ^2) =
          ((B*e:ℝ):ℂ))

    (hw : S.b < (c18W S.a S.b ζ).im)
    (hx : S.a < (c18W S.a S.b ζ).re) :

    let w := c18W S.a S.b ζ

    ((e^2:ℝ):ℂ) *
      (I*deriv (d62ExteriorLog S.a S.b) w) =

      d17G B
        (c18Params S.a S.b S.u S.h S.R e,ζ) := by

  intro w

  change S.b < w.im at hw

  have hB : 0 < B := c10_B_pos

  have hz : ζ ≠ 0 := by
    intro hz

    have J : (0:ℂ) = ((B*e:ℝ):ℂ) := by
      simpa [hz] using hstat

    have H := congrArg Complex.re J

    simp only [Complex.zero_re,
      Complex.ofReal_re] at H

    exact (mul_pos hB he).ne' H.symm

  have ht : 2*(S.b:ℂ)+ζ^2 ≠ 0 := by

    intro ht

    have J :
        w-cartPoint S.a (-S.b) =
          I*(2*(S.b:ℂ)+ζ^2) := by

      dsimp [w,c18W,cartPoint]
      push_cast
      ring

    rw [ht,mul_zero] at J

    have H :=
      congrArg Complex.im (sub_eq_zero.mp J)

    rw [cartPoint_im] at H

    linarith only [H,hw,S.b_pos]

  -- D62 and tempoUpperG are definitionally
  -- the same complex logarithm.
  have hg :
      HasDerivAt
        (d62ExteriorLog S.a S.b)
        (I*(S.b:ℂ)/
          (2*(w-cartPoint S.a S.b)*
            (w-cartPoint S.a (-S.b)))) w :=
    tempoUpperG_hasDerivAt S.b_pos hw hx

  have hScaled :=
    tempoSaddle_gPrime_scaled
      hB.ne' hz ht
      (show w = cartPoint S.a S.b+I*ζ^2
        from rfl)
      hstat hg.deriv

  have hHs :
      d17Hs
        (c18Params
          S.a S.b S.u S.h S.R e,ζ) =

      tempoSaddleH
        S.a S.b S.u S.h S.R e (ζ^2) :=
    tempoJointH_literal
      S.a S.b S.u S.h S.R e (ζ^2)

  unfold d17G

  rw [hHs]

  simpa [c18Params] using hScaled

/-- Uniform C10 derivative limit on the original
D60 filter, with the same physical saddle pair. -/
theorem d65_physical_beta_derivative_limit
    (t₀ : ℝ)
    (center : ℕ → Fin 5 → ℝ)
    (W : ℕ → ℝ)

    (hW : ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,
        W q = tempoPhysicalW q hq t₀)

    (z v gp : D60WindowPoint t₀ center → ℂ)

    (hActual :

      ∀ᶠ i in d60WindowFilter t₀ center,

        ∃ (S : TempoA16Saddle
              i.e (d61RankParameter W i))
          (χ : ℝ → ℝ)
          (ζ : ℂ),

          A52StationaryData S χ ζ B ∧

          z i = c18W S.a S.b ζ ∧
          v i = conj (z i) ∧

          S.a < (z i).re ∧
          S.b < (z i).im ∧

          gp i =
            deriv (d62ExteriorLog S.a S.b)
              (z i)) :

    Tendsto
      (fun i => ((i.e^2:ℝ):ℂ)*(I*gp i))
      (d60WindowFilter t₀ center)
      (𝓝 ((1/(4*B^2):ℝ):ℂ)) := by

  have hBc : ((B : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr c10_B_pos.ne'

  -- The regular D17 multiplier at the base.
  have hH0 : tempoJointH tempoJointBase = 1 := by

    have hs : Real.sqrt (2*(2:ℝ)) = 2 := by
      norm_num

    have J := tempoJointH_literal 0 2 1 1 2 0 0

    rw [tempoSaddleH_limit_value] at J

    simpa [tempoJointBase,hs] using J

  have hSq0 :
      c18Square tempoJointBase =
        tempoJointBase := by
    simp [c18Square,tempoJointBase]

  have hHs0 : d17Hs tempoJointBase = 1 := by
    unfold d17Hs
    rw [hSq0,hH0]

  have hSq : Continuous c18Square := by
    unfold c18Square
    exact continuous_fst.prodMk
      (continuous_snd.pow 2)

  have hHs : ContinuousAt d17Hs tempoJointBase := by

    have J :
        ContinuousAt tempoJointH
          (c18Square tempoJointBase) := by
      rw [hSq0]
      exact tempoJointH_analytic.continuousAt

    change ContinuousAt
      (tempoJointH ∘ c18Square) tempoJointBase

    exact J.comp hSq.continuousAt

  have h1 :
      ContinuousAt
        (fun x : TempoJointSpace => x.1 1)
        tempoJointBase :=
    ((continuous_apply (1:Fin 7)).comp
      continuous_fst).continuousAt

  have h2 :
      ContinuousAt
        (fun x : TempoJointSpace => x.2)
        tempoJointBase :=
    continuous_snd.continuousAt

  have hDen0 :
      2*((B : ℝ) : ℂ)^2*
        (2*tempoJointBase.1 1+
          tempoJointBase.2^2) ≠ 0 := by

    have J :
        2*tempoJointBase.1 1+
          tempoJointBase.2^2 = (4:ℂ) := by
      norm_num [tempoJointBase]

    rw [J]

    exact mul_ne_zero
      (mul_ne_zero (by norm_num)
        (pow_ne_zero _ hBc))
      (by norm_num)

  have hGcont :
      ContinuousAt (d17G B) tempoJointBase := by

    unfold d17G

    exact (h1.mul (hHs.pow 2)).div

      (continuousAt_const.mul
        ((continuousAt_const.mul h1).add
          (h2.pow 2)))

      hDen0

  have hG0 :
      d17G B tempoJointBase =
        ((1/(4*B^2):ℝ):ℂ) := by

    rw [d17G,hHs0]

    push_cast

    norm_num [tempoJointBase] <;>
      field_simp [hBc] <;> ring

  apply Metric.tendsto_nhds.mpr

  intro η hη

  obtain ⟨r,hr,hBall⟩ :=
    Metric.continuousAt_iff.mp hGcont η hη

  -- Existing D25 physical localization.
  -- No new asymptotic expansion is required.
  have hJoint :

      ∀ᶠ i in d60WindowFilter t₀ center,

        ∀ (S : TempoA16Saddle
              i.e (d61RankParameter W i))
          (ζ : ℂ),

          (7/16:ℝ)*‖ζ‖ ≤
            ‖((B*i.e:ℝ):ℂ)‖ →

          0 < i.e ∧

          (c18Params
            S.a S.b S.u S.h S.R i.e,ζ)
              ∈ ball tempoJointBase r := by

    unfold d60WindowFilter

    apply Filter.eventually_comap.mpr

    filter_upwards [
      eventually_tempo_mesh_le_cubic t₀,
      eventually_a56_five_rank_indices t₀ W hW,
      eventually_d25_physical_joint_ball
        t₀ (2*B^2) B r
        (by positivity) c10_B_pos hr]
      with q Hmesh Hrank H25

    intro i hi S ζ hsize

    subst q

    let e₀ := d60Eps0 i

    have hc :
        |center i.q i.j-e₀| ≤
          2*B^2*e₀^3 :=
      i.close

    have hm : 10/(i.q:ℝ) ≤ e₀^3 :=
      Hmesh i.hq

    have hclose :
        |i.e-e₀| ≤ (2*B^2+1)*e₀^3 := by

      apply abs_le.mpr

      constructor

      · nlinarith only [
          i.window.1,(abs_le.mp hc).1,hm]

      · nlinarith only [
          i.window.2,(abs_le.mp hc).2,hm]

    have hnear :
        |d61RankParameter W i-
          (1+e₀*tempoA16CentralU e₀)|
            ≤ 10/(i.q:ℝ) :=

      (Hrank i.hq i.j).2.1.trans
        (div_le_div_of_nonneg_right
          (by norm_num) (by positivity))

    obtain ⟨he,_,_,Hall⟩ :=
      H25 i.hq i.e (d61RankParameter W i)
        hclose hnear

    exact ⟨he,(Hall S ζ hsize).2.1⟩

  filter_upwards [hActual,hJoint] with i hi hji

  obtain ⟨S,χ,ζ,hData,hz,hv,
    hRight,hHeight,hgp⟩ := hi

  let x : TempoJointSpace :=
    (c18Params S.a S.b S.u S.h S.R i.e,ζ)

  obtain ⟨he,hx⟩ :=
    hji S ζ hData.size

  have hScaled :
      ((i.e^2:ℝ):ℂ)*(I*gp i) =
        d17G B x := by

    rw [hgp,hz]

    exact d65_exterior_derivative_scaled
      S ζ he hData.equation
      (by simpa only [hz] using hHeight)
      (by simpa only [hz] using hRight)

  have H := hBall (mem_ball.mp hx)

  rw [hG0,← hScaled] at H

  exact H

end
end Nuttall.DeficitII
