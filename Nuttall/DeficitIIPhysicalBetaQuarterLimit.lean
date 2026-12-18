import Nuttall.DeficitIIPhysicalBetaGap
import Nuttall.DeficitIIPhysicalBetaLogReflection
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedQuarterRoot
open scoped ComplexConjugate Topology

noncomputable section

local notation "B" => (2*Real.log 2)

/-- Remove the singular epsilon denominator
using the exact C18 stationary equation. -/
theorem d64_exterior_quarter_ratio
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ)
    (ζ : ℂ)
    (he : 0 < e)

    (hstat :
      ζ*tempoSaddleH
        S.a S.b S.u S.h S.R e (ζ^2) =
          ((B*e:ℝ):ℂ))

    (hw : S.b < (c18W S.a S.b ζ).im) :

    let w := c18W S.a S.b ζ

    ‖Complex.exp (d62ExteriorLog S.a S.b w)‖^2/e =
      B /
        (‖tempoSaddleH
          S.a S.b S.u S.h S.R e (ζ^2)‖ *
          Real.sqrt ‖2*(S.b:ℂ)+ζ^2‖) := by

  intro w

  let γ := curvedGamma S.a S.b χ w
  let H := tempoSaddleH S.a S.b S.u S.h S.R e

  have hB : 0 < B := c10_B_pos

  have hA : w ≠ cartPoint S.a S.b := by
    intro h
    have J := congrArg Complex.im h
    rw [cartPoint_im] at J
    linarith only [J,hw]

  have hAm : w ≠ cartPoint S.a (-S.b) := by
    intro h
    have J := congrArg Complex.im h
    rw [cartPoint_im] at J
    linarith only [J,hw,S.b_pos]

  have hGapPos :
      0 < ‖w-cartPoint S.a (-S.b)‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hAm)

  have hMove :
      w-cartPoint S.a S.b = I*ζ^2 := by
    dsimp [w,c18W]
    ring

  -- Exact fourth power of the actual branch.
  have hFourth :
      ‖γ‖^4 =
        ‖ζ‖^2/‖w-cartPoint S.a (-S.b)‖ := by

    have J :=
      congrArg (fun x : ℂ => ‖x‖)
        (curvedGamma_fourth
          (χ:=χ) hA hAm)

    rw [norm_pow,cutRatio,norm_div,
      hMove,norm_mul,Complex.norm_I,
      one_mul,norm_pow] at J

    exact J

  have hSquare :
      (‖γ‖^2 *
        Real.sqrt ‖w-cartPoint S.a (-S.b)‖)^2 =
          ‖ζ‖^2 := by

    calc
      _ = ‖γ‖^4 *
          ‖w-cartPoint S.a (-S.b)‖ := by

        rw [mul_pow,
          Real.sq_sqrt (norm_nonneg _)]

        ring

      _ = _ := by
        rw [hFourth,
          div_mul_cancel₀ _ hGapPos.ne']

  have hRoot :
      ‖γ‖^2 *
        Real.sqrt ‖w-cartPoint S.a (-S.b)‖ =
          ‖ζ‖ := by

    have J := congrArg Real.sqrt hSquare

    rw [Real.sqrt_sq (by positivity),
      Real.sqrt_sq (norm_nonneg ζ)] at J

    exact J

  -- Exact modulus of the stationary equation.
  have hStatNorm :
      ‖ζ‖*‖H (ζ^2)‖ = B*e := by

    have J :=
      congrArg (fun x : ℂ => ‖x‖) hstat

    rw [norm_mul,Complex.norm_real,
      Real.norm_eq_abs,
      abs_of_pos (mul_pos hB he)] at J

    exact J

  have hHpos : 0 < ‖H (ζ^2)‖ := by
    by_contra! hh

    have hzero : ‖H (ζ^2)‖ = 0 :=
      le_antisymm hh (norm_nonneg _)

    rw [hzero,mul_zero] at hStatNorm

    exact (mul_pos hB he).ne' hStatNorm.symm

  have hExp :
      Complex.exp (d62ExteriorLog S.a S.b w) =
        γ :=
    (d62_exterior_log_pair
      (χ:=χ) S.b_pos hw).1

  have hGap :
      ‖w-cartPoint S.a (-S.b)‖ =
        ‖2*(S.b:ℂ)+ζ^2‖ := by

    have J :
        w-cartPoint S.a (-S.b) =
          I*(2*(S.b:ℂ)+ζ^2) := by

      dsimp [w,c18W,cartPoint]
      push_cast
      ring

    rw [J,norm_mul,Complex.norm_I,one_mul]

  change
    ‖Complex.exp (d62ExteriorLog S.a S.b w)‖^2/e =
      B/(‖H (ζ^2)‖ *
        Real.sqrt ‖2*(S.b:ℂ)+ζ^2‖)

  rw [hExp,← hGap]

  apply (eq_div_iff
    (mul_pos hHpos
      (Real.sqrt_pos.2 hGapPos)).ne').2

  calc
    _ =
        (‖γ‖^2 *
          Real.sqrt ‖w-cartPoint S.a (-S.b)‖) *
            ‖H (ζ^2)‖/e := by ring

    _ = B := by
      rw [hRoot,hStatNorm]
      field_simp [he.ne']

/-- C10's first primitive asymptotic, uniformly
on the exact D60 filter.

Use the original A52 stationary point and
D62 logarithmic lift. No new saddle selection. -/
theorem d64_physical_beta_quarter_limit
    (t₀ : ℝ)
    (center : ℕ → Fin 5 → ℝ)
    (W : ℕ → ℝ)

    (hW : ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,
        W q = tempoPhysicalW q hq t₀)

    (z v g : D60WindowPoint t₀ center → ℂ)

    (hActual :

      ∀ᶠ i in d60WindowFilter t₀ center,

        ∃ (S : TempoA16Saddle
              i.e (d61RankParameter W i))
          (χ : ℝ → ℝ)
          (ζ : ℂ),

          A52StationaryData S χ ζ B ∧

          z i = c18W S.a S.b ζ ∧
          v i = conj (z i) ∧

          S.b < (z i).im ∧

          g i =
            d62ExteriorLog S.a S.b (z i)) :

    Tendsto
      (fun i => ‖Complex.exp (g i)‖^2/i.e)
      (d60WindowFilter t₀ center)
      (𝓝 (B/2)) := by

  -- Regular expression in the squared
  -- joint coordinate of D25/D31.
  let J (x : TempoJointSpace) : ℂ :=
    2*x.1 1+x.2

  let F (x : TempoJointSpace) : ℝ :=
    B/(‖tempoJointH x‖ *
      Real.sqrt ‖J x‖)

  have hH0 : tempoJointH tempoJointBase = 1 := by

    have hs : Real.sqrt (2*(2:ℝ)) = 2 := by
      norm_num

    have H := tempoJointH_literal 0 2 1 1 2 0 0

    rw [tempoSaddleH_limit_value] at H

    simpa [tempoJointBase,hs] using H

  have hJ0 : J tempoJointBase = 4 := by
    norm_num [J,tempoJointBase]

  have hSqrt4 : Real.sqrt 4 = 2 := by

    rw [show (4:ℝ) = 2^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

  have hDen0 :
      ‖tempoJointH tempoJointBase‖ *
        Real.sqrt ‖J tempoJointBase‖ = 2 := by

    rw [hH0,hJ0,norm_one,
      one_mul,
      show ‖(4:ℂ)‖ = (4:ℝ) by norm_num,
      hSqrt4]

  have hF0 : F tempoJointBase = B/2 := by
    unfold F
    rw [hDen0]

  have hJcont : Continuous J := by

    have h1 :
        Continuous
          (fun x : TempoJointSpace => x.1 1) :=
      (continuous_apply (1:Fin 7)).comp
        continuous_fst

    exact
      (continuous_const.mul h1).add
        continuous_snd

  have hSqrt :
      Continuous
        (fun x : TempoJointSpace =>
          Real.sqrt ‖J x‖) :=
    Real.continuous_sqrt.comp hJcont.norm

  have hFcont : ContinuousAt F tempoJointBase := by

    unfold F

    exact continuousAt_const.div
      (tempoJointH_analytic.continuousAt.norm.mul
        hSqrt.continuousAt)
      (by rw [hDen0]; norm_num)

  apply Metric.tendsto_nhds.mpr

  intro η hη

  obtain ⟨r,hr,hBall⟩ :=
    Metric.continuousAt_iff.mp hFcont η hη

  -- D25: the same joint neighborhood underlying
  -- the D31 multiplier and A49 displacement bounds.
  have hJoint :

      ∀ᶠ i in d60WindowFilter t₀ center,

        ∀ (S : TempoA16Saddle
              i.e (d61RankParameter W i))
          (ζ : ℂ),

          (7/16:ℝ)*‖ζ‖ ≤
            ‖((B*i.e:ℝ):ℂ)‖ →

          0 < i.e ∧

          (c18Params
            S.a S.b S.u S.h S.R i.e,ζ^2)
              ∈ ball tempoJointBase r := by

    unfold d60WindowFilter

    apply Filter.eventually_comap.mpr

    filter_upwards [

      eventually_tempo_mesh_le_cubic t₀,

      eventually_a56_five_rank_indices
        t₀ W hW,

      eventually_d25_physical_joint_ball
        t₀ (2*B^2) B r
        (by positivity) c10_B_pos hr]

      with q Hmesh Hrank H25

    intro i hi S ζ hsize

    subst q

    let e₀ := d60Eps0 i

    have hmove :
        |i.e-center i.q i.j| ≤ 10/(i.q:ℝ) :=
      abs_le.mpr
        ⟨by linarith only [i.window.1],
         by linarith only [i.window.2]⟩

    have hclose :
        |i.e-e₀| ≤ (2*B^2+1)*e₀^3 := by

      calc
        _ =
            |(i.e-center i.q i.j)+
              (center i.q i.j-e₀)| := by
          congr 1 <;> ring

        _ ≤ |i.e-center i.q i.j|+
              |center i.q i.j-e₀| :=
          abs_add_le _ _

        _ ≤ e₀^3+2*B^2*e₀^3 :=
          add_le_add
            (hmove.trans (Hmesh i.hq))
            i.close

        _ = _ := by ring

    have hnear :
        |d61RankParameter W i-
          (1+e₀*tempoA16CentralU e₀)|
            ≤ 10/(i.q:ℝ) := by

      exact (Hrank i.hq i.j).2.1.trans
        (div_le_div_of_nonneg_right
          (by norm_num) (by positivity))

    obtain ⟨he,_,_,Hall⟩ :=
      H25 i.hq i.e (d61RankParameter W i)
        hclose hnear

    exact ⟨he,(Hall S ζ hsize).2.2⟩

  filter_upwards [hActual,hJoint] with i hi hji

  obtain ⟨S,χ,ζ,hData,hz,hv,hHeight,hg⟩ :=
    hi

  let x : TempoJointSpace :=
    (c18Params S.a S.b S.u S.h S.R i.e,ζ^2)

  obtain ⟨he,hx⟩ :=
    hji S ζ hData.size

  have hw : S.b < (c18W S.a S.b ζ).im := by
    simpa only [hz] using hHeight

  have hRatio :
      ‖Complex.exp (g i)‖^2/i.e = F x := by

    rw [hg,hz,
      d64_exterior_quarter_ratio
        S χ ζ he hData.equation hw]

    dsimp only [F,J,x]

    have hHs : tempoJointH (c18Params S.a S.b S.u S.h S.R i.e, ζ^2) =
        tempoSaddleH S.a S.b S.u S.h S.R i.e (ζ^2) :=
      tempoJointH_literal S.a S.b S.u S.h S.R i.e (ζ^2)
    rw [hHs]
    simp [c18Params]

  have H := hBall (mem_ball.mp hx)

  rw [hF0,← hRatio] at H

  exact H

end
end Nuttall.DeficitII
