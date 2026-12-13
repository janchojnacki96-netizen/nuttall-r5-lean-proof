import Nuttall.DeficitIIShiftedExteriorDecay
import Nuttall.DeficitIICentralLiteralMass
import Nuttall.DeficitIIMiddleNormalizedBudget
import Nuttall.DeficitIIFirstModeRawTails
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section

def c38IntermediateSet (b e V : ℝ) : Set ℝ :=
  {y | V*e^2 ≤ |y|-b ∧ |y|-b ≤ 1}

def c38Rate (V : ℝ) : ℝ :=
  V^(3/2:ℝ)/960

def c38AmplitudeCap (D : ℝ) : ℝ :=
  ‖c12Normalizer‖ *
    (36*(D+5)^(7/4:ℝ))

/-- The actual two intermediate wings.

Retain the full V^(3/2) gain in the exponent.
No far-wing or near-ring assumptions. -/
theorem c38_intermediate_literal_mass
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (χ : ℝ → ℝ)
    (xstar c D V : ℝ)

    (hq : 0 < q)
    (he : 0 < e)
    (he1 : e ≤ 1)
    (hc : 0 < c)
    (hbudget : 384*|S.a| ≤ e)

    (hD : 0 ≤ D)
    (hV1 : 1 ≤ V)
    (hV : 38400*D ≤ V)
    (hsmall : 38400*D*e^2 ≤ 1)

    (hxstar : c*e^3 ≤ xstar)
    (hgap : S.a+e^6 ≤ xstar)
    (hmove : xstar-S.a ≤ D*e^3)
    (hlarge : 32 ≤ 4*(q:ℝ)*c*e^4)

    (hχc : ContinuousOn χ (Icc (-S.b) S.b))
    (hL : χ (-S.b) = S.a)
    (hRχ : χ S.b = S.a)
    (hχ : ∀ y ∈ Ioo (-S.b) S.b,
      S.a < χ y) :

    let φ :=
      c18LiteralPhi
        S.a S.b S.u S.h S.R lam e χ

    let ν :=
      c14GlobalDensity q e S.b xstar χ
        (c18LiteralG
          S.a S.b S.u S.h S.R lam e χ)
        (calibratedMellinLevel
          S.a S.u S.h S.R lam e)

    let U := c38IntermediateSet S.b e V

    AEStronglyMeasurable ν
      (volume.restrict U) →

    IntegrableOn ν U volume ∧

    c8AbsMass volume ν U ≤
      (9*c38AmplitudeCap D) *
        Real.exp
          (-c38Rate V*(q:ℝ)*e^4) := by

  intro φ ν U hMeas

  obtain ⟨ha,_,_,_,hb3,_⟩ :=
    a19_saddle_box S he1 hbudget

  have hV0 : 0 ≤ V := by
    linarith only [hV1]

  have hxs : 0 ≤ xstar :=
    (show 0 ≤ c*e^3 by positivity).trans
      hxstar

  have hΔ : S.a ≤ xstar := by
    linarith only [hgap,pow_nonneg he.le 6]

  have hlo : χ (-S.b)+e^6 ≤ xstar := by
    rwa [hL]

  have hhi : χ S.b+e^6 ≤ xstar := by
    rwa [hRχ]

  have he3 : e^3 ≤ 1 := by
    simpa using
      pow_le_pow_left₀ he.le he1 3

  have hxsHi : xstar ≤ D+1 := by
    have H :=
      mul_le_of_le_one_right hD he3
    linarith only [hmove,H,(abs_le.mp ha).2]

  have hPow :
      (e^2)^(3/2:ℝ) = e^3 := by
    calc
      _ = (e^(2:ℝ))^(3/2:ℝ) := by
        rw [Real.rpow_two]
      _ = e^(2*(3/2):ℝ) :=
        (Real.rpow_mul he.le _ _).symm
      _ = e^(3:ℝ) := by norm_num
      _ = e^3 := Real.rpow_natCast e 3

  have hU : MeasurableSet U := by

    change MeasurableSet
      ({y : ℝ | V*e^2 ≤ |y|-S.b} ∩
       {y : ℝ | |y|-S.b ≤ 1})

    exact
      (isClosed_le continuous_const
        (continuous_abs.sub continuous_const)
      ).measurableSet.inter
      (isClosed_le
        (continuous_abs.sub continuous_const)
        continuous_const).measurableSet

  -- A slightly enlarged interval avoids
  -- endpoint measure bookkeeping.
  have hsub : U ⊆ Ioc (-5:ℝ) 4 := by
    intro y hy

    change V*e^2 ≤ |y|-S.b ∧
      |y|-S.b ≤ 1 at hy

    have H : |y| ≤ 4 := by
      linarith only [hy.2,hb3]

    exact ⟨by linarith [(abs_le.mp H).1],
      (abs_le.mp H).2⟩

  let A := c38AmplitudeCap D
  let k := c38Rate V
  let E := Real.exp (-k*(q:ℝ)*e^4)

  have hA : 0 ≤ A := by
    unfold A c38AmplitudeCap
    exact mul_nonneg (norm_nonneg _)
      (mul_nonneg (by norm_num)
        (Real.rpow_nonneg
          (by linarith only [hD]) _))

  have hpoint : ∀ y ∈ U, ‖ν y‖ ≤ A*E := by

    intro y hy

    change V*e^2 ≤ |y|-S.b ∧
      |y|-S.b ≤ 1 at hy

    let t := |y|-S.b
    let w := cartPoint xstar y

    have htV : V*e^2 ≤ t := hy.1
    have ht1 : t ≤ 1 := hy.2

    have ht : 0 < t :=
      (mul_pos
        (by linarith only [hV1])
        (pow_pos he 2)).trans_le htV

    have hyb : S.b < |y| := by
      unfold t at ht
      linarith only [ht]

    have hpt :=
      correctionPoint_eq_vertical_outside
        S.b_pos.le hlo hhi hyb

    have hτ :=
      c14_exterior_deriv_zero
        S.b_pos.le hlo hhi hyb

    have hbt : S.b+t = |y| := by
      unfold t
      ring

    have hSign :
        ∃ σ : ℝ,
          (σ = 1 ∨ σ = -1) ∧
          σ*(S.b+t) = y := by

      by_cases H : 0 ≤ y

      · exact ⟨1,Or.inl rfl,
          by simp [hbt,abs_of_nonneg H]⟩

      · exact ⟨-1,Or.inr rfl,
          by simp [hbt,
            abs_of_nonpos (le_of_not_ge H)]⟩

    obtain ⟨σ,hσ,hσy⟩ := hSign

    have hRay :
        exteriorPhaseRayPoint
          xstar S.b σ t = w := by

      apply Complex.ext <;>
        simp [exteriorPhaseRayPoint,w,
          Complex.mul_re,Complex.mul_im,hσy]

    -- Literal action decay, from C36.
    have hDecay :=
      (c36_physical_shifted_decay
        S χ xstar D V
        he he1 hbudget
        hD hV1 hV hsmall
        hxs hΔ hmove
        hχc hL hRχ hχ
        hσ htV).2

    have hpow : t^(3/2:ℝ) ≤ t := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge
          ht ht1
          (by norm_num : (1:ℝ) ≤ 3/2)

    rw [min_eq_left hpow,hRay] at hDecay

    -- Keep V in the exponent.
    have hT :
        V^(3/2:ℝ)*e^3 ≤ t^(3/2:ℝ) := by

      have H :=
        Real.rpow_le_rpow
          (mul_nonneg hV0 (sq_nonneg e))
          htV
          (by norm_num : (0:ℝ) ≤ 3/2)

      rwa [Real.mul_rpow hV0 (sq_nonneg e),
        hPow] at H

    have hPhase :
        (c13Action e φ w).re ≤ -k*e^4 := by

      calc
        _ ≤ -(e/960)*t^(3/2:ℝ) :=
          hDecay

        _ ≤ -(e/960)*
            (V^(3/2:ℝ)*e^3) :=
          mul_le_mul_of_nonpos_left hT
            (by linarith only [he])

        _ = _ := by
          unfold k c38Rate
          ring

    have hY : |y| ≤ 4 := by
      linarith only [hb3,ht1,hbt]

    have hW : ‖w‖ ≤ D+5 := by

      have H :=
        c23_cart_distance 0 xstar y 0

      simp only [
        show cartPoint 0 0 = 0 by simp [cartPoint],
        sub_zero,abs_of_nonneg hxs] at H

      change ‖cartPoint xstar y‖ ≤ _
      linarith only [H,hxsHi,hY]

    have hAmp :=
      c29_amplitude_cap
        hq he hc hxstar
        (show xstar ≤ w.re by simp [w])
        hW hlarge

    have hExp :
        Real.exp
          ((q:ℝ)*(c13Action e φ w).re)
        ≤ E := by

      unfold E
      apply Real.exp_le_exp.mpr

      calc
        _ ≤ (q:ℝ)*(-k*e^4) :=
          mul_le_mul_of_nonneg_left
            hPhase (by positivity)
        _ = _ := by ring

    -- Exact tangent on the vertical:
    -- the derivative of correctionX is zero.
    have hNorm :
        ‖ν y‖ =
          (‖c12Normalizer‖ *
            ‖c13Amplitude q e w 0‖) *
          Real.exp
            ((q:ℝ)*(c13Action e φ w).re) := by

      unfold ν

      rw [c29_density_norm,hpt,hτ]

      simp only [
        Complex.ofReal_zero,zero_add,
        Complex.norm_I,one_mul]

      rfl

    rw [hNorm]

    exact mul_le_mul
      (mul_le_mul_of_nonneg_left
        hAmp (norm_nonneg _))
      hExp (Real.exp_pos _).le hA

  -- Reuse C19c rather than another
  -- finite-interval integration proof.
  obtain ⟨hI,hMass⟩ :=
    c19_bounded_piece_integral
      ν U (-5) 4 (A*E)
      (by norm_num)
      (mul_nonneg hA (Real.exp_pos _).le)
      hU hsub hMeas hpoint

  refine ⟨hI,hMass.trans_eq ?_⟩

  unfold A E k
  ring

/-- Explicit cubic budget for the exponential
in the already verified q^(-1/5) scale. -/
theorem c38_exp_cubic
    {k s : ℝ}
    (hk : 0 < k)
    (hs : 0 < s) :

    Real.exp (-k/s) ≤
      (6/k^3)*s^3 := by

  have H :=
    polynomial_exp_invSq
      (k := k) (y := 1/s)
      hk (one_div_pos.mpr hs) 1

  norm_num [Nat.factorial] at H

  calc
    _ =
        s*((1/s)*
          Real.exp (-(k*(1/s)))) := by

      rw [show -(k*(1/s)) = -k/s by ring]

      field_simp [hs.ne'] <;> ring

    _ ≤ s*((6/k^3)/(1/s)^2) := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      simpa only [one_div, div_eq_mul_inv, one_mul, inv_pow, inv_inv] using H

    _ = _ := by
      field_simp [hs.ne',hk.ne'] <;> ring

end
end Nuttall.DeficitII
