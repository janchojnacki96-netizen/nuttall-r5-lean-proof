import Nuttall.DeficitIIShiftedPhaseEstimate
import Nuttall.DeficitIPhysicalPhaseExteriorRay
import Nuttall.DeficitIISignedEndpointMultiplier
import Nuttall.DeficitIICentralParameterLimit
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI
open Nuttall.DeficitI.PhaseGraphSlope

noncomputable section

private theorem c36_exteriorRay_sqrt_lower
    {b t : ℝ}
    (hb : 1 ≤ b)
    (hB : b ≤ 3)
    (ht : 0 ≤ t) :
    min (Real.sqrt t) 1 / 5 ≤
      Real.sqrt (t*(2*b+t))/(1+b+t) := by

  have hden : 0 < 1+b+t := by linarith

  by_cases ht1 : t ≤ 1

  · have hs : Real.sqrt t ≤ 1 := by
      simpa using Real.sqrt_le_sqrt ht1

    have hS :
        Real.sqrt t ≤
          Real.sqrt (t*(2*b+t)) := by
      apply Real.sqrt_le_sqrt
      have H :=
        mul_nonneg ht
          (show 0 ≤ 2*b+t-1 by linarith)
      nlinarith only [H]

    have hprod :
        Real.sqrt t*(1+b+t) ≤
          Real.sqrt t*5 :=
      mul_le_mul_of_nonneg_left
        (by linarith)
        (Real.sqrt_nonneg _)

    rw [min_eq_left hs]
    apply (le_div_iff₀ hden).2
    nlinarith only [hprod, hS]

  · have ht1' : 1 ≤ t := le_of_not_ge ht1

    have hs : 1 ≤ Real.sqrt t := by
      simpa using Real.sqrt_le_sqrt ht1'

    have hb0 : 0 ≤ b := by linarith

    have hS :
        t ≤ Real.sqrt (t*(2*b+t)) :=
      Real.le_sqrt_of_sq_le
        (by nlinarith only
          [mul_nonneg hb0 ht])

    rw [min_eq_right hs]
    apply (le_div_iff₀ hden).2
    linarith only [hS, hB, ht1']

/-- Recover the existing ray decay using
A19's linear signed budget instead of
the restrictive |a| ≤ 20*e^3 hypothesis.

Reuse the audited ray integration theorem. -/
theorem c36_original_ray_decay
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hbudget : 384*|S.a| ≤ e)
    {σ t : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 ≤ t) :

    (exteriorPhysicalPhase
      S.a S.b S.u S.h S.R lam e σ
      (exteriorPhaseRayPoint
        S.a S.b σ t)).re ≤

      -(e/480)*min (t^(3/2:ℝ)) t := by

  obtain ⟨_,hu2,hh2,hb1,hb3,_⟩ :=
    a19_saddle_box S he1 hbudget

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  have hR : 0 < S.R := by
    linarith only [S.R_box.1]

  have hR1 : 1 ≤ S.R := by
    linarith only [S.R_box.1]

  have hs : S.R = S.u+S.h := by
    linarith only [S.u_eq]

  have hl : lam = S.h*(2/S.R+e) :=
    a18_lambda_eq S he

  let W := exteriorPhaseRayPoint S.a S.b σ

  let Φ :=
    exteriorPhysicalPhase
      S.a S.b S.u S.h S.R lam e σ

  let F (x : ℝ) := (Φ (W x)).re

  let F₁ (x : ℝ) :=
    -Real.sqrt (x*(2*S.b+x)) *
      (phaseM S.u S.h S.R e (W x)).re

  have hFc : ContinuousOn F (Ici 0) := by

    intro x hx

    have hc : ContinuousAt W x := by
      unfold W exteriorPhaseRayPoint
      fun_prop

    have H :=
      exteriorPhysicalPhase_continuousAt_ray
        (a := S.a) (h := S.h) (R := S.R)
        (lam := lam) (ε := e)
        hu S.b_pos hx hσ

    exact
      (Complex.continuous_re.continuousAt.comp
        (H.comp (f := W) hc)).continuousWithinAt

  have hF₀ : F 0 = 0 := by
    unfold F Φ W
    rw [exteriorPhysicalPhase_tip_zero
      S.b_pos hσ, Complex.zero_re]

  have hD (x : ℝ) (hx : 0 < x) :
      HasDerivAt F (F₁ x) x :=
    exteriorPhysicalPhase_real_ray_deriv
      hu S.b_pos hx hσ hR
      S.a_eq S.b_eq hs hl

  have hder (x : ℝ) (hx : 0 < x) :
      F₁ x ≤ -(e/320)*
        min (Real.sqrt x) 1 := by

    have hre : (W x).re = S.a := by
      simp [W,exteriorPhaseRayPoint,
        Complex.mul_re]

    have him₀ : (W x).im = σ*(S.b+x) := by
      simp [W,exteriorPhaseRayPoint,
        Complex.mul_im]

    have him : |(W x).im| = S.b+x := by
      rw [him₀,abs_mul,
        abs_of_pos (add_pos S.b_pos hx)]

      rcases hσ with H | H <;> simp [H]

    -- The stronger, already audited A19
    -- signed multiplier lower bound.
    have hM :=
      a19_phaseM_re_vertical_lower_linear
        S.u_lower hu2 S.h_pos.le hh2
        hR1 he he1 S.a_eq hbudget
        (by linarith only [hb1,hx])
        hre him

    have hscale :
        e/(64*(1+(S.b+x))) =
          (e/64)/(1+S.b+x) := by
      rw [div_div]
      congr 2 <;> ring

    rw [hscale] at hM

    have hS :=
      c36_exteriorRay_sqrt_lower
        hb1 hb3 hx.le

    let Z := Real.sqrt (x*(2*S.b+x))

    have hZ : 0 ≤ Z :=
      Real.sqrt_nonneg _

    calc
      F₁ x ≤ -Z*((e/64)/(1+S.b+x)) :=
        mul_le_mul_of_nonpos_left hM
          (neg_nonpos.mpr hZ)

      _ = -(e/64)*(Z/(1+S.b+x)) := by ring

      _ ≤ -(e/64)*
          (min (Real.sqrt x) 1/5) :=
        mul_le_mul_of_nonpos_left hS
          (by linarith only [he])

      _ = _ := by ring

  have H :=
    exteriorRay_integrate_rate
      (f := F) (f' := F₁)
      (k := e/320)
      (by positivity)
      hF₀ hFc hD hder t ht

  change F t ≤ _
  exact H.trans_eq (by ring)

/-- Scalar absorption budget.

The threshold V*e^2 supplies both the
horizontal domain and the near-wing budget.
The far-wing budget is independent of t. -/
theorem c36_shift_budget
    (e D V t Δ : ℝ)
    (he : 0 < e)
    (he1 : e ≤ 1)
    (hD : 0 ≤ D)
    (hV1 : 1 ≤ V)
    (hV : 38400*D ≤ V)
    (hsmall : 38400*D*e^2 ≤ 1)
    (hΔ : 0 ≤ Δ)
    (hmove : Δ ≤ D*e^3)
    (htV : V*e^2 ≤ t) :

    0 < t ∧
    Δ ≤ min 1 t ∧

    (t ≤ 1 →
      40*Δ*Real.sqrt t ≤
        (e/960)*t^(3/2:ℝ)) ∧

    (1 ≤ t →
      40*Δ*t ≤ (e/960)*t) := by

  have hVp : 0 < V := by linarith

  have ht : 0 < t :=
    (mul_pos hVp (pow_pos he 2)).trans_le htV

  have hDt :
      38400*D*e^2 ≤ t :=
    (mul_le_mul_of_nonneg_right
      hV (sq_nonneg e)).trans htV

  have hmoveScaled :
      38400*Δ ≤ (38400*D*e^2)*e := by

    calc
      _ ≤ 38400*(D*e^3) :=
        mul_le_mul_of_nonneg_left
          hmove (by norm_num)
      _ = _ := by ring

  have hΔe : 38400*Δ ≤ e := by

    calc
      _ ≤ (38400*D*e^2)*e := hmoveScaled

      _ ≤ 1*e :=
        mul_le_mul_of_nonneg_right
          hsmall he.le

      _ = e := one_mul _

  have hΔte : 38400*Δ ≤ t*e :=
    hmoveScaled.trans
      (mul_le_mul_of_nonneg_right hDt he.le)

  have hte : t*e ≤ t :=
    mul_le_of_le_one_right ht.le he1

  have hΔcap : Δ ≤ min 1 t := by

    apply le_min

    · linarith only [hΔe,he1]

    · linarith only [hΔte,hte,hΔ]

  refine ⟨ht,hΔcap,?_,?_⟩

  · intro ht1

    have H : 40*Δ ≤ (e/960)*t := by
      linarith only [hΔte]

    calc
      _ ≤ ((e/960)*t)*Real.sqrt t :=
        mul_le_mul_of_nonneg_right
          H (Real.sqrt_nonneg _)

      _ = (e/960)*t^(3/2:ℝ) := by

        rw [show (3/2:ℝ) = 1+1/2 by norm_num,
          Real.rpow_add ht,
          Real.rpow_one,
          ← Real.sqrt_eq_rpow]

        ring

  · intro ht1

    have H : 40*Δ ≤ e/960 := by
      linarith only [hΔe]

    calc
      _ = (40*Δ)*t := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right H ht.le

/-- Decay on the actual shifted vertical,
for both signs, above V*e^2.

No integrability or global remainder
hypothesis is used. -/
theorem c36_physical_shifted_decay
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ)
    (xstar D V : ℝ)

    (he : 0 < e)
    (he1 : e ≤ 1)
    (hbudget : 384*|S.a| ≤ e)

    (hD : 0 ≤ D)
    (hV1 : 1 ≤ V)
    (hV : 38400*D ≤ V)
    (hsmall : 38400*D*e^2 ≤ 1)

    (hxs : 0 ≤ xstar)
    (hΔ : S.a ≤ xstar)
    (hmove : xstar-S.a ≤ D*e^3)

    (hχc : ContinuousOn χ (Icc (-S.b) S.b))
    (hL : χ (-S.b) = S.a)
    (hRχ : χ S.b = S.a)
    (hχ : ∀ y ∈ Ioo (-S.b) S.b,
      S.a < χ y)

    {σ t : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (htV : V*e^2 ≤ t) :

    let φ :=
      c18LiteralPhi
        S.a S.b S.u S.h S.R lam e χ

    let w :=
      exteriorPhaseRayPoint xstar S.b σ t

    (φ w).re ≤
      -(e/960)*min (t^(3/2:ℝ)) t ∧

    (c13Action e φ w).re ≤
      -(e/960)*min (t^(3/2:ℝ)) t := by

  intro φ w

  let Δ := xstar-S.a

  have hΔ₀ : 0 ≤ Δ :=
    sub_nonneg.mpr hΔ

  obtain ⟨ht,hΔcap,hNear,hFar⟩ :=
    c36_shift_budget
      e D V t Δ
      he he1 hD hV1 hV hsmall
      hΔ₀ hmove htV

  let w₀ :=
    exteriorPhaseRayPoint S.a S.b σ t

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  have hsolve :
      2/S.R =
        1+e*(Real.log S.u+1-
          (9/4-2*Real.log 2)) := by

    simpa only [tempoSaddleC] using S.solve

  -- Original ray decay, on the actual sheet.
  have hOld :=
    c36_original_ray_decay
      S he.le he1 hbudget hσ ht.le

  -- Keep the exact C22 period.
  have hPeriod :
      φ w₀ =
        exteriorPhysicalPhase
          S.a S.b S.u S.h S.R lam e σ w₀+
        ((σ:ℂ)+1)*(lam:ℂ)*(Real.pi:ℂ)*I :=

    c22_ray_value
      χ hu S.h_pos S.b_pos ht hσ
      S.a_eq S.b_eq hsolve

  have hCal :
      (φ w₀).re =
        (exteriorPhysicalPhase
          S.a S.b S.u S.h S.R lam e σ w₀).re := by

    rw [hPeriod]

    simp [Complex.add_re,Complex.mul_re,
      Complex.mul_im]

  have hOldLit :
      (φ w₀).re ≤
        -(e/480)*min (t^(3/2:ℝ)) t :=
    hCal.trans_le hOld

  -- C35: no repeated horizontal proof.
  have hShift :=
    c35_shifted_phase_estimate
      S χ he.le he1 hbudget
      hχc hL hRχ hχ
      hσ ht hΔ₀ hΔcap

  have hX : S.a+Δ = xstar := by
    unfold Δ
    ring

  have hTransport :
      (t ≤ 1 →
        |(φ w).re-(φ w₀).re| ≤
          40*Δ*Real.sqrt t) ∧

      (1 ≤ t →
        |(φ w).re-(φ w₀).re| ≤
          40*Δ*t) := by

    simpa only [hX,add_zero] using hShift

  have hDecay :
      (φ w).re ≤
        -(e/960)*min (t^(3/2:ℝ)) t := by

    by_cases H : t ≤ 1

    · have hpow : t^(3/2:ℝ) ≤ t := by

        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge
            ht H
            (by norm_num : (1:ℝ) ≤ 3/2)

      rw [min_eq_left hpow] at hOldLit ⊢

      have hErr :=
        (le_abs_self
          ((φ w).re-(φ w₀).re)).trans
            (hTransport.1 H)

      have hAbsorb := hNear H

      linarith only [hOldLit,hErr,hAbsorb]

    · have H₁ : 1 ≤ t :=
        le_of_not_ge H

      have hpow : t ≤ t^(3/2:ℝ) := by

        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le
            H₁
            (by norm_num : (1:ℝ) ≤ 3/2)

      rw [min_eq_right hpow] at hOldLit ⊢

      have hErr :=
        (le_abs_self
          ((φ w).re-(φ w₀).re)).trans
            (hTransport.2 H₁)

      have hAbsorb := hFar H₁

      linarith only [hOldLit,hErr,hAbsorb]

  refine ⟨hDecay,?_⟩

  -- The second-mode action only adds
  -- a nonpositive real contribution.
  have hwre : w.re = xstar := by
    simp [w,exteriorPhaseRayPoint,
      Complex.mul_re]

  have hB : 0 ≤ 2*Real.log 2*e := by
    have H :=
      Real.log_nonneg
        (by norm_num : (1:ℝ) ≤ 2)
    positivity

  unfold c13Action

  rw [Complex.sub_re,
    Complex.re_ofReal_mul,hwre]

  exact
    (sub_le_self _
      (mul_nonneg hB hxs)).trans hDecay

end
end Nuttall.DeficitII
