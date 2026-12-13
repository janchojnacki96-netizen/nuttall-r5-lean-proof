import Nuttall.DeficitIIExteriorLiteralDerivative
import Nuttall.DeficitIIExteriorMultiplierCap
import Nuttall.DeficitIIExteriorRootNorm
import Nuttall.DeficitIICentralParameterLimit
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope

noncomputable section

/-- Horizontal transport of the literal phase
on both signed physical exterior wings.

The selected root is unchanged.
No exterior decay hypothesis. -/
theorem c35_shifted_phase_estimate
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ)

    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hbudget : 384*|S.a| ≤ e)

    (hχc : ContinuousOn χ (Icc (-S.b) S.b))
    (hL : χ (-S.b) = S.a)
    (hRχ : χ S.b = S.a)
    (hχ : ∀ y ∈ Ioo (-S.b) S.b,
      S.a < χ y)

    {σ t Δ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 < t)
    (hΔ : 0 ≤ Δ)
    (hΔcap : Δ ≤ min 1 t) :

    let φ :=
      c18LiteralPhi
        S.a S.b S.u S.h S.R lam e χ

    let w (ξ : ℝ) :=
      exteriorPhaseRayPoint
        (S.a+ξ) S.b σ t

    (t ≤ 1 →
      |(φ (w Δ)).re-(φ (w 0)).re| ≤
        40*Δ*Real.sqrt t) ∧

    (1 ≤ t →
      |(φ (w Δ)).re-(φ (w 0)).re| ≤
        40*Δ*t) := by

  intro φ w

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  have hR : 0 < S.R := by
    linarith only [S.R_box.1]

  have hs : S.R = S.u+S.h := by
    linarith only [S.u_eq]

  have hl : lam = S.h*(2/S.R+e) :=
    a18_lambda_eq S he

  have hsolve :
      2/S.R =
        1+e*(Real.log S.u+1-
          (9/4-2*Real.log 2)) := by
    simpa only [tempoSaddleC] using S.solve

  -- Exact literal complex derivative from C22.
  have hRate :=
    c22_horizontal_rate
      (χ := χ) (σ := σ)
      (t := t) (d := Δ)
      hu S.h_pos S.b_pos hR
      S.a_eq S.b_eq hs hl hsolve
      hσ ht hχc hL hRχ hχ

  let F (ξ : ℝ) :=
    curvedRoot S.a S.b χ (w ξ) *
      phaseM S.u S.h S.R e (w ξ)

  -- Complex extension of the horizontal
  -- parametrization. Its derivative is +1,
  -- independently of the wing sign σ.
  let W (z : ℂ) :=
    (S.a:ℂ)+z+
      ((σ*(S.b+t):ℝ):ℂ)*I

  have hW (ξ : ℝ) :
      W (ξ:ℂ) = w ξ := by
    unfold W w exteriorPhaseRayPoint
    push_cast
    ring

  have hWd (z : ℂ) :
      HasDerivAt W 1 z := by
    have H :=
      (hasDerivAt_id' z).const_add (S.a:ℂ)

    simpa only [W] using
      H.add_const (((σ*(S.b+t):ℝ):ℂ)*I)

  have hd (ξ : ℝ)
      (hξ : ξ ∈ Icc (0:ℝ) Δ) :
      HasDerivAt
        (fun r : ℝ => φ (w r))
        (F ξ) ξ := by

    have H :
        HasDerivAt φ (F ξ) (w ξ) :=
      hRate ξ hξ

    have HW : HasDerivAt φ (F ξ) (W (ξ : ℂ)) := by
      rw [hW ξ]
      exact H
    have H' := HW.comp (ξ : ℂ) (hWd (ξ : ℂ))

    have H'' := H'.comp_ofReal

    simpa only [
      Function.comp_def,hW,mul_one]
      using H''

  -- Reuse C32b and C33 without repeating
  -- any denominator or root-distance bounds.
  have hCap (ξ : ℝ)
      (hξ : ξ ∈ Icc (0:ℝ) Δ) :

      (t ≤ 1 → ‖F ξ‖ ≤
        40*Real.sqrt t) ∧

      (1 ≤ t → ‖F ξ‖ ≤ 40*t) := by

    have hξcap : ξ ≤ min 1 t :=
      hξ.2.trans hΔcap

    have hM :=
      c32_physical_shifted_multiplier_cap
        S he he1 hbudget
        hσ ht.le hξ.1

    obtain ⟨_,hSmall,hLarge⟩ :=
      c33_physical_shifted_root_norm
        S χ he1 hbudget
        hσ ht hξ.1 hξcap

    constructor

    · intro ht1

      unfold F
      rw [norm_mul]

      calc
        _ ≤ (4*Real.sqrt t)*10 :=
          mul_le_mul
            (hSmall ht1) hM
            (norm_nonneg _)
            (by positivity)

        _ = 40*Real.sqrt t := by ring

    · intro ht1

      unfold F
      rw [norm_mul]

      calc
        _ ≤ (4*t)*10 :=
          mul_le_mul
            (hLarge ht1) hM
            (norm_nonneg _)
            (by positivity)

        _ = 40*t := by ring

  -- One horizontal mean-value argument,
  -- reusable with either derivative envelope.
  have hTransport
      (C : ℝ)
      (hC : ∀ ξ ∈ Icc (0:ℝ) Δ,
        ‖F ξ‖ ≤ C) :

      |(φ (w Δ)).re-(φ (w 0)).re| ≤
        C*Δ := by

    have H :=
      norm_image_sub_le_of_norm_deriv_le_segment'
        (a := (0:ℝ)) (b := Δ)
        (f := fun r : ℝ => φ (w r))
        (f' := F)
        (C := C)
        (fun ξ hξ =>
          (hd ξ hξ).hasDerivWithinAt)
        (fun ξ hξ =>
          hC ξ (Ico_subset_Icc_self hξ))
        Δ ⟨hΔ,le_rfl⟩

    have hAbs :
        |(φ (w Δ)).re-(φ (w 0)).re| ≤
          ‖φ (w Δ)-φ (w 0)‖ := by
      simpa only [Complex.sub_re] using
        Complex.abs_re_le_norm
          (φ (w Δ)-φ (w 0))

    exact hAbs.trans
      (by simpa only [sub_zero] using H)

  constructor

  · intro ht1

    calc
      _ ≤ (40*Real.sqrt t)*Δ :=
        hTransport _ (fun ξ hξ =>
          (hCap ξ hξ).1 ht1)

      _ = 40*Δ*Real.sqrt t := by ring

  · intro ht1

    calc
      _ ≤ (40*t)*Δ :=
        hTransport _ (fun ξ hξ =>
          (hCap ξ hξ).2 ht1)

      _ = 40*Δ*t := by ring

end
end Nuttall.DeficitII
