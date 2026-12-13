import Nuttall.DeficitIISamePairActualExterior
import Nuttall.DeficitIILiteralFullFredholm
import Nuttall.DeficitIIPhysicalTime
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- The actual gauged polynomial family
    entering the finite Fredholm formula.

    The contour is precisely the one used
    by a51CentralDensity. -/
def a67GaugeFamily
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q p : ℕ)
    (χ : ℝ → ℝ)
    (z : ℂ) :
    Fin p → ℝ → ℂ :=

  let w := c18W S.a S.b z

  let γ :=
    correctionPoint S.b w.re e χ

  let G :=
    c18LiteralG
      S.a S.b S.u S.h S.R lam e χ

  let ell :=
    calibratedMellinLevel
      S.a S.u S.h S.R lam e

  fun i y =>
    tempoPhaseScalar q G ell (γ y) *
      (γ y)^i.val

/-- Actual weighted-moment integrability
    for C52.

    Use exact gauge cancellation and B10,
    rather than weakening the raw tail
    into a polynomial bound.

    The saddle, graph and root are supplied.
    No kernel identity is assumed. -/
theorem eventually_a67_literal_gauged_moments
    (t₀ M : ℝ)
    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M) :

    let B := 2*Real.log 2
    let c := B^2/2
    let D := 3*B^2

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q)
        (ec e : ℝ),

        let e₀ :=
          tempoPhysicalEps q hq t₀

        |ec-e₀| ≤ M*e₀^3 →

        e ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        ∀ {lam δ m X J d U : ℝ}

          (S : TempoA16Saddle e lam)
          (χ : ℝ → ℝ)
          (z : ℂ),

          0 ≤ J →

          A44PhysicalCutData
            S χ δ m X J d U →

          C28SaddleRoom
            S (c18W S.a S.b z).re c D →

          A65ExteriorData S q χ z →

          ∀ (p : ℕ),

            let w := c18W S.a S.b z

            let ν :=
              a51CentralDensity S q χ w

            let F :=
              a67GaugeFamily S q p χ z

            ∀ i j : Fin p,

              Integrable
                (fun y : ℝ =>
                  (ν y*F i y)*F j y)
                volume := by

  intro B c D

  have hB : 0 < B := by
    unfold B
    exact mul_pos (by norm_num)
      (Real.log_pos (by norm_num))

  have hc : 0 < c := by
    unfold c
    positivity

  filter_upwards [

    eventually_tempo_tuning_window_physical
      t₀ M ht₀ hM,

    eventually_a58_gaussian_window_guards
      t₀ M c ht₀ hM hc

    ] with q HPhys H58

  intro hq ec e e₀
    hcenter hwin
    lam δ m X J d U
    S χ z hJ hCut hRoom hExt
    p w ν F i j

  obtain ⟨he,_,_,hE⟩ :=
    HPhys hq ec e hcenter hwin

  obtain ⟨_,_,_,hLarge,_⟩ :=
    H58 hq ec e hcenter hwin

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  -- A65 supplies endpoint room on
  -- exactly the same stationary abscissa.

  obtain ⟨_,hGap,_,_,_,_,_,_⟩ :=
    hExt

  -- Recover the guarded Dirichlet line
  -- needed by B10.

  have hguard :
      128 ≤ (4*(q:ℝ)*e)*w.re := by

    have H :=
      mul_le_mul_of_nonneg_left
        hRoom.lower
        (show 0 ≤ 4*(q:ℝ)*e
          by positivity)

    nlinarith only [H,hLarge]

  have hlo :
      χ (-S.b)+e^6 ≤ w.re := by

    rw [hCut.ends.1]
    exact hGap

  have hhi :
      χ S.b+e^6 ≤ w.re := by

    rw [hCut.ends.2]
    exact hGap

  -- Literal physical time.
  -- No second epsilon is selected.

  let t := tempoPhysicalTime q e

  let hX :
      0 < Real.pi*Real.exp (4*t) :=
    mul_pos Real.pi_pos
      (Real.exp_pos _)

  have hEps :
      (mellinW q
        (Real.pi*Real.exp (4*t))
        hq hX)⁻¹ = e := by

    simpa only [
      tempoPhysicalEps,
      tempoPhysicalW,
      one_div,t] using hE

  -- Use the actual stationary abscissa
  -- as the auxiliary straight B10 line.
  -- Only integrability is consumed.

  let xmax :=
    max w.re (X+e^6)

  let L : NNReal := ⟨J,hJ⟩

  have hmax : w.re ≤ xmax :=
    le_max_left _ _

  have hcap :
      ∀ y ∈ Icc (-S.b) S.b,
        χ y+e^6 ≤ xmax := by

    intro y hy

    calc
      _ ≤ X+e^6 :=
        by
          have hx := (hCut.level_depth y hy).1.2
          linarith

      _ ≤ xmax :=
        le_max_right _ _

  have hLip :
      ∀ u ∈ Icc (-S.b) S.b,
        ∀ v ∈ Icc (-S.b) S.b,
          |χ u-χ v| ≤ (L:ℝ)*|u-v| := by

    intro u hu v hv

    exact hCut.lip v hv u hu

  -- Existing B10 absolute integrability
  -- for EVERY monomial degree.

  have HB10 :=
    tempo_B10_normalized
      hq t hX
      (b := S.b)
      (χ := χ)
      (L := L)
      (x₀ := w.re)
      (xstar := w.re)
      (xmax := xmax)
      S.b_pos.le le_rfl hmax

  simp only [hEps] at HB10

  let γ :=
    correctionPoint S.b w.re e χ

  let τ : ℝ → ℂ :=
    fun y =>
      ((deriv
        (correctionX S.b w.re e χ)
        y : ℝ) : ℂ)+I

  let G :=
    c18LiteralG
      S.a S.b S.u S.h S.R lam e χ

  let ell :=
    calibratedMellinLevel
      S.a S.u S.h S.R lam e

  let σ :=
    tempoPhaseScalar q G ell

  let ρ :=
    tempoContourDensity γ τ
      (tempoB9Weight q (4*(q:ℝ)*e) e)

  have hRaw (n : ℕ) :
      Integrable
        (fun y : ℝ => (γ y)^n*ρ y)
        volume :=

    (HB10 hguard hcap hLip
      hlo hhi n).1

  -- EXACT gauge identity.
  -- Includes the same tangent and
  -- the same 1/(2*pi*i) normalization.

  have hGauge (y : ℝ) :
      ρ y = (σ (γ y))^2*ν y :=
    tempo_phase_density_eq
      q (4*(q:ℝ)*e) e
      G ell γ τ y

  -- Cancel the two actual phase scalars
  -- against the physical Fredholm density.

  refine (hRaw (i.val+j.val)).congr ?_

  exact Filter.Eventually.of_forall
    (fun y => by

      change
        (γ y)^(i.val+j.val)*ρ y =

          (ν y*
            (σ (γ y)*(γ y)^i.val))*
            (σ (γ y)*(γ y)^j.val)

      rw [hGauge y,pow_add]

      ring)

end
end Nuttall.DeficitII
