import Nuttall.DeficitIILiteralGaussianApplication
import Nuttall.DeficitIIPhysicalBetaLogReflection
import Nuttall.DeficitIISaddleWindowMass
import Nuttall.DeficitIIBetaCancellation
import Nuttall.DeficitIIPhysicalBetaSzegoReflection
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory

noncomputable section

/-- Curvature replacement affects the Taylor
remainder, independently of any kernel error. -/
theorem d73_curvature_remainder
    (q : ℕ) (e : ℝ)
    (φ : ℂ → ℂ)
    (w Q Q₀ : ℂ)
    (W ρ₀ Δ : ℝ)
    (hΔ : 0 ≤ Δ)
    (hQ : ‖Q-Q₀‖ ≤ Δ)
    (u : ℝ)
    (hu : |u| ≤ W)

    (hR :
      ‖c13Remainder q e φ w
        ((q:ℂ)*Q₀/2) u‖ ≤ ρ₀) :

    ‖c13Remainder q e φ w
      ((q:ℂ)*Q/2) u‖ ≤
        ρ₀+(q:ℝ)*Δ*W^2/2 := by

  have hEq :
      c13Remainder q e φ w
        ((q:ℂ)*Q/2) u =

      c13Remainder q e φ w
        ((q:ℂ)*Q₀/2) u +

      ((q:ℂ)*(Q-Q₀)/2)*(u:ℂ)^2 := by

    unfold c13Remainder
    ring

  have hCoef :
      (q:ℝ)*‖Q-Q₀‖/2 ≤
        (q:ℝ)*Δ/2 :=

    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        hQ (Nat.cast_nonneg q))
      (by norm_num)

  have hErr :
      ‖((q:ℂ)*(Q-Q₀)/2)*(u:ℂ)^2‖ ≤
        (q:ℝ)*Δ*W^2/2 := by

    rw [norm_mul,norm_div,norm_mul,
      Complex.norm_natCast,
      show ‖(2:ℂ)‖ = (2:ℝ) by norm_num,
      Complex.norm_pow,
      Complex.norm_real,Real.norm_eq_abs]

    calc
      _ ≤ ((q:ℝ)*Δ/2)*W^2 :=
        mul_le_mul hCoef
          (pow_le_pow_left₀
            (abs_nonneg u) hu 2)
          (sq_nonneg _)
          (by positivity)

      _ = _ := by ring

  rw [hEq]

  exact (norm_add_le _ _).trans
    (add_le_add hR hErr)

/-- The actual literal mass at the supplied
physical saddle, multiplied by its actual
diagonal kernel.

D72 supplies only the exact normalization.
C13 controls the mass error.
C11 controls only the diagonal kernel error. -/
theorem d73_physical_mass_diagonal_error
    {e lam : ℝ}

    (q : ℕ)
    (hq : 0 < q)

    (S : TempoA16Saddle e lam)
    (f : ℝ → ℝ)
    (ζ : ℂ)

    (Kactual : ℂ → ℂ → ℂ)
    (Q₀ : ℂ)

    (η ρ₀ Δ θ : ℝ)
    (hη : 0 ≤ η)
    (hρ₀ : 0 ≤ ρ₀)
    (hΔ : 0 ≤ Δ)
    (hθ : 0 ≤ θ) :

    let B := 2*Real.log 2

    let w := c18W S.a S.b ζ

    let φ :=
      c18LiteralPhi
        S.a S.b S.u S.h S.R lam e f

    let H :=
      tempoSaddleH
        S.a S.b S.u S.h S.R e

    -- Exact physical curvature, not Q₀.
    let Q :=
      (H (ζ^2)+2*ζ^2*deriv H (ζ^2)) /
        (2*I*ζ)

    let W := c13Width (q:ℝ)
    let bG := (q:ℂ)*Q/2

    let ρ := ρ₀+(q:ℝ)*Δ*W^2/2

    let amp :=
      Complex.exp
        ((q:ℂ)*c13Action e φ w)

    let f₀ := w^(7/4:ℂ)

    let mp := c12ModelMass bG amp f₀

    let k :=
      c10Diagonal
        (deriv (d62ExteriorLog S.a S.b) w)
        (d63Szego S.a S.b f w)

    let Z :=
      Complex.exp
        ((q:ℂ)*d34Action B S f ζ) *
        d34Prefactor B S ζ /
          (((Real.sqrt (q:ℝ):ℝ):ℂ) *
            ((e^(3/2:ℝ):ℝ):ℂ))

    let Em :=
      ‖c12Normalizer‖*‖amp‖ *
        (c12LocalError f₀ η ρ *
          Real.sqrt (Real.pi/bG.re) +
         ‖f₀‖ *
          Real.exp (-bG.re*W^2/2) *
          Real.sqrt (Real.pi/(bG.re/2)))

    -- Curvature data from D22.
    0 < Q.re →
    ‖Q-Q₀‖ ≤ Δ →
    ρ ≤ 1 →

    -- Literal amplitude and phase data.
    (∀ u ∈ c12Window W,
      ‖c13Amplitude q e w u-f₀‖ ≤ η) →

    (∀ u ∈ c12Window W,
      ‖c13Remainder q e φ w
        ((q:ℂ)*Q₀/2) u‖ ≤ ρ₀) →

    IntegrableOn
      (c13Density q e φ w)
      (c12Window W) volume →

    -- Only ONE local C11 entry.
    ‖Kactual w w-k‖ ≤ θ →

    -- Exact D72 normalization, not an error.
    mp*k = Z →

    0 < W ∧

    ‖c13Mass q e φ w * Kactual w w-Z‖ ≤
      Em*‖k‖+(‖mp‖+Em)*θ := by

  intro B w φ H Q W bG ρ amp f₀ mp k Z Em
    hQre hQ hρ1 hAmp hTaylor hI hKernel hNorm

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hW : 0 < W :=
    c13_width_pos hqR

  have hb : 0 < bG.re := by

    dsimp only [bG]

    rw [show (q:ℂ) = ((q:ℝ):ℂ) by push_cast <;> rfl,
      show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,
      Complex.div_ofReal_re,
      Complex.mul_re]

    simp only [Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]

    exact div_pos
      (mul_pos hqR hQre) (by norm_num)

  have hρ : 0 ≤ ρ := by
    dsimp only [ρ]
    positivity

  -- Correct the Taylor remainder before
  -- invoking the Gaussian approximation.
  have hTaylorExact :

      ∀ u ∈ c12Window W,
        ‖c13Remainder q e φ w bG u‖ ≤ ρ := by

    intro u hu

    have huW : |u| ≤ W :=
      abs_le.mpr hu

    exact d73_curvature_remainder
      q e φ w Q Q₀
      W ρ₀ Δ hΔ hQ u huW
      (hTaylor u hu)

  have hMassRaw :=
    c13_literal_mass_gaussian
      q e φ w Q hq hb
      η ρ hη hρ hρ1
      hAmp hTaylorExact hI

  have hModelMass :
      mp =
        f₀*amp /
          c12Half
            (4*(Real.pi:ℂ)*(q:ℂ)*Q) := by

    dsimp only [mp,bG]

    simpa only [Complex.ofReal_natCast]
      using c12_model_at_curvature
        (q:ℝ) Q amp f₀

  change
    ‖c13Mass q e φ w -
      f₀*amp /
        c12Half
          (4*(Real.pi:ℂ)*(q:ℂ)*Q)‖ ≤ Em
    at hMassRaw

  rw [← hModelMass] at hMassRaw

  let Ap := c13Mass q e φ w

  have hAp : ‖Ap‖ ≤ ‖mp‖+Em := by

    calc
      ‖Ap‖ = ‖(Ap-mp)+mp‖ := by
        congr 1
        ring

      _ ≤ ‖Ap-mp‖+‖mp‖ :=
        norm_add_le _ _

      _ ≤ _ := by
        change ‖Ap-mp‖ ≤ Em at hMassRaw
        linarith only [hMassRaw]

  refine ⟨hW,?_⟩

  change ‖Ap*Kactual w w-Z‖ ≤ _

  rw [← hNorm,

    show Ap*Kactual w w-mp*k =
      (Ap-mp)*k+Ap*(Kactual w w-k)
      by ring]

  calc
    _ ≤ ‖(Ap-mp)*k‖ +
        ‖Ap*(Kactual w w-k)‖ :=
      norm_add_le _ _

    _ = ‖Ap-mp‖*‖k‖ +
        ‖Ap‖*‖Kactual w w-k‖ := by
      rw [norm_mul,norm_mul]

    _ ≤ Em*‖k‖+(‖mp‖+Em)*θ :=
      add_le_add
        (mul_le_mul_of_nonneg_right
          hMassRaw (norm_nonneg _))
        (mul_le_mul hAp hKernel
          (norm_nonneg _)
          (add_nonneg
            (norm_nonneg _)
            ((norm_nonneg _).trans hMassRaw)))

end
end Nuttall.DeficitII
