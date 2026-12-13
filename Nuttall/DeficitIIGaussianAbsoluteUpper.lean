import Nuttall.DeficitIIGaussianAbsoluteLower
import Nuttall.DeficitIIUpperRingQuadratic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI.TruncatedDeformation

noncomputable section

theorem c45_upper_absolute_upper
    (q : ℕ)
    (e b xstar ystar K M : ℝ)
    (χ : ℝ → ℝ)
    (G : ℂ → ℂ) (ell : ℂ)

    (hq : 0 < q)
    (hb : 0 ≤ b)
    (hK : 0 < K)
    (hM : 0 ≤ M)

    (hlo : χ (-b)+e^6 ≤ xstar)
    (hhi : χ b+e^6 ≤ xstar)
    (hgap : b+c13Width (q:ℝ) < ystar) :

    let φ := c14Phase e G ell

    let ν :=
      c14GlobalDensity q e b xstar χ G ell

    let W := c14Window q ystar

    let Sstar :=
      c13Action e φ (cartPoint xstar ystar)

    let Nstar :=
      Real.exp ((q:ℝ)*Sstar.re)

    AEStronglyMeasurable ν
      (volume.restrict W) →

    (∀ y ∈ W,

      (c13Action e φ (cartPoint xstar y)).re
        ≤ Sstar.re-(y-ystar)^2/(16*K)) →

    (∀ y ∈ W,

      ‖c12Normalizer‖ *
        ‖c13Amplitude q e
          (cartPoint xstar y) 0‖ ≤ M) →

    IntegrableOn ν W volume ∧

    c8AbsMass volume ν W ≤

      M*Nstar*
        Real.sqrt
          (Real.pi/((q:ℝ)/(16*K))) := by

  intro φ ν W Sstar Nstar hMeas hQuad hAmp

  let β : ℂ := (((q:ℝ)/(16*K):ℝ):ℂ)

  let g (y : ℝ) :=
    M*Nstar*‖c12Gaussian β (y-ystar)‖

  have hβ : 0 < β.re := by
    unfold β
    simp only [Complex.ofReal_re]
    positivity

  have hShift :
      MeasurePreserving
        (fun y : ℝ => y-ystar)
        volume volume := by

    simpa [sub_eq_add_neg,add_comm] using
      measurePreserving_add_left
        (volume : Measure ℝ) (-ystar)

  have hEmb :
      MeasurableEmbedding
        (fun y : ℝ => y-ystar) := by

    simpa [sub_eq_add_neg,add_comm] using
      (MeasurableEquiv.addLeft
        (-ystar)).measurableEmbedding

  have hGaussian :=
    (c12_gaussian_integrable β hβ).norm

  have hg : Integrable g volume := by

    have H :=
      hShift.integrable_comp_of_integrable
        hGaussian

    exact H.const_mul (M*Nstar)

  have hg₀ (y : ℝ) : 0 ≤ g y := by
    unfold g Nstar
    positivity

  have hpoint : ∀ y ∈ W, ‖ν y‖ ≤ g y := by

    intro y hy

    have hyB : b < y := by

      change
        ystar-c13Width (q:ℝ) ≤ y ∧
          y ≤ ystar+c13Width (q:ℝ)
        at hy

      linarith only [hgap,hy.1]

    have hExp :
        Real.exp ((q:ℝ)*
          (c13Action e φ
            (cartPoint xstar y)).re)
        ≤ Nstar*
          ‖c12Gaussian β (y-ystar)‖ := by

      unfold Nstar

      rw [c12_gaussian_norm,← Real.exp_add]

      apply Real.exp_le_exp.mpr

      have H :=
        mul_le_mul_of_nonneg_left
          (hQuad y hy)
          (show 0 ≤ (q:ℝ) by positivity)

      change
        (q:ℝ)*(c13Action e φ
          (cartPoint xstar y)).re ≤
          (q:ℝ)*Sstar.re-
            ((q:ℝ)/(16*K))*(y-ystar)^2

      exact H.trans_eq (by ring)

    unfold ν

    rw [c19_density_vertical_norm
      q e b xstar y χ G ell
      hb hlo hhi hyB]

    calc
      _ ≤ M*(Nstar*
          ‖c12Gaussian β (y-ystar)‖) :=
        mul_le_mul (hAmp y hy) hExp
          (Real.exp_pos _).le hM
      _ = g y := by unfold g; ring

  have hW : MeasurableSet W :=
    measurableSet_Icc

  have hAE :
      ∀ᵐ y ∂volume.restrict W,
        ‖ν y‖ ≤ g y :=
    (ae_restrict_iff' hW).2
      (Eventually.of_forall hpoint)

  have hI :
      IntegrableOn ν W volume :=
    hg.integrableOn.mono' hMeas hAE

  refine ⟨hI,?_⟩

  unfold c8AbsMass

  calc
    _ ≤ ∫ y in W, g y :=
      integral_mono_ae
        hI.norm hg.integrableOn hAE

    _ ≤ ∫ y : ℝ, g y :=
      setIntegral_le_integral hg
        (Eventually.of_forall hg₀)

    _ =
        M*Nstar*
          Real.sqrt
            (Real.pi/((q:ℝ)/(16*K))) := by

      unfold g

      rw [integral_const_mul,
        hShift.integral_comp hEmb
          (fun t => ‖c12Gaussian β t‖),
        c12_gaussian_norm_integral]

      rfl

end
end Nuttall.DeficitII
