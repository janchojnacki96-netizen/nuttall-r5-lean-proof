import Nuttall.DeficitIIExteriorMassAssembly
import Nuttall.DeficitIIUpperRingMass
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI.TruncatedDeformation

noncomputable section

def c46UpperTransition
    (q : ℕ)
    (e b V ystar : ℝ) : Set ℝ :=
  Ioc b (b+e^2*V) ∩
    c43Remainder q ystar

/-- Auxiliary profile radius covers precisely
the full transition strip outside the
two ORIGINAL saddle windows. -/
theorem c46_transition_cover
    (q : ℕ)
    (e b V B ystar : ℝ)
    (he : 0 < e)
    (hV : 0 ≤ V) :

    c39UpperNearBand
      q e b V B (V+B^2+1) ystar =
        c46UpperTransition q e b V ystar := by

  ext y
  constructor

  · intro hy
    exact ⟨hy.1.1,hy.2⟩

  · intro hy

    have h₀ : 0 ≤ (y-b)/e^2 :=
      div_nonneg
        (sub_nonneg.mpr hy.1.1.le)
        (sq_nonneg e)

    have h₁ : (y-b)/e^2 ≤ V := by
      apply (div_le_iff₀
        (pow_pos he 2)).mpr
      linarith only [hy.1.2,
        mul_comm V (e^2)]

    have hAbs :
        |(y-b)/e^2-B^2| <
          V+B^2+1 := by

      apply abs_lt.mpr
      constructor <;>
        linarith only [h₀,h₁,hV,sq_nonneg B]

    exact ⟨⟨hy.1,hAbs⟩,hy.2⟩

/-- One normalized receipt for the entire
upper transition region, from the actual
quadratic C41 estimate.

No limiting-profile error is assumed. -/
theorem c46_upper_transition_receipt
    (q : ℕ)
    (e b xstar V B ystar K M : ℝ)
    (χ : ℝ → ℝ)
    (G : ℂ → ℂ) (ell : ℂ)

    (hq : 0 < q)
    (he : 0 < e)
    (he1 : e ≤ 1)
    (hb : 0 ≤ b)
    (hV : 0 ≤ V)
    (hK : 0 < K)
    (hM : 0 ≤ M)

    (hlo : χ (-b)+e^6 ≤ xstar)
    (hhi : χ b+e^6 ≤ xstar) :

    let φ := c14Phase e G ell

    let ν :=
      c14GlobalDensity q e b xstar χ G ell

    let U :=
      c46UpperTransition q e b V ystar

    let Nstar :=
      Real.exp ((q:ℝ)*
        (c13Action e φ
          (cartPoint xstar ystar)).re)

    AEStronglyMeasurable ν
      (volume.restrict U) →

    -- Actual output of C41a.
    (∀ y ∈ Ioc b (b+e^2*V),
      (c13Action e φ (cartPoint xstar y)).re ≤
        (c13Action e φ
          (cartPoint xstar ystar)).re-
          (y-ystar)^2/(16*K)) →

    -- Actual C29 amplitude cap.
    (∀ y ∈ Ioc b (b+e^2*V),
      ‖c12Normalizer‖ *
        ‖c13Amplitude q e
          (cartPoint xstar y) 0‖ ≤ M) →

    c44Receipt ν U
      (Nstar*(M*V)*
        Real.exp
          (-1/(16*K*c13Scale (q:ℝ)))) := by

  intro φ ν U Nstar hMeas hQuad hAmp

  let rBig := V+B^2+1

  have hCover :
      c39UpperNearBand
        q e b V B rBig ystar = U :=
    c46_transition_cover
      q e b V B ystar he hV

  obtain ⟨hI,hMass⟩ :=
    c41_upper_ring_mass
      q e b xstar V B rBig ystar K M
      χ G ell
      hq he hb hV hK hM hlo hhi
      (by rw [hCover]; exact hMeas)
      (fun y hy => hQuad y hy.1.1)
      (fun y hy => hAmp y hy.1.1)

  rw [hCover] at hI hMass

  have hN : 0 < Nstar :=
    Real.exp_pos _

  have he2 : e^2 ≤ 1 := by
    simpa using
      pow_le_pow_left₀ he.le he1 2

  let E :=
    Real.exp
      (-1/(16*K*c13Scale (q:ℝ)))

  have hMV : 0 ≤ M*V :=
    mul_nonneg hM hV

  have hSmall :
      M*V*e^2 ≤ M*V := by

    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left he2 hMV

  have hNormalized :
      c8AbsMass volume ν U / Nstar ≤
        M*V*E :=
    hMass.trans
      (mul_le_mul_of_nonneg_right
        hSmall (Real.exp_pos _).le)

  refine ⟨hI,?_⟩

  exact
    ((div_le_iff₀ hN).mp
      hNormalized).trans_eq (by ring)

end
end Nuttall.DeficitII
