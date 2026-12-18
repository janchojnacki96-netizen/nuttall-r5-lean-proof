import Nuttall.DeficitIIUpperRingQuadratic
import Nuttall.DeficitIICentralLiteralMass
import Nuttall.DeficitIISaddleTransitionMass
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation

noncomputable section

theorem c41_upper_ring_mass
    (q : ℕ)
    (e b xstar V B r₀ ystar K M : ℝ)
    (χ : ℝ → ℝ)
    (G : ℂ → ℂ) (ell : ℂ)

    (hq : 0 < q)
    (he : 0 < e)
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
      c39UpperNearBand q e b V B r₀ ystar

    let Sstar :=
      c13Action e φ (cartPoint xstar ystar)

    AEStronglyMeasurable ν
      (volume.restrict U) →

    (∀ y ∈ U,

      (c13Action e φ (cartPoint xstar y)).re
        ≤ Sstar.re-(y-ystar)^2/(16*K)) →

    (∀ y ∈ U,

      ‖c12Normalizer‖ *
        ‖c13Amplitude q e
          (cartPoint xstar y) 0‖ ≤ M) →

    IntegrableOn ν U volume ∧

    c8AbsMass volume ν U /
      Real.exp ((q:ℝ)*Sstar.re) ≤

      M*V*e^2 *
        Real.exp
          (-1/(16*K*c13Scale (q:ℝ))) := by

  intro φ ν U Sstar hMeas hQuad hAmp

  let E :=
    Real.exp ((q:ℝ)*Sstar.re)

  let R :=
    Real.exp
      (-1/(16*K*c13Scale (q:ℝ)))

  have hU : MeasurableSet U := by

    unfold U c39UpperNearBand

    have hc :
        Continuous
          (fun y : ℝ =>
            |(y-b)/e^2-B^2|) := by
      fun_prop

    exact
      (measurableSet_Ioc.inter
        (isOpen_lt hc continuous_const
          ).measurableSet).inter
      (measurableSet_Icc.union
        measurableSet_Icc).compl

  have hsub : U ⊆ Ioc b (b+e^2*V) :=
    fun y hy => hy.1.1

  have hpoint : ∀ y ∈ U, ‖ν y‖ ≤ M*E*R := by

    intro y hy

    have hgap :=
      c39_ring_gap_scale
        q e b V B r₀ ystar y hq hy

    have hqR : 0 ≤ (q:ℝ) :=
      by positivity

    have hden : 0 < 16*K := by
      positivity

    have hLoss :
        1/(16*K*c13Scale (q:ℝ)) ≤
          (q:ℝ)*(y-ystar)^2/(16*K) := by

      calc
        _ = (1/c13Scale (q:ℝ))/(16*K) := by
          ring

        _ ≤ _ :=
          div_le_div_of_nonneg_right
            hgap hden.le

    have hExp :
        Real.exp ((q:ℝ)*
          (c13Action e φ
            (cartPoint xstar y)).re)
          ≤ E*R := by

      unfold E R
      rw [← Real.exp_add]

      apply Real.exp_le_exp.mpr

      calc
        _ ≤ (q:ℝ)*
              (Sstar.re-(y-ystar)^2/(16*K)) :=
          mul_le_mul_of_nonneg_left
            (hQuad y hy) hqR

        _ = (q:ℝ)*Sstar.re-
              (q:ℝ)*(y-ystar)^2/(16*K) := by
          ring

        _ ≤ _ := by
          simpa only [sub_eq_add_neg, neg_div] using
            (sub_le_sub_left hLoss ((q:ℝ)*Sstar.re))

    unfold ν

    rw [c19_density_vertical_norm
      q e b xstar y χ G ell
      hb hlo hhi (hsub hy).1]

    calc
      _ ≤ M*(E*R) :=
        mul_le_mul
          (hAmp y hy) hExp
          (Real.exp_pos _).le hM
      _ = _ := by ring

  obtain ⟨hI,hMass⟩ :=
    c19_bounded_piece_integral
      ν U b (b+e^2*V)
      (M*E*R)
      (le_add_of_nonneg_right
        (mul_nonneg (sq_nonneg e) hV))
      (by unfold E R; positivity)
      hU hsub hMeas hpoint

  refine ⟨hI,?_⟩

  have hE : 0 < E := Real.exp_pos _

  change c8AbsMass volume ν U / E ≤ _

  apply (div_le_iff₀ hE).mpr

  calc
    _ ≤ (M*E*R)*((b+e^2*V)-b) :=
      hMass
    _ = _ := by ring

end
end Nuttall.DeficitII
