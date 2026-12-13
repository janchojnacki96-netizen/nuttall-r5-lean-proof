import Nuttall.DeficitIISignedHorizontalLower
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraphRegular

noncomputable section

set_option autoImplicit false

/-- Unique zero of the literal signed phase
    on the actual fixed horizontal rectangle.

    Existence: A32 signs and IVT.
    Uniqueness: A31 horizontal lower bound. -/
theorem a33_unique_horizontal_zero
    {e lam ℓ X y : ℝ}
    (S : TempoA16Saddle e lam)
    (he : 0 ≤ e)
    (hℓ : 0 < ℓ)
    (hℓX : ℓ < X)
    (ha : |S.a| ≤ ℓ/2)
    (hy : y ∈ Icc (-S.b) S.b)

    (hNeg :
      boundaryRePhase
        S.a S.b S.u S.h S.R lam e ℓ y < 0)

    (hPos :
      0 < boundaryRePhase
        S.a S.b S.u S.h S.R lam e X y) :

    ∃! x : ℝ,
      x ∈ Ioo ℓ X ∧
      boundaryRePhase
        S.a S.b S.u S.h S.R lam e x y = 0 := by

  let F (x : ℝ) :=
    boundaryRePhase
      S.a S.b S.u S.h S.R lam e x y

  let m := ℓ^2/(3*(X^2+9))

  have hm : 0 < m := by
    dsimp [m]
    positivity

  -- A31 on the entire CLOSED bracket.

  have HD (x : ℝ) (hx : x ∈ Icc ℓ X) :
      HasDerivAt F
        (phaseDerivative
          S.a S.b S.u S.h S.R e
          (cartPoint x y)).re x ∧

      m ≤ (phaseDerivative
        S.a S.b S.u S.h S.R e
        (cartPoint x y)).re :=
    a31_horizontal_phase_lower
      S he hℓ ha hx hy

  have HC : ContinuousOn F (Icc ℓ X) :=
    fun x hx =>
      (HD x hx).1.continuousAt.continuousWithinAt

  have HMono : StrictMonoOn F (Icc ℓ X) := by

    apply strictMonoOn_of_deriv_pos
      (convex_Icc ℓ X) HC

    intro x hx

    have H := HD x (interior_subset hx)

    rw [H.1.deriv]

    exact hm.trans_le H.2

  -- Existence, using the literal A32 signs.

  obtain ⟨x,hx,hZero⟩ :=
    intermediate_value_Icc hℓX.le HC
      (show (0:ℝ) ∈ Icc (F ℓ) (F X)
        from ⟨hNeg.le,hPos.le⟩)

  -- Strict signs exclude both endpoints.

  have hxL : ℓ < x := by

    apply lt_of_le_of_ne hx.1

    intro E

    rw [← E] at hZero

    exact hNeg.ne hZero

  have hxU : x < X := by

    apply lt_of_le_of_ne hx.2

    intro E

    rw [E] at hZero

    exact hPos.ne' hZero

  refine ⟨x,⟨⟨hxL,hxU⟩,hZero⟩,?_⟩

  -- Uniqueness on the SAME rectangle.

  intro z hz

  exact HMono.injOn
    (Ioo_subset_Icc_self hz.1)
    hx
    (hz.2.trans hZero.symm)

/-- Select the actual zero inside the positive
    rectangle. The fallback is used only
    outside the certified domain. -/
def a33CentralGraph
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (ℓ X y : ℝ) : ℝ := by

  classical

  exact if H : ∃ x : ℝ,
      x ∈ Ioo ℓ X ∧
      boundaryRePhase
        S.a S.b S.u S.h S.R lam e x y = 0
    then H.choose
    else ℓ

/-- The actual central zero sheet supplies
    hUnique, hχ and hRe for A28 and A30.

    No continuity or Lipschitz property
    of the selected graph is assumed. -/
theorem a33_actual_central_zero
    {e lam ℓ X θ : ℝ}
    (S : TempoA16Saddle e lam)
    (he : 0 ≤ e)
    (hℓ : 0 < ℓ)
    (hℓX : ℓ < X)
    (ha : |S.a| ≤ ℓ/2)
    (hθ : 0 < θ)

    -- Exactly the physical output of A32.

    (hSigns : ∀ y ∈
        Icc (-(S.b*(1-θ))) (S.b*(1-θ)),

      boundaryRePhase
        S.a S.b S.u S.h S.R lam e ℓ y < 0 ∧

      0 < boundaryRePhase
        S.a S.b S.u S.h S.R lam e X y) :

    let χ := a33CentralGraph S ℓ X
    let m := ℓ^2/(3*(X^2+9))

    (∀ y ∈
        Icc (-(S.b*(1-θ))) (S.b*(1-θ)),

      ∃! x : ℝ,
        x ∈ Ioo ℓ X ∧
        boundaryRePhase
          S.a S.b S.u S.h S.R lam e x y = 0) ∧

    (∀ y ∈
        Icc (-(S.b*(1-θ))) (S.b*(1-θ)),

      χ y ∈ Ioo ℓ X ∧
      boundaryRePhase
        S.a S.b S.u S.h S.R lam e (χ y) y = 0) ∧

    ∀ y ∈
        Icc (-(S.b*(1-θ))) (S.b*(1-θ)),

      m ≤ (phaseDerivative
        S.a S.b S.u S.h S.R e
        (cartPoint (χ y) y)).re := by

  intro χ m

  let J :=
    Icc (-(S.b*(1-θ))) (S.b*(1-θ))

  have hHeight (y : ℝ) (hy : y ∈ J) :
      y ∈ Icc (-S.b) S.b := by

    have H := mul_pos S.b_pos hθ

    change y ∈
      Icc (-(S.b*(1-θ))) (S.b*(1-θ))
      at hy

    constructor <;>
      nlinarith only [hy.1,hy.2,H]

  have hUnique :
      ∀ y ∈ J,
        ∃! x : ℝ,
          x ∈ Ioo ℓ X ∧
          boundaryRePhase
            S.a S.b S.u S.h S.R lam e x y = 0 := by

    intro y hy

    exact a33_unique_horizontal_zero
      S he hℓ hℓX ha
      (hHeight y hy)
      (hSigns y hy).1
      (hSigns y hy).2

  have hχ :
      ∀ y ∈ J,
        χ y ∈ Ioo ℓ X ∧
        boundaryRePhase
          S.a S.b S.u S.h S.R lam e (χ y) y = 0 := by

    intro y hy

    have H := (hUnique y hy).exists

    change
      a33CentralGraph S ℓ X y ∈ Ioo ℓ X ∧
      boundaryRePhase
        S.a S.b S.u S.h S.R lam e
        (a33CentralGraph S ℓ X y) y = 0

    unfold a33CentralGraph

    rw [dite_eq_left H]

    exact H.choose_spec

  refine ⟨hUnique,hχ,?_⟩

  -- A30 receives its lower derivative bound
  -- at the actual selected zero, not at an
  -- independently chosen physical point.

  intro y hy

  exact (a31_horizontal_phase_lower
    S he hℓ ha
    (Ioo_subset_Icc_self (hχ y hy).1)
    (hHeight y hy)).2

end
end Nuttall.DeficitII
