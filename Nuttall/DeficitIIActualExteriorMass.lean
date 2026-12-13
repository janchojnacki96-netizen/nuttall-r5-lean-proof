import Nuttall.DeficitIIExteriorSetReceipts
import Nuttall.DeficitIIExteriorMassAssembly
import Nuttall.DeficitIISameWindowNormalizedMass
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped ComplexConjugate Topology

noncomputable section

def c50LowerTransition
    (q : ℕ)
    (e b V ystar : ℝ) : Set ℝ :=
  (fun y : ℝ => -y) ⁻¹'
    c46UpperTransition q e b V ystar

/-- Collapse the exact C43 partition into
four exterior pieces, with the original
unclipped wings and the SAME windows. -/
theorem c50_exterior_union
    (q : ℕ)
    (e b V B r₀ ystar : ℝ)
    (hb : 0 ≤ b)

    (hlo : b+c13Width (q:ℝ) < ystar)
    (hhi :
      ystar+c13Width (q:ℝ) < b+e^2*V)

    (hVsmall : e^2*V ≤ 1) :

    c47ExteriorSet q b ystar =

      ((c46UpperTransition q e b V ystar ∪
        c50LowerTransition q e b V ystar) ∪
        (c38IntermediateSet b e V ∪
          c37FarSet b)) := by

  let U := c46UpperTransition q e b V ystar
  let L := c50LowerTransition q e b V ystar

  have hP :
      U =
        c19RemoteBand q e b V B r₀ ystar ∪
        c39UpperNearBand q e b V B r₀ ystar :=
    c39_upper_transition_partition
      q e b V B r₀ ystar

  have hL :
      L =
        c43LowerRemoteBand q e b V B r₀ ystar ∪
        c42LowerNearBand q e b V B r₀ ystar := by

    ext y

    change -y ∈ U ↔
      -y ∈
        (c19RemoteBand q e b V B r₀ ystar ∪
          c39UpperNearBand q e b V B r₀ ystar)

    rw [hP]

  have hFull :=
    c43_full_partition
      q e b V B r₀ ystar
      hb hlo hhi hVsmall

  rw [← hP,← hL] at hFull

  obtain ⟨⟨_,hUsub⟩,
    ⟨_,hIsub⟩,⟨_,hFsub⟩⟩ :=
    c48_exterior_set_receipts
      q e b V ystar hb hlo hhi hVsmall

  have hLsub :
      L ⊆ c47ExteriorSet q b ystar := by

    intro y hy

    have hy' : -y ∈ U := hy

    have H := hUsub hy'

    change
      b < |-y| ∧
        -y ∈ c43Remainder q ystar at H

    exact ⟨
      by
        change b < |y|
        simpa only [abs_neg] using H.1,
      (c43_remainder_neg_mem
        q ystar y).mp H.2⟩

  ext y
  constructor

  · intro hy

    have hRem :
        y ∈ c43Remainder q ystar :=
      hy.2

    rw [hFull] at hRem

    rcases hRem with hMid | hExt

    · exact False.elim
        ((not_lt_of_ge (abs_le.mpr hMid))
          hy.1)

    · exact hExt

  · intro hy

    rcases hy with ((hU | hL) | (hI | hF))

    · exact hUsub hU
    · exact hLsub hL
    · exact hIsub hI
    · exact hFsub hF

/-- Physical receipts for the three original
upper/bilateral producers, plus the exact
exterior union.

All coordinates are taken from ONE supplied
stationary root. A51/A54 normalization is
retained definitionally.

The actual local quadratic and amplitude
bounds are supplied by the A60/A61 track. -/
theorem c50_actual_exterior_mass
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q p : ℕ)
    (χ : ℝ → ℝ)
    (z : ℂ)
    (c D V B r₀ K M : ℝ)

    (hq : 0 < q)
    (he : 0 < e)
    (he1 : e ≤ 1)
    (hc : 0 < c)
    (hD : 0 ≤ D)
    (hK : 0 < K)
    (hM : 0 ≤ M)

    (hp : (q:ℝ)*lam = (p:ℝ))

    (hbudget : 384*|S.a| ≤ e)
    (hV1 : 1 ≤ V)
    (hV : 38400*D ≤ V)
    (hVsmall : V*e^2 ≤ 1)

    (hlarge : 32 ≤ 4*(q:ℝ)*c*e^4)
    (hqe : 7680 ≤ (q:ℝ)*e)

    (hχc :
      ContinuousOn χ (Icc (-S.b) S.b))

    (hends :
      χ (-S.b) = S.a ∧ χ S.b = S.a)

    (hχ : ∀ y ∈ Ioo (-S.b) S.b,
      S.a < χ y) :

    let w := c18W S.a S.b z
    let xstar := w.re
    let ystar := w.im

    let ν := a51CentralDensity S q χ w
    let Nstar := a54CentralNormalizer S q χ w

    let φ :=
      c18LiteralPhi
        S.a S.b S.u S.h S.R lam e χ

    let Bt :=
      Nstar*(M*V)*
        Real.exp
          (-1/(16*K*c13Scale (q:ℝ)))

    let Bi :=
      (9*c38AmplitudeCap D)*
        Real.exp
          (-c38Rate V*(q:ℝ)*e^4)

    let Bf :=
      Real.pi*c37FarConstant D*
        Real.exp (-(q:ℝ)*e/1920)

    C28SaddleRoom S xstar c D →

    S.a+e^6 ≤ xstar →

    S.b+c13Width (q:ℝ) < ystar →

    ystar+c13Width (q:ℝ) <
      S.b+e^2*V →

    -- Actual C41a, not a new decay hypothesis.
    (∀ y ∈ Ioc S.b (S.b+e^2*V),

      (c13Action e φ
        (cartPoint xstar y)).re ≤

      (c13Action e φ
        (cartPoint xstar ystar)).re-
          (y-ystar)^2/(16*K)) →

    -- Actual literal amplitude cap from C29.
    (∀ y ∈ Ioc S.b (S.b+e^2*V),

      ‖c12Normalizer‖ *
        ‖c13Amplitude q e
          (cartPoint xstar y) 0‖ ≤ M) →

    c44Receipt ν
      (c46UpperTransition
        q e S.b V ystar) Bt ∧

    c44Receipt ν
      (c38IntermediateSet S.b e V) Bi ∧

    c44Receipt ν
      (c37FarSet S.b) Bf ∧

    c44Receipt ν
      (c47ExteriorSet q S.b ystar)
      (2*Bt+Bi+Bf) := by

  intro w xstar ystar ν Nstar φ
    Bt Bi Bf
    hRoom hgap hWinLo hWinHi hQuad hAmp

  have hV0 : 0 ≤ V := by
    linarith only [hV1]

  have hVsmall' : e^2*V ≤ 1 := by
    simpa only [mul_comm] using hVsmall

  have hsmall : 38400*D*e^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      hV (sq_nonneg e)).trans hVsmall

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  have hx : 0 < xstar :=
    (mul_pos hc (pow_pos he 3)).trans_le
      hRoom.lower

  have hlo : χ (-S.b)+e^6 ≤ xstar := by
    rwa [hends.1]

  have hhi : χ S.b+e^6 ≤ xstar := by
    rwa [hends.2]

  -- C48 supplies ALL three local
  -- measurability inputs. No clipping.
  obtain ⟨hMeasT,hMeasI,hMeasF⟩ :=
    c48_literal_exterior_measurable
      S q p χ xstar ystar c V
      hq he hp hRoom.lower hlarge
      hχc hends hχ hgap
      hWinLo hWinHi hVsmall'

  -- C46a: the full upper transition.
  have hT :
      c44Receipt ν
        (c46UpperTransition
          q e S.b V ystar) Bt :=
    c46_upper_transition_receipt
      q e S.b xstar V B ystar K M
      χ
      (c18LiteralG
        S.a S.b S.u S.h S.R lam e χ)
      (calibratedMellinLevel
        S.a S.u S.h S.R lam e)
      hq he he1 S.b_pos.le
      hV0 hK hM hlo hhi
      hMeasT hQuad hAmp

  -- C38: both original intermediate wings.
  have hI :
      c44Receipt ν
        (c38IntermediateSet S.b e V) Bi :=
    c38_intermediate_literal_mass
      S q χ xstar c D V
      hq he he1 hc hbudget
      hD hV1 hV hsmall
      hRoom.lower hgap hRoom.shift hlarge
      hχc hends.1 hends.2 hχ
      hMeasI

  -- C37: pointwise far cap, then integration.
  have hCap :=
    c37_far_density_cap
      S q χ xstar c D V
      hq he he1 hc hbudget
      hD hV1 hV hsmall hVsmall
      hRoom.lower hgap hRoom.shift
      hlarge hqe
      hχc hends.1 hends.2 hχ

  have hF :
      c44Receipt ν
        (c37FarSet S.b) Bf := by

    have hC : 0 ≤ c37FarConstant D := by
      unfold c37FarConstant
      positivity

    have H :=
      c37_far_mass_integrate
        ν S.b (c37FarConstant D)
        ((q:ℝ)*e/1920)
        hC hMeasF
        (fun y hy => by
          simpa only [ν,a51CentralDensity,xstar,neg_div,neg_mul]
            using hCap y hy)

    simpa only [c44Receipt,Bf,neg_div,neg_mul]
      using H

  -- C42/C43: reflect the WHOLE transition.
  let U := c46UpperTransition q e S.b V ystar

  obtain ⟨⟨hUm,_⟩,_,_⟩ :=
    c48_exterior_set_receipts
      q e S.b V ystar S.b_pos.le
      hWinLo hWinHi hVsmall'

  have hRef :
      ∀ y ∈ U, ν (-y) = conj (ν y) := by

    intro y hy

    exact c42_literal_density_reflection
      q p χ hq he hu S.b_pos hx
      hlo hhi hp y hy.1.1

  obtain ⟨hIL,hEqL⟩ :=
    c43_reflect_abs_mass
      ν U hUm hRef hT.1

  have hL :
      c44Receipt ν
        (c50LowerTransition
          q e S.b V ystar) Bt :=
    ⟨hIL,hEqL.trans_le hT.2⟩

  -- C44: no disjointness required.
  have hAll :=
    c44_receipt_union
      (c44_receipt_union hT hL)
      (c44_receipt_union hI hF)

  have hCover :=
    c50_exterior_union
      q e S.b V B r₀ ystar
      S.b_pos.le
      hWinLo hWinHi hVsmall'

  rw [← hCover] at hAll

  exact ⟨hT,hI,hF,
    ⟨hAll.1,hAll.2.trans_eq (by ring)⟩⟩

end
end Nuttall.DeficitII
