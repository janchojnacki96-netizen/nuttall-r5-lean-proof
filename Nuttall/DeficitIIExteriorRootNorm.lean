import Nuttall.DeficitIICentralPhaseDecay
import Nuttall.DeficitIPhysicalPhaseExteriorRay
import Nuttall.DeficitIISignedEndpointMultiplier
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot

noncomputable section

/-- Norm of the actual selected curved root
on both horizontally shifted exterior rays.

No phase derivative or decay hypothesis. -/
theorem c33_shifted_root_norm
    {a b σ t ξ : ℝ}
    (χ : ℝ → ℝ)
    (hb : 0 < b)
    (hb3 : b ≤ 3)
    (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 < t)
    (hξ : 0 ≤ ξ)
    (hξcap : ξ ≤ min 1 t) :

    let w :=
      exteriorPhaseRayPoint (a+ξ) b σ t

    ‖curvedRoot a b χ w‖^2 ≤
      (ξ+t)*(ξ+2*b+t) ∧

    (t ≤ 1 →
      ‖curvedRoot a b χ w‖ ≤
        4*Real.sqrt t) ∧

    (1 ≤ t →
      ‖curvedRoot a b χ w‖ ≤ 4*t) := by

  intro w

  have hw :
      w = cartPoint (a+ξ) (σ*(b+t)) := by
    unfold w exteriorPhaseRayPoint cartPoint
    ring

  have hbt : 0 ≤ b+t := by
    linarith only [hb,ht]

  have hfar₀ : 0 ≤ 2*b+t := by
    linarith only [hb,ht]

  have him : |w.im| = b+t := by
    rw [hw,cartPoint_im,abs_mul,
      abs_of_nonneg hbt]

    rcases hσ with H | H <;> simp [H]

  -- Strictly exterior: neither tip can
  -- coincide with the shifted point.

  have hA : w ≠ cartPoint a b := by
    intro H
    have E :=
      congrArg (fun z : ℂ => |z.im|) H

    rw [him,cartPoint_im,
      abs_of_nonneg hb.le] at E

    linarith only [E,ht]

  have hB : w ≠ cartPoint a (-b) := by
    intro H
    have E :=
      congrArg (fun z : ℂ => |z.im|) H

    rw [him,cartPoint_im,abs_neg,
      abs_of_nonneg hb.le] at E

    linarith only [E,ht]

  -- Actual distances to the two tips.
  have hplus :=
    c23_cart_distance a (a+ξ)
      (σ*(b+t)) b

  have hminus :=
    c23_cart_distance a (a+ξ)
      (σ*(b+t)) (-b)

  rw [← hw,
    show a+ξ-a = ξ by ring,
    abs_of_nonneg hξ] at hplus hminus

  have hsq :
      ‖curvedRoot a b χ w‖^2 ≤
        (ξ+t)*(ξ+2*b+t) := by

    rw [curvedRoot_norm_sq hA hB]

    rcases hσ with H | H

    -- Upper wing.
    · rw [H,one_mul,
        show b+t-b = t by ring,
        abs_of_nonneg ht.le] at hplus

      rw [H,one_mul,
        show b+t-(-b) = 2*b+t by ring,
        abs_of_nonneg hfar₀] at hminus

      have hminus' :
          ‖w-cartPoint a (-b)‖ ≤
            ξ+2*b+t := by
        linarith only [hminus]

      exact mul_le_mul hplus hminus'
        (norm_nonneg _)
        (add_nonneg hξ ht.le)

    -- Lower wing: exchange near and far.
    · rw [H,neg_one_mul,
        show -(b+t)-b = -(2*b+t) by ring,
        abs_neg,abs_of_nonneg hfar₀] at hplus

      rw [H,neg_one_mul,
        show -(b+t)-(-b) = -t by ring,
        abs_neg,abs_of_nonneg ht.le] at hminus

      have hplus' :
          ‖w-cartPoint a b‖ ≤
            ξ+2*b+t := by
        linarith only [hplus]

      rw [mul_comm
        ‖w-cartPoint a b‖
        ‖w-cartPoint a (-b)‖]

      exact mul_le_mul hminus hplus'
        (norm_nonneg _)
        (add_nonneg hξ ht.le)

  have hξt : ξ ≤ t :=
    hξcap.trans (min_le_right _ _)

  have hξ1 : ξ ≤ 1 :=
    hξcap.trans (min_le_left _ _)

  have hnear : ξ+t ≤ 2*t := by
    linarith only [hξt]

  have hfarNN : 0 ≤ ξ+2*b+t := by
    linarith only [hξ,hb,ht]

  refine ⟨hsq,?_,?_⟩

  -- Transition and intermediate wing.
  · intro ht1

    have hfar : ξ+2*b+t ≤ 8 := by
      linarith only [hξt,ht1,hb3]

    apply (sq_le_sq₀
      (norm_nonneg _) (by positivity)).mp

    calc
      _ ≤ (ξ+t)*(ξ+2*b+t) := hsq

      _ ≤ (2*t)*8 :=
        mul_le_mul hnear hfar hfarNN
          (by positivity)

      _ = (4*Real.sqrt t)^2 := by
        rw [mul_pow,Real.sq_sqrt ht.le]
        ring

  -- Infinite exterior wing.
  · intro ht1

    have hfar : ξ+2*b+t ≤ 8*t := by
      linarith only [hξ1,hb3,ht1]

    apply (sq_le_sq₀
      (norm_nonneg _) (by positivity)).mp

    calc
      _ ≤ (ξ+t)*(ξ+2*b+t) := hsq

      _ ≤ (2*t)*(8*t) :=
        mul_le_mul hnear hfar hfarNN
          (by positivity)

      _ = (4*t)^2 := by ring

/-- Physical A16/A19 specialization.

The actual signed endpoint and actual curved
root are preserved. -/
theorem c33_physical_shifted_root_norm
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ)
    (he1 : e ≤ 1)
    (hbudget : 384*|S.a| ≤ e)
    {σ t ξ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 < t)
    (hξ : 0 ≤ ξ)
    (hξcap : ξ ≤ min 1 t) :

    let w :=
      exteriorPhaseRayPoint
        (S.a+ξ) S.b σ t

    ‖curvedRoot S.a S.b χ w‖^2 ≤
      (ξ+t)*(ξ+2*S.b+t) ∧

    (t ≤ 1 →
      ‖curvedRoot S.a S.b χ w‖ ≤
        4*Real.sqrt t) ∧

    (1 ≤ t →
      ‖curvedRoot S.a S.b χ w‖ ≤ 4*t) := by

  obtain ⟨_,_,_,_,hb3,_⟩ :=
    a19_saddle_box S he1 hbudget

  exact c33_shifted_root_norm
    χ S.b_pos hb3 hσ ht hξ hξcap

end
end Nuttall.DeficitII
