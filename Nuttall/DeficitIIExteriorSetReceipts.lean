import Nuttall.DeficitIIExteriorDensityMeasurable
import Nuttall.DeficitIINormalizedTransitionBudget
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation

noncomputable section

/-- The three original exterior domains
are measurable subsets of the EXACT
complement of the actual saddle windows.

No clipping of C37 or C38. -/
theorem c48_exterior_set_receipts
    (q : ℕ)
    (e b V ystar : ℝ)
    (hb : 0 ≤ b)

    (hlo :
      b+c13Width (q:ℝ) < ystar)

    (hhi :
      ystar+c13Width (q:ℝ) < b+e^2*V)

    (hVsmall : e^2*V ≤ 1) :

    let E := c47ExteriorSet q b ystar
    let U := c46UpperTransition q e b V ystar
    let I := c38IntermediateSet b e V
    let F := c37FarSet b

    (MeasurableSet U ∧ U ⊆ E) ∧
    (MeasurableSet I ∧ I ⊆ E) ∧
    (MeasurableSet F ∧ F ⊆ E) := by

  intro E U I F

  have hRoom :=
    c43_window_abs_room
      q e b V ystar hb hlo hhi

  -- Positivity follows from the actual
  -- window clearances. No extra V guard.
  have hω : 0 ≤ c13Width (q:ℝ) :=
    sq_nonneg _

  have hVpos : 0 < e^2*V := by
    linarith only [hlo,hhi,hω]

  -- Every point at or beyond the transition
  -- threshold lies outside BOTH true windows.
  have hBeyond (y : ℝ)
      (hy : b+e^2*V ≤ |y|) :
      y ∈ E := by

    refine ⟨?_,?_⟩

    · change b < |y|
      linarith only [hy,hVpos]

    · change y ∉
        c14Window q ystar ∪
          c14Window q (-ystar)

      intro H

      exact (not_lt_of_ge hy)
        (hRoom y H).2

  have hRem :
      MeasurableSet
        (c43Remainder q ystar) := by

    unfold c43Remainder c14Window

    exact
      (measurableSet_Icc.union
        measurableSet_Icc).compl

  -- C46a: actual upper transition remainder.
  have hUm : MeasurableSet U :=
    measurableSet_Ioc.inter hRem

  have hUsub : U ⊆ E := by

    intro y hy

    exact ⟨hy.1.1.trans_le
      (le_abs_self y),hy.2⟩

  -- C38: ORIGINAL intermediate wings.
  have hIm : MeasurableSet I := by

    change MeasurableSet
      ({y : ℝ | V*e^2 ≤ |y|-b} ∩
        {y : ℝ | |y|-b ≤ 1})

    exact
      (isClosed_le continuous_const
        (continuous_abs.sub continuous_const)
      ).measurableSet.inter
      (isClosed_le
        (continuous_abs.sub continuous_const)
        continuous_const).measurableSet

  have hIsub : I ⊆ E := by

    intro y hy

    change V*e^2 ≤ |y|-b ∧
      |y|-b ≤ 1 at hy

    apply hBeyond

    linarith only [hy.1,mul_comm V (e^2)]

  -- C37: ORIGINAL far wings.
  have hFm : MeasurableSet F := by

    change MeasurableSet
      {y : ℝ | b+1 ≤ |y|}

    exact
      (isClosed_le continuous_const
        continuous_abs).measurableSet

  have hFsub : F ⊆ E := by

    intro y hy

    change b+1 ≤ |y| at hy

    apply hBeyond

    linarith only [hy,hVsmall]

  exact ⟨⟨hUm,hUsub⟩,
    ⟨hIm,hIsub⟩,
    ⟨hFm,hFsub⟩⟩

/-- Apply C47 to the SAME literal density
on the three original C46a/C38/C37 domains.

The Dirichlet strip is derived from the
existing physical room and amplitude guard. -/
theorem c48_literal_exterior_measurable
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q p : ℕ)
    (χ : ℝ → ℝ)
    (xstar ystar c V : ℝ)

    (hq : 0 < q)
    (he : 0 < e)
    (hp : (q:ℝ)*lam = (p:ℝ))

    (hxstar : c*e^3 ≤ xstar)

    (hlarge :
      32 ≤ 4*(q:ℝ)*c*e^4)

    (hχc :
      ContinuousOn χ (Icc (-S.b) S.b))

    (hends :
      χ (-S.b) = S.a ∧ χ S.b = S.a)

    (hχ : ∀ y ∈ Ioo (-S.b) S.b,
      S.a < χ y)

    (hgap : S.a+e^6 ≤ xstar)

    (hlo :
      S.b+c13Width (q:ℝ) < ystar)

    (hhi :
      ystar+c13Width (q:ℝ) <
        S.b+e^2*V)

    (hVsmall : e^2*V ≤ 1) :

    let ν :=
      c14GlobalDensity q e S.b xstar χ
        (c18LiteralG
          S.a S.b S.u S.h S.R lam e χ)
        (calibratedMellinLevel
          S.a S.u S.h S.R lam e)

    AEStronglyMeasurable ν
      (volume.restrict
        (c46UpperTransition
          q e S.b V ystar)) ∧

    AEStronglyMeasurable ν
      (volume.restrict
        (c38IntermediateSet S.b e V)) ∧

    AEStronglyMeasurable ν
      (volume.restrict
        (c37FarSet S.b)) := by

  intro ν

  have hstrip :
      1 < 4*(q:ℝ)*e*xstar := by

    calc
      1 < (32:ℝ) := by norm_num

      _ ≤ 4*(q:ℝ)*c*e^4 :=
        hlarge

      _ = (4*(q:ℝ)*e)*(c*e^3) :=
        by ring

      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          hxstar (by positivity)

  obtain ⟨⟨hUm,hUsub⟩,
    ⟨hIm,hIsub⟩,
    ⟨hFm,hFsub⟩⟩ :=
    c48_exterior_set_receipts
      q e S.b V ystar
      S.b_pos.le hlo hhi hVsmall

  have H :=
    c47_exterior_density_measurable
      S q p χ xstar ystar
      hq he hp hstrip
      hχc hends hχ hgap

  exact ⟨
    H _ hUm hUsub,
    H _ hIm hIsub,
    H _ hFm hFsub⟩

end
end Nuttall.DeficitII
