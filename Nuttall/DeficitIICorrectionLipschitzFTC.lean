import Nuttall.DeficitIICorrectionContour
import Nuttall.DeficitIICorrectionPathFTC
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Interval Topology NNReal

noncomputable section

set_option autoImplicit false

/-- B7, expressed in the standard Mathlib
    LipschitzWith interface. -/
theorem correctionX_lipschitzWith
    {b xstar ε : ℝ} {L : ℝ≥0}
    {χ : ℝ → ℝ}
    (hb : 0 ≤ b)
    (hχ : ∀ u ∈ Icc (-b) b,
      ∀ v ∈ Icc (-b) b,
        |χ u-χ v| ≤ (L:ℝ)*|u-v|) :
    LipschitzWith L
      (correctionX b xstar ε χ) := by

  apply lipschitzWith_iff_dist_le_mul.mpr

  intro y z

  simpa only [Real.dist_eq]
    using
      correctionX_lipschitz
        (b := b) (xstar := xstar) (ε := ε)
        hb (show 0 ≤ (L:ℝ) by positivity)
        hχ y z

/-- The literal complex contour is globally
    Lipschitz, including both endpoint seams
    and all switches of the maximum. -/
theorem correctionPoint_lipschitzWith
    {b xstar ε : ℝ} {L : ℝ≥0}
    {χ : ℝ → ℝ}
    (hb : 0 ≤ b)
    (hχ : ∀ u ∈ Icc (-b) b,
      ∀ v ∈ Icc (-b) b,
        |χ u-χ v| ≤ (L:ℝ)*|u-v|) :
    LipschitzWith (L+1)
      (correctionPoint b xstar ε χ) := by

  apply lipschitzWith_iff_dist_le_mul.mpr

  intro y z

  let X := correctionX b xstar ε χ

  have hX :
      |X y-X z| ≤ (L:ℝ)*|y-z| :=
    correctionX_lipschitz
      hb (show 0 ≤ (L:ℝ) by positivity)
      hχ y z

  have hEq :
      correctionPoint b xstar ε χ y -
        correctionPoint b xstar ε χ z =
      ((X y-X z:ℝ):ℂ) +
        I*((y-z:ℝ):ℂ) := by

    unfold correctionPoint cartPoint X

    push_cast

    ring

  rw [dist_eq_norm, hEq, Real.dist_eq]

  calc
    _ ≤
      ‖((X y-X z:ℝ):ℂ)‖ +
        ‖I*((y-z:ℝ):ℂ)‖ :=
      norm_add_le _ _

    _ = |X y-X z|+|y-z| := by
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, one_mul,
        Real.norm_eq_abs]

    _ ≤ ((L:ℝ)+1)*|y-z| := by
      linarith only [hX]

    _ = _ := by
      push_cast
      ring

/-- The Bochner density obtained using deriv
    of the complex path agrees a.e. with the
    usual graph tangent X' + i. -/
theorem correctionPoint_deriv_ae
    {b xstar ε : ℝ} {L : ℝ≥0}
    {χ : ℝ → ℝ}
    (hb : 0 ≤ b)
    (hχ : ∀ u ∈ Icc (-b) b,
      ∀ v ∈ Icc (-b) b,
        |χ u-χ v| ≤ (L:ℝ)*|u-v|) :
    ∀ᵐ y ∂volume,
      deriv (correctionPoint b xstar ε χ) y =
        ((deriv (correctionX b xstar ε χ) y
          : ℝ):ℂ)+I := by

  have hX :=
    correctionX_lipschitzWith
      (b := b) (xstar := xstar) (ε := ε)
      hb hχ

  filter_upwards
    [hX.ae_differentiableAt (μ := volume)]
    with y hy

  exact
    (graph_hasDerivAt
      (χ := correctionX b xstar ε χ)
      hy.hasDerivAt).deriv

/-- Actual contour density, with no arbitrary
    choice of tangent at a corner. -/
def correctionPathDensity
    (G : ℂ → ℂ) (γ : ℝ → ℂ) (y : ℝ) : ℂ :=
  G (γ y)*deriv γ y

/-- A primitive with continuous derivative on
    a compact convex carrier is Lipschitz there.

    Consequently its composition with a
    Lipschitz contour is absolutely continuous
    on each finite integration interval.

    This proves all regularity inputs of B9. -/
theorem primitive_FTC_lipschitz_path
    {G P : ℂ → ℂ} {γ : ℝ → ℂ}
    {S : Set ℂ} {l r : ℝ} {K : ℝ≥0}
    (hcompact : IsCompact S)
    (hconvex : Convex ℝ S)
    (hG : ContinuousOn G S)
    (hP : ∀ z ∈ S, HasDerivAt P (G z) z)
    (hLip : LipschitzWith K γ)
    (hmap : MapsTo γ (uIcc l r) S) :
    IntervalIntegrable
      (correctionPathDensity G γ)
      volume l r ∧
    (∫ y in l..r,
      correctionPathDensity G γ y) =
        P (γ r)-P (γ l) := by

  obtain ⟨B,hB⟩ :=
    hcompact.exists_bound_of_continuousOn hG

  let C : ℝ≥0 :=
    ⟨max B 0, le_max_right _ _⟩

  have hPLip : LipschitzOnWith C P S := by

    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (𝕜 := ℂ)

    · intro z hz
      exact (hP z hz).differentiableAt

    · intro z hz

      rw [(hP z hz).deriv]

      change ‖G z‖ ≤ max B 0

      exact (hB z hz).trans (le_max_left _ _)

    · exact hconvex

  have hComp (x : ℝ) (hx : x ∈ uIcc l r)
      (y : ℝ) (hy : y ∈ uIcc l r) :
      dist (P (γ x)) (P (γ y)) ≤
        ((C*K:ℝ≥0):ℝ)*dist x y := by

    calc
      _ ≤ (C:ℝ)*dist (γ x) (γ y) :=
        hPLip.dist_le_mul _ (hmap hx) _ (hmap hy)

      _ ≤ (C:ℝ)*((K:ℝ)*dist x y) :=
        mul_le_mul_of_nonneg_left
          (hLip.dist_le_mul x y)
          (by positivity)

      _ = _ := by
        push_cast
        ring

  have hReLip :
      LipschitzOnWith (C*K)
        (fun y => (P (γ y)).re)
        (uIcc l r) := by

    apply lipschitzOnWith_iff_dist_le_mul.mpr

    intro x hx y hy

    calc
      _ ≤ dist (P (γ x)) (P (γ y)) := by
        rw [Real.dist_eq, dist_eq_norm,
          ← Complex.sub_re]
        exact Complex.abs_re_le_norm _

      _ ≤ _ := hComp x hx y hy

  have hImLip :
      LipschitzOnWith (C*K)
        (fun y => (P (γ y)).im)
        (uIcc l r) := by

    apply lipschitzOnWith_iff_dist_le_mul.mpr

    intro x hx y hy

    calc
      _ ≤ dist (P (γ x)) (P (γ y)) := by
        rw [Real.dist_eq, dist_eq_norm,
          ← Complex.sub_im]
        exact Complex.abs_im_le_norm _

      _ ≤ _ := hComp x hx y hy

  have hReAC :=
    hReLip.absolutelyContinuousOnInterval

  have hImAC :=
    hImLip.absolutelyContinuousOnInterval

  have hGC :
      ContinuousOn (fun y => G (γ y))
        (uIcc l r) :=
    hG.comp hLip.continuous.continuousOn hmap

  have hGI :
      IntegrableOn (fun y => G (γ y))
        (uIcc l r) volume :=
    (intervalIntegrable_iff').mp
      hGC.intervalIntegrable

  have hDerMeas :
      AEStronglyMeasurable (deriv γ)
        (volume.restrict (uIcc l r)) :=
    aestronglyMeasurable_deriv γ _

  have hDerBound :
      ∀ᵐ y ∂volume.restrict (uIcc l r),
        ‖deriv γ y‖ ≤ (K:ℝ) :=
    Eventually.of_forall
      (fun y => norm_deriv_le_of_lipschitz hLip)

  have hI :
      IntervalIntegrable
        (correctionPathDensity G γ)
        volume l r := by

    apply (intervalIntegrable_iff').mpr

    unfold correctionPathDensity

    exact hGI.mul_bdd hDerMeas hDerBound

  have hder :
      ∀ᵐ y ∂volume,
        y ∈ uIcc l r →
          HasDerivAt γ (deriv γ y) y := by

    filter_upwards
      [hLip.ae_differentiableAt (μ := volume)]
      with y hy

    exact fun _ => hy.hasDerivAt

  refine ⟨hI, ?_⟩

  exact
    correction_path_primitive_FTC
      hP hmap hder hReAC hImAC hI

/-- Uniform real-coordinate bounds for the
    literal correction graph. -/
theorem correctionPoint_re_mem
    {b xstar ε l r : ℝ} {χ : ℝ → ℝ}
    (hb : 0 ≤ b)
    (hl : l ≤ xstar)
    (hr : xstar ≤ r)
    (hχ : ∀ y ∈ Icc (-b) b,
      χ y+ε^6 ≤ r)
    (y : ℝ) :
    (correctionPoint b xstar ε χ y).re
      ∈ Icc l r := by

  rw [correctionPoint, cartPoint_re,
    correctionX]

  exact
    ⟨hl.trans (le_max_left _ _),
      max_le hr
        (hχ _ (correctionHeight_mem hb y))⟩

/-- Both exterior pieces are the literal
    straight line at xstar. -/
theorem correctionPoint_eq_vertical_outside
    {b xstar ε : ℝ} {χ : ℝ → ℝ}
    (hb : 0 ≤ b)
    (hlo : χ (-b)+ε^6 ≤ xstar)
    (hhi : χ b+ε^6 ≤ xstar)
    {y : ℝ} (hy : b < |y|) :
    correctionPoint b xstar ε χ y =
      cartPoint xstar y := by

  unfold correctionPoint

  rw [correctionX_eq_tempo hb hlo hhi,
    if_neg (not_le_of_gt hy)]

end
end Nuttall.DeficitII
