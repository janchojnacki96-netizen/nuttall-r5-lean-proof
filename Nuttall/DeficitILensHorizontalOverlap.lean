import Nuttall.DeficitILensEndpointCutoff
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace Nuttall.DeficitI.LensHorizontalOverlap

open Set Filter
open scoped Topology ContDiff

open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

def graphPoint (χ : ℝ → ℝ) (y : ℝ) : ℂ :=
  (χ y : ℂ)+(y : ℂ)*Complex.I

def shiftedPoint
    (χ : ℝ → ℝ) (y d : ℝ) : ℂ :=
  graphPoint χ y+(d : ℂ)

def horizontalHeight
    (l : ℂ → ℂ) (χ : ℝ → ℝ)
    (y d : ℝ) : ℝ :=
  (l (shiftedPoint χ y d)).im

/-- The actual horizontal derivative at fixed y. -/
theorem horizontalHeight_hasDerivAt
    (l : ℂ → ℂ) (χ : ℝ → ℝ)
    (y d : ℝ) (L : ℂ)

    (hl :
      HasDerivAt l L (shiftedPoint χ y d)) :

    HasDerivAt (horizontalHeight l χ y)
      L.im d := by

  have hc :
      HasDerivAt (fun x : ℝ => (x : ℂ)) 1 d := by
    simpa only [Complex.ofReal_one] using
      (hasDerivAt_id' d).ofReal_comp

  have hp :
      HasDerivAt (shiftedPoint χ y) 1 d :=
    hc.const_add (graphPoint χ y)

  have H :
      HasDerivAt
        (fun x => l (shiftedPoint χ y x))
        L d := by
    change HasDerivAt (l ∘ shiftedPoint χ y) L d
    rw [← mul_one L]
    exact hl.comp d hp

  change HasDerivAt (Complex.imCLM ∘ fun x => l (shiftedPoint χ y x)) (Complex.imCLM L) d
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt d H

/-- Exact transverse derivative on the graph.

The graph identity is required locally in y,
not merely at the evaluation point. -/
theorem graph_horizontal_derivative
    (l : ℂ → ℂ) (χ : ℝ → ℝ)
    (y u : ℝ) (L : ℂ)

    (hχ : HasDerivAt χ u y)
    (hl : HasDerivAt l L (graphPoint χ y))

    (hzero :
      ∀ᶠ t in 𝓝 y,
        (l (graphPoint χ t)).im = 0) :

    |deriv (horizontalHeight l χ y) 0| =
      ‖L‖/Real.sqrt (1+u^2) := by

  have hc :
      HasDerivAt (fun x : ℝ => (x : ℂ)) 1 y := by
    simpa only [Complex.ofReal_one] using
      (hasDerivAt_id' y).ofReal_comp

  have hγ :
      HasDerivAt (graphPoint χ)
        ((u : ℂ)+Complex.I) y := by

    change HasDerivAt ((fun t : ℝ => (χ t : ℂ)) + (fun t : ℝ => (t : ℂ) * Complex.I)) ((u : ℂ)+Complex.I) y
    have hI : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I y := by
      simpa only [one_mul] using hc.mul_const Complex.I
    exact hχ.ofReal_comp.add hI

  have H :
      HasDerivAt (fun t => l (graphPoint χ t))
        (L*((u : ℂ)+Complex.I)) y :=
    hl.comp y hγ

  have him :
      HasDerivAt
        (fun t => (l (graphPoint χ t)).im)
        (L*((u : ℂ)+Complex.I)).im y := by

    change HasDerivAt (Complex.imCLM ∘ fun t => l (graphPoint χ t)) (Complex.imCLM (L*((u : ℂ)+Complex.I))) y
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt y H

  have hz :
      HasDerivAt
        (fun t => (l (graphPoint χ t)).im)
        0 y :=
    (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hzero

  have hrel :
      (L*((u : ℂ)+Complex.I)).im = 0 :=
    him.unique hz

  have hrel' : L.re = -(u*L.im) := by
    simp [Complex.mul_im] at hrel
    linarith

  have hrad : 0 ≤ 1+u^2 := by positivity

  have hs : 0 < Real.sqrt (1+u^2) :=
    Real.sqrt_pos.mpr (by positivity)

  have hsq :
      ‖L‖^2 =
        (|L.im| * Real.sqrt (1+u^2))^2 := by

    rw [Complex.sq_norm,
      Complex.normSq_apply, hrel',
      mul_pow, sq_abs, Real.sq_sqrt hrad]

    ring

  have hnon :
      0 ≤ |L.im| * Real.sqrt (1+u^2) :=
    by positivity

  have hn :
      ‖L‖ = |L.im| * Real.sqrt (1+u^2) := by

    apply le_antisymm

    · exact
        (sq_le_sq₀ (norm_nonneg L) hnon).mp
          hsq.le

    · exact
        (sq_le_sq₀ hnon (norm_nonneg L)).mp
          hsq.ge

  have hd :=
    horizontalHeight_hasDerivAt l χ y 0 L
      (by simpa [shiftedPoint] using hl)

  rw [hd.deriv]

  calc
    |L.im| =
        (|L.im| * Real.sqrt (1+u^2)) /
          Real.sqrt (1+u^2) := by

      field_simp [hs.ne']

    _ = _ := by rw [← hn]

/-- Sufficient quantitative extension of a
signed derivative bound from the graph.

The variation bound must be proved on the
actual physical strip. -/
theorem signed_band_of_variation
    (σ u v μ U : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hcenter : μ ≤ σ*u ∧ σ*u ≤ U)
    (hvar : |v-u| ≤ μ/2) :

    μ/2 ≤ σ*v ∧ σ*v ≤ U+μ/2 := by

  obtain ⟨hlo,hhi⟩ := abs_le.mp hvar

  rcases hσ with h | h <;>
    rw [h] at hcenter ⊢ <;>
    constructor <;>
    linarith only [
      hcenter.1,hcenter.2,hlo,hhi]

/-! Explicit uniform strip contract. -/

/-- A fixed horizontal strip over a patch Y.

η, m and M are external uniform constants.
L is the actual complex derivative of l.
σ records its fixed transverse sign. -/
structure HorizontalStrip
    (l L : ℂ → ℂ)
    (χ : ℝ → ℝ) (Y : Set ℝ)
    (σ η m M : ℝ) : Prop where

  hσ : σ = 1 ∨ σ = -1
  hη : 0 < η
  hm : 0 < m
  hmM : m ≤ M

  zero_height :
    ∀ y ∈ Y, horizontalHeight l χ y 0 = 0

  hder :
    ∀ y ∈ Y, ∀ d ∈ Icc (-η) η,
      HasDerivAt l
        (L (shiftedPoint χ y d))
        (shiftedPoint χ y d)

  hbound :
    ∀ y ∈ Y, ∀ d ∈ Icc (-η) η,
      m ≤ σ*(L (shiftedPoint χ y d)).im ∧
      σ*(L (shiftedPoint χ y d)).im ≤ M

def signedHeight
    (l : ℂ → ℂ) (χ : ℝ → ℝ)
    (σ y d : ℝ) : ℝ :=
  σ*horizontalHeight l χ y d

private theorem signedHeight_hasDerivAt
    {l L : ℂ → ℂ}
    {χ : ℝ → ℝ} {Y : Set ℝ}
    {σ η m M y d : ℝ}

    (B : HorizontalStrip l L χ Y σ η m M)
    (hy : y ∈ Y)
    (hd : d ∈ Icc (-η) η) :

    HasDerivAt (signedHeight l χ σ y)
      (σ*(L (shiftedPoint χ y d)).im) d :=

  (horizontalHeight_hasDerivAt l χ y d _
    (B.hder y hy d hd)).const_mul σ

/-- Two-sided quantitative increments.

This is the only mean-value step. -/
theorem horizontalStrip_increment
    {l L : ℂ → ℂ}
    {χ : ℝ → ℝ} {Y : Set ℝ}
    {σ η m M y a b : ℝ}

    (B : HorizontalStrip l L χ Y σ η m M)
    (hy : y ∈ Y)

    (ha : a ∈ Icc (-η) η)
    (hb : b ∈ Icc (-η) η)
    (hab : a ≤ b) :

    m*(b-a) ≤
      signedHeight l χ σ y b -
        signedHeight l χ σ y a ∧

    signedHeight l χ σ y b -
      signedHeight l χ σ y a ≤ M*(b-a) := by

  let D := Icc (-η) η
  let F := signedHeight l χ σ y

  have hc : ContinuousOn F D :=
    fun d hd =>
      (signedHeight_hasDerivAt B hy hd).continuousAt.continuousWithinAt

  have hd :
      DifferentiableOn ℝ F (interior D) :=
    fun d hd =>
      (signedHeight_hasDerivAt B hy
        (interior_subset hd)).differentiableAt.differentiableWithinAt

  have hlo :
      ∀ d ∈ interior D, m ≤ deriv F d := by

    intro d hd

    rw [(signedHeight_hasDerivAt B hy
      (interior_subset hd)).deriv]

    exact
      (B.hbound y hy d (interior_subset hd)).1

  have hhi :
      ∀ d ∈ interior D, deriv F d ≤ M := by

    intro d hd

    rw [(signedHeight_hasDerivAt B hy
      (interior_subset hd)).deriv]

    exact
      (B.hbound y hy d (interior_subset hd)).2

  exact ⟨
    (convex_Icc (-η) η).mul_sub_le_image_sub_of_le_deriv
        hc hd hlo a ha b hb hab,

    (convex_Icc (-η) η).image_sub_le_mul_sub_of_deriv_le
        hc hd hhi a ha b hb hab⟩

/-- Side labels are determined by displacement,
not by the sign of Im l. -/
def sideSign (right : Bool) : ℝ :=
  if right then 1 else -1

/-- Existence and uniqueness in the entire
fixed strip, plus the signed displacement
bounds for every solution. -/
theorem horizontal_offset_existsUnique
    {l L : ℂ → ℂ}
    {χ : ℝ → ℝ} {Y : Set ℝ}
    {σ η m M y ρ c₁ : ℝ}

    (B : HorizontalStrip l L χ Y σ η m M)
    (hy : y ∈ Y)

    (hρ : 0 < ρ)
    (hc : 0 < c₁)
    (hwidth : c₁*ρ ≤ m*η)

    (right : Bool) :

    (∃! d : ℝ,
      d ∈ Icc (-η) η ∧
      horizontalHeight l χ y d =
        σ*(sideSign right*(c₁*ρ))) ∧

    (∀ d ∈ Icc (-η) η,
      horizontalHeight l χ y d =
        σ*(sideSign right*(c₁*ρ)) →

      c₁*ρ/M ≤ sideSign right*d ∧
      sideSign right*d ≤ c₁*ρ/m ∧
      |d| = sideSign right*d) := by

  let F := signedHeight l χ σ y
  let t := sideSign right*(c₁*ρ)

  have hv : 0 < c₁*ρ := mul_pos hc hρ

  have hM : 0 < M := B.hm.trans_le B.hmM

  have h0 : (0 : ℝ) ∈ Icc (-η) η :=
    ⟨by linarith [B.hη], B.hη.le⟩

  have hF0 : F 0 = 0 := by
    simp [F,signedHeight,B.zero_height y hy]

  have hinc (a b : ℝ)
      (ha : a ∈ Icc (-η) η)
      (hb : b ∈ Icc (-η) η)
      (hab : a ≤ b) :

      m*(b-a) ≤ F b-F a ∧
        F b-F a ≤ M*(b-a) :=
    horizontalStrip_increment B hy ha hb hab

  have hneg : (-η : ℝ) ∈ Icc (-η) η :=
    ⟨le_rfl, by linarith [B.hη]⟩

  have hpos : η ∈ Icc (-η) η :=
    ⟨by linarith [B.hη], le_rfl⟩

  have hleft : F (-η) ≤ -(m*η) := by

    have H :=
      (hinc (-η) 0 hneg h0
        (by linarith [B.hη])).1

    rw [hF0] at H
    linarith only [H]

  have hright : m*η ≤ F η := by

    have H :=
      (hinc 0 η h0 hpos B.hη.le).1

    rw [hF0] at H
    linarith only [H]

  have htlo : -(m*η) ≤ t := by
    cases right <;>
      simp [t,sideSign] <;>
      linarith [hv.le,hwidth]

  have hthi : t ≤ m*η := by
    cases right <;>
      simp [t,sideSign] <;>
      linarith [hv.le,hwidth]

  have hcont : ContinuousOn F (Icc (-η) η) :=
    fun d hd =>
      (signedHeight_hasDerivAt B hy hd).continuousAt.continuousWithinAt

  have hequiv (d : ℝ) :
      horizontalHeight l χ y d = σ*t ↔
        F d = t := by

    rcases B.hσ with h | h

    · simp [F,signedHeight,h]

    · simp only [F,signedHeight,h,
        neg_mul,one_mul]

      constructor <;> intro H <;>
        linarith only [H]

  obtain ⟨d,hd,hdt⟩ :=
    intermediate_value_Icc
      (show -η ≤ η by linarith [B.hη])
      hcont
      (show t ∈ Icc (F (-η)) (F η) from
        ⟨hleft.trans htlo,hthi.trans hright⟩)

  constructor

  · refine ⟨d,⟨hd,(hequiv d).mpr hdt⟩,?_⟩

    intro e he

    have hFe : F e = F d :=
      ((hequiv e).mp he.2).trans hdt.symm

    rcases lt_trichotomy e d with h | h | h

    · have H := (hinc e d he.1 hd h.le).1
      rw [hFe,sub_self] at H

      exact (not_lt_of_ge H
        (mul_pos B.hm (sub_pos.mpr h))).elim

    · exact h

    · have H := (hinc d e hd he.1 h.le).1
      rw [hFe,sub_self] at H

      exact (not_lt_of_ge H
        (mul_pos B.hm (sub_pos.mpr h))).elim

  · intro e he heq

    have hFe := (hequiv e).mp heq

    cases right

    · have hf : F e = -(c₁*ρ) := by
        simpa [t,sideSign] using hFe

      have heneg : e < 0 := by

        by_contra! h

        have H := (hinc 0 e h0 he h).1

        rw [hF0,hf] at H

        have H0 :
            0 ≤ m*(e-0) :=
          mul_nonneg B.hm.le (sub_nonneg.mpr h)

        linarith only [H,H0,hv]

      obtain ⟨H1,H2⟩ :=
        hinc e 0 he h0 heneg.le

      rw [hF0,hf] at H1 H2

      simp only [sideSign,
        Bool.false_eq_true,if_false,
        neg_mul,one_mul]

      exact ⟨
        (div_le_iff₀ hM).2
          (by linarith only [H2]),

        (le_div_iff₀ B.hm).2
          (by linarith only [H1]),

        abs_of_neg heneg⟩

    · have hf : F e = c₁*ρ := by
        simpa [t,sideSign] using hFe

      have hepos : 0 < e := by

        by_contra! h

        have H := (hinc e 0 he h0 h).1

        rw [hF0,hf] at H

        have H0 :
            0 ≤ m*(0-e) :=
          mul_nonneg B.hm.le (sub_nonneg.mpr h)

        linarith only [H,H0,hv]

      obtain ⟨H1,H2⟩ :=
        hinc 0 e h0 he hepos.le

      rw [hF0,hf] at H1 H2

      simp only [sideSign,if_true,one_mul]

      exact ⟨
        (div_le_iff₀ hM).2
          (by linarith only [H2]),

        (le_div_iff₀ B.hm).2
          (by linarith only [H1]),

        abs_of_pos hepos⟩

/-! Fixed-width horizontal interpolation. -/

/-- Fixed transition interval [a,a+w] in y.

Reuse the already verified quintic cutoff.
Its width w is independent of ρ. -/
def overlapCutoff (a w y : ℝ) : ℝ :=
  lensCutoff w 1 (y-a+w)

theorem overlapCutoff_contDiff (a w : ℝ) :
    ContDiff ℝ 2 (overlapCutoff a w) :=

  (lensCutoff_contDiff w 1).comp
    (by fun_prop :
      ContDiff ℝ 2 (fun y : ℝ => y-a+w))

theorem overlapCutoff_range
    (a w y : ℝ) (hw : 0 < w) :

    0 ≤ overlapCutoff a w y ∧
      overlapCutoff a w y ≤ 1 :=

  (lensCutoff_bounds w 1 (y-a+w)
    (by simpa using hw)).1

theorem overlapCutoff_left
    (a w y : ℝ)
    (hw : 0 < w) (hy : y ≤ a) :

    overlapCutoff a w y = 0 :=

  (lensCutoff_left w 1 (y-a+w)
    (by simpa using hw)
    (by linarith)).1

theorem overlapCutoff_right
    (a w y : ℝ)
    (hw : 0 < w) (hy : a+w ≤ y) :

    overlapCutoff a w y = 1 :=

  (lensCutoff_right w 1 (y-a+w)
    (by simpa using hw)
    (by linarith)).1

def horizontalBlend
    (a w ρ : ℝ) (right : Bool)
    (d : ℝ → ℝ) (y : ℝ) : ℝ :=
  (1-overlapCutoff a w y)*d y +
    overlapCutoff a w y*(sideSign right*ρ)

/-- Convex blending preserves the side
and the quantitative displacement order. -/
theorem horizontalBlend_bounds
    (a w ρ lo hi : ℝ)
    (right : Bool)
    (d : ℝ → ℝ) (y : ℝ)

    (hw : 0 < w)

    (hlo : lo ≤ sideSign right*d y)
    (hhi : sideSign right*d y ≤ hi) :

    min lo ρ ≤
      sideSign right*horizontalBlend a w ρ right d y ∧

    sideSign right*horizontalBlend a w ρ right d y ≤
      max hi ρ := by

  let t := overlapCutoff a w y

  obtain ⟨ht0,ht1⟩ :=
    overlapCutoff_range a w y hw

  have heq :
      sideSign right*horizontalBlend a w ρ right d y =
        (1-t)*(sideSign right*d y)+t*ρ := by

    cases right <;>
      simp [horizontalBlend,sideSign,t] <;> ring

  rw [heq]

  constructor

  · calc
      min lo ρ =
          (1-t)*min lo ρ+t*min lo ρ := by ring

      _ ≤ _ :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            ((min_le_left lo ρ).trans hlo)
            (sub_nonneg.mpr ht1))

          (mul_le_mul_of_nonneg_left
            (min_le_right lo ρ) ht0)

  · calc
      _ ≤ (1-t)*max hi ρ+t*max hi ρ :=

        add_le_add
          (mul_le_mul_of_nonneg_left
            (hhi.trans (le_max_left hi ρ))
            (sub_nonneg.mpr ht1))

          (mul_le_mul_of_nonneg_left
            (le_max_right hi ρ) ht0)

      _ = _ := by ring

/-- The offset itself must supply C² regularity.

Pointwise IVT existence is not used as a
substitute for an implicit-function theorem. -/
theorem horizontalBlend_contDiffOn
    (a w ρ : ℝ) (right : Bool)
    (d : ℝ → ℝ) (Y : Set ℝ)

    (hd : ContDiffOn ℝ 2 d Y) :

    ContDiffOn ℝ 2
      (horizontalBlend a w ρ right d) Y := by

  have ht :
      ContDiffOn ℝ 2 (overlapCutoff a w) Y :=
    (overlapCutoff_contDiff a w).contDiffOn

  exact
    ((contDiffOn_const.sub ht).mul hd).add
      (ht.mul contDiffOn_const)

end

end Nuttall.DeficitI.LensHorizontalOverlap


