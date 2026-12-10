import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Tactic.Abel

namespace Nuttall.DeficitI.Airy.Saddle

open Set MeasureTheory Complex
open scoped Topology Interval

noncomputable section

variable {E : Type*}
  [NormedAddCommGroup E]
  [NormedSpace ℂ E]
  [CompleteSpace E]

/-- Oriented boundary integral of a rectangle.
The endpoints need not be ordered. -/
private def d7RectBoundary
    (f : ℂ → E)
    (x₀ x₁ y₀ y₁ : ℝ) : E :=

  (∫ x : ℝ in x₀..x₁, f (x+y₀*I)) -
  (∫ x : ℝ in x₀..x₁, f (x+y₁*I)) +
  I • (∫ y : ℝ in y₀..y₁, f (x₁+y*I)) -
  I • (∫ y : ℝ in y₀..y₁, f (x₀+y*I))

/-- A rectangle lying on one side of the real
axis has zero boundary integral.

Continuity is required on its closed boundary;
holomorphy is required only in its interior. -/
private theorem d7_rect_zero_one_side
    (f : ℂ → E) (U : Set ℂ)
    (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, z.im ≠ 0 →
      DifferentiableAt ℂ f z)

    (x₀ x₁ y₀ y₁ : ℝ)

    (hrect :
      uIcc x₀ x₁ ×ℂ uIcc y₀ y₁ ⊆ U)

    (hside :
      0 ≤ min y₀ y₁ ∨ max y₀ y₁ ≤ 0) :

    d7RectBoundary f x₀ x₁ y₀ y₁ = 0 := by

  have hcont :
      ContinuousOn f
        (uIcc x₀ x₁ ×ℂ uIcc y₀ y₁) :=
    hc.mono hrect

  have hdiff :
      DifferentiableOn ℂ f
        (Ioo (min x₀ x₁) (max x₀ x₁) ×ℂ
          Ioo (min y₀ y₁) (max y₀ y₁)) := by

    intro z hz

    obtain ⟨hx, hy⟩ :=
      Complex.mem_reProdIm.mp hz

    have hzU : z ∈ U :=
      hrect (Complex.mem_reProdIm.mpr
        ⟨⟨hx.1.le, hx.2.le⟩,
         ⟨hy.1.le, hy.2.le⟩⟩)

    have hne : z.im ≠ 0 := by

      rcases hside with hs | hs

      · exact ne_of_gt
          (lt_of_le_of_lt hs hy.1)

      · exact ne_of_lt
          (lt_of_lt_of_le hy.2 hs)

    exact (hd z hzU hne).differentiableWithinAt

  exact
    Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      f (Complex.mk x₀ y₀) (Complex.mk x₁ y₁)
      hcont hdiff

/-- Split any crossing rectangle at height zero.
The common horizontal edge cancels exactly.

Vertical integrals retain their original
orientation, even if y₁ < y₀. -/
private theorem d7_rect_zero
    (f : ℂ → E) (U : Set ℂ)
    (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, z.im ≠ 0 →
      DifferentiableAt ℂ f z)

    (x₀ x₁ y₀ y₁ : ℝ)

    (hrect :
      uIcc x₀ x₁ ×ℂ uIcc y₀ y₁ ⊆ U) :

    d7RectBoundary f x₀ x₁ y₀ y₁ = 0 := by

  by_cases hcross :
    (0 : ℝ) ∈ uIcc y₀ y₁

  · have hrect₀ :
        uIcc x₀ x₁ ×ℂ uIcc y₀ 0 ⊆ U := by

      intro z hz

      obtain ⟨hx, hy⟩ :=
        Complex.mem_reProdIm.mp hz

      exact hrect
        (Complex.mem_reProdIm.mpr
          ⟨hx, uIcc_subset_uIcc_left hcross hy⟩)

    have hrect₁ :
        uIcc x₀ x₁ ×ℂ uIcc 0 y₁ ⊆ U := by

      intro z hz

      obtain ⟨hx, hy⟩ :=
        Complex.mem_reProdIm.mp hz

      exact hrect
        (Complex.mem_reProdIm.mpr
          ⟨hx, uIcc_subset_uIcc_right hcross hy⟩)

    have hside₀ :
        0 ≤ min y₀ 0 ∨ max y₀ 0 ≤ 0 := by

      rcases le_total 0 y₀ with h | h

      · exact Or.inl (le_min h le_rfl)
      · exact Or.inr (max_le h le_rfl)

    have hside₁ :
        0 ≤ min 0 y₁ ∨ max 0 y₁ ≤ 0 := by

      rcases le_total 0 y₁ with h | h

      · exact Or.inl (le_min le_rfl h)
      · exact Or.inr (max_le le_rfl h)

    have H₀ :=
      d7_rect_zero_one_side
        f U hc hd x₀ x₁ y₀ 0
        hrect₀ hside₀

    have H₁ :=
      d7_rect_zero_one_side
        f U hc hd x₀ x₁ 0 y₁
        hrect₁ hside₁

    -- Continuity on each vertical segment.
    have hv (x : ℝ) (hx : x ∈ uIcc x₀ x₁) :
        ContinuousOn
          (fun y : ℝ => f (x+y*I))
          (uIcc y₀ y₁) := by

      have hp :
          Continuous
            (fun y : ℝ =>
              (x : ℂ)+(y : ℂ)*I) := by
        fun_prop

      refine hc.comp hp.continuousOn ?_

      intro y hy
      apply hrect
      apply Complex.mem_reProdIm.mpr

      exact ⟨
        by simpa [Complex.add_re, Complex.mul_re]
          using hx,
        by simpa [Complex.add_im, Complex.mul_im]
          using hy
      ⟩

    -- Exact addition of oriented intervals.
    have hV (x : ℝ) (hx : x ∈ uIcc x₀ x₁) :

        (∫ y : ℝ in y₀..0, f (x+y*I)) +
        (∫ y : ℝ in 0..y₁, f (x+y*I)) =
        (∫ y : ℝ in y₀..y₁, f (x+y*I)) :=

      intervalIntegral.integral_add_adjacent_intervals
        (((hv x hx).mono
          (uIcc_subset_uIcc_left hcross)).intervalIntegrable)
        (((hv x hx).mono
          (uIcc_subset_uIcc_right hcross)).intervalIntegrable)

    calc
      _ = d7RectBoundary f x₀ x₁ y₀ 0 +
            d7RectBoundary f x₀ x₁ 0 y₁ := by

        unfold d7RectBoundary

        rw [← hV x₁ right_mem_uIcc,
          ← hV x₀ left_mem_uIcc]

        simp only [smul_add]
        abel

      _ = 0 := by rw [H₀, H₁, add_zero]

  · have hside :
        0 ≤ min y₀ y₁ ∨ max y₀ y₁ ≤ 0 := by

      rcases le_total 0 (min y₀ y₁) with h | h

      · exact Or.inl h

      · by_cases hmax : max y₀ y₁ ≤ 0

        · exact Or.inr hmax

        · exact
            (hcross
              ⟨h, (lt_of_not_ge hmax).le⟩).elim

    exact d7_rect_zero_one_side
      f U hc hd x₀ x₁ y₀ y₁
      hrect hside

/-- Main straight-line theorem.

A continuous function on an open set,
holomorphic off the real axis, is holomorphic
on the entire open set. -/
theorem d7_holomorphic_across_real
    (f : ℂ → E) (U : Set ℂ)
    (hU : IsOpen U)
    (hc : ContinuousOn f U)
    (hd : ∀ z ∈ U, z.im ≠ 0 →
      DifferentiableAt ℂ f z) :

    DifferentiableOn ℂ f U := by

  apply
    (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn
      hU).mp

  refine ⟨?_, hc⟩

  intro z w hrect

  rw [← add_eq_zero_iff_eq_neg,
    Complex.wedgeIntegral_add_wedgeIntegral_eq]

  exact d7_rect_zero
    f U hc hd z.re w.re z.im w.im hrect

/-! Gluing two continuous traces. -/

def d7LineGlue
    (fp fm : ℂ → E) (z : ℂ) : E :=
  if 0 ≤ z.im then fp z else fm z

theorem d7LineGlue_upper
    (fp fm : ℂ → E)
    (z : ℂ) (hz : 0 ≤ z.im) :
    d7LineGlue fp fm z = fp z :=
  if_pos hz

theorem d7LineGlue_lower
    (fp fm : ℂ → E)
    (z : ℂ) (hz : z.im ≤ 0)
    (heq : z.im = 0 → fp z = fm z) :
    d7LineGlue fp fm z = fm z := by

  unfold d7LineGlue

  by_cases h : 0 ≤ z.im

  · rw [if_pos h, heq (le_antisymm hz h)]

  · rw [if_neg h]

/-- Equality of the continuous closed-half traces
is sufficient for continuity of the glued function. -/
theorem d7_line_glue_continuous
    (fp fm : ℂ → E) (U : Set ℂ)

    (hcp : ContinuousOn fp
      (U ∩ {z : ℂ | 0 ≤ z.im}))

    (hcm : ContinuousOn fm
      (U ∩ {z : ℂ | z.im ≤ 0}))

    (heq : ∀ z ∈ U, z.im = 0 →
      fp z = fm z) :

    ContinuousOn (d7LineGlue fp fm) U := by

  have hp :
      ContinuousOn (d7LineGlue fp fm)
        (U ∩ {z : ℂ | 0 ≤ z.im}) := by

    apply hcp.congr
    intro z hz
    exact d7LineGlue_upper fp fm z hz.2

  have hm :
      ContinuousOn (d7LineGlue fp fm)
        (U ∩ {z : ℂ | z.im ≤ 0}) := by

    apply hcm.congr
    intro z hz

    exact d7LineGlue_lower
      fp fm z hz.2 (heq z hz.1)

  have hcover :
      (U ∩ {z : ℂ | 0 ≤ z.im}) ∪
        (U ∩ {z : ℂ | z.im ≤ 0}) = U := by

    ext z
    constructor

    · rintro (hz | hz) <;> exact hz.1

    · intro hz

      rcases le_total 0 z.im with h | h

      · exact Or.inl ⟨hz,h⟩
      · exact Or.inr ⟨hz,h⟩

  intro z hz
  rw [← hcover]

  apply ContinuousWithinAt.union

  · by_cases h : 0 ≤ z.im

    · exact hp z ⟨hz,h⟩

    · apply continuousWithinAt_of_notMem_closure
      intro hcl

      have H :
          closure (U ∩ {w : ℂ | 0 ≤ w.im}) ⊆
            {w : ℂ | 0 ≤ w.im} :=

        closure_minimal inter_subset_right
          (isClosed_le continuous_const
            Complex.continuous_im)

      exact h (H hcl)

  · by_cases h : z.im ≤ 0

    · exact hm z ⟨hz,h⟩

    · apply continuousWithinAt_of_notMem_closure
      intro hcl

      have H :
          closure (U ∩ {w : ℂ | w.im ≤ 0}) ⊆
            {w : ℂ | w.im ≤ 0} :=

        closure_minimal inter_subset_right
          (isClosed_le Complex.continuous_im
            continuous_const)

      exact h (H hcl)

/-- Holomorphic gluing across a straight line.

The two branches are continuous on their
closed halves, holomorphic on the interiors,
and agree on the real-axis trace. -/
theorem d7_line_glue_holomorphic
    (fp fm : ℂ → E) (U : Set ℂ)
    (hU : IsOpen U)

    (hcp : ContinuousOn fp
      (U ∩ {z : ℂ | 0 ≤ z.im}))

    (hcm : ContinuousOn fm
      (U ∩ {z : ℂ | z.im ≤ 0}))

    (hdp : DifferentiableOn ℂ fp
      (U ∩ {z : ℂ | 0 < z.im}))

    (hdm : DifferentiableOn ℂ fm
      (U ∩ {z : ℂ | z.im < 0}))

    (heq : ∀ z ∈ U, z.im = 0 →
      fp z = fm z) :

    DifferentiableOn ℂ
      (d7LineGlue fp fm) U := by

  have hc :=
    d7_line_glue_continuous
      fp fm U hcp hcm heq

  have hp :
      DifferentiableOn ℂ (d7LineGlue fp fm)
        (U ∩ {z : ℂ | 0 < z.im}) := by

    apply hdp.congr
    intro z hz

    exact d7LineGlue_upper fp fm z hz.2.le

  have hm :
      DifferentiableOn ℂ (d7LineGlue fp fm)
        (U ∩ {z : ℂ | z.im < 0}) := by

    apply hdm.congr
    intro z hz

    unfold d7LineGlue
    exact if_neg (not_le.mpr hz.2)

  apply d7_holomorphic_across_real
    (d7LineGlue fp fm) U hU hc

  intro z hz hne

  rcases lt_or_gt_of_ne hne with h | h

  · exact hm.differentiableAt
      ((hU.inter
        (isOpen_lt Complex.continuous_im
          continuous_const)).mem_nhds ⟨hz,h⟩)

  · exact hp.differentiableAt
      ((hU.inter
        (isOpen_lt continuous_const
          Complex.continuous_im)).mem_nhds ⟨hz,h⟩)

/-! Transfer through a local analytic chart. -/

/-- Holomorphic gluing through a supplied
biholomorphic chart.

χ maps straight coordinates to physical ones.
ψ is the inverse chart.

No existence theorem for a physical chart
is assumed or asserted here. -/
theorem d7_analytic_chart_glue
    (fp fm : ℂ → E)
    (U V : Set ℂ)
    (χ ψ : ℂ → ℂ)

    (hU : IsOpen U)

    (hχ : DifferentiableOn ℂ χ U)
    (hψ : DifferentiableOn ℂ ψ V)

    (hχmap : MapsTo χ U V)
    (hψmap : MapsTo ψ V U)

    (hψχ : ∀ w ∈ U, ψ (χ w) = w)
    (hχψ : ∀ z ∈ V, χ (ψ z) = z)

    (hcp : ContinuousOn fp
      (V ∩ {z : ℂ | 0 ≤ (ψ z).im}))

    (hcm : ContinuousOn fm
      (V ∩ {z : ℂ | (ψ z).im ≤ 0}))

    (hdp : DifferentiableOn ℂ fp
      (V ∩ {z : ℂ | 0 < (ψ z).im}))

    (hdm : DifferentiableOn ℂ fm
      (V ∩ {z : ℂ | (ψ z).im < 0}))

    (heq : ∀ z ∈ V, (ψ z).im = 0 →
      fp z = fm z) :

    DifferentiableOn ℂ
      (fun z : ℂ =>
        if 0 ≤ (ψ z).im then fp z else fm z)
      V := by

  -- A single transport lemma for all four halves.
  have hmap (s : Set ℂ) :
      MapsTo χ (U ∩ s) (V ∩ ψ ⁻¹' s) := by

    intro w hw
    refine ⟨hχmap hw.1, ?_⟩

    change ψ (χ w) ∈ s
    rw [hψχ w hw.1]
    exact hw.2

  have hcp' :
      ContinuousOn (fp ∘ χ)
        (U ∩ {w : ℂ | 0 ≤ w.im}) :=

    hcp.comp
      (hχ.continuousOn.mono inter_subset_left)
      (hmap _)

  have hcm' :
      ContinuousOn (fm ∘ χ)
        (U ∩ {w : ℂ | w.im ≤ 0}) :=

    hcm.comp
      (hχ.continuousOn.mono inter_subset_left)
      (hmap _)

  have hdp' :
      DifferentiableOn ℂ (fp ∘ χ)
        (U ∩ {w : ℂ | 0 < w.im}) :=

    hdp.comp
      (hχ.mono inter_subset_left)
      (hmap _)

  have hdm' :
      DifferentiableOn ℂ (fm ∘ χ)
        (U ∩ {w : ℂ | w.im < 0}) :=

    hdm.comp
      (hχ.mono inter_subset_left)
      (hmap _)

  have heq' :
      ∀ w ∈ U, w.im = 0 →
        (fp ∘ χ) w = (fm ∘ χ) w := by

    intro w hw him

    apply heq (χ w) (hχmap hw)

    rw [hψχ w hw]
    exact him

  have H :=
    d7_line_glue_holomorphic
      (fp ∘ χ) (fm ∘ χ) U hU
      hcp' hcm' hdp' hdm' heq'

  -- Return to physical coordinates.
  apply (H.comp hψ hψmap).congr

  intro z hz

  simp only [Function.comp_apply,
    d7LineGlue, hχψ z hz]

end

end Nuttall.DeficitI.Airy.Saddle

#print axioms Nuttall.DeficitI.Airy.Saddle.d7_holomorphic_across_real
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_line_glue_continuous
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_line_glue_holomorphic
#print axioms Nuttall.DeficitI.Airy.Saddle.d7_analytic_chart_glue

