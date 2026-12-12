import Nuttall.DeficitIISlitPrimitive
import Nuttall.DeficitIPhysicalMomentSourceGeometry
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open scoped Interval Topology

noncomputable section

set_option autoImplicit false

/-- The signed base contour lies in the slit plane
    whenever its compact cut does. -/
theorem firstModeBase_mem_slitPlane
    {a b : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b)
    (hCut : curvedCut b χ ⊆ Complex.slitPlane)
    (y : ℝ) :
    physicalMomentPoint a b χ y ∈
      Complex.slitPlane := by

  by_cases hy : y ∈ Ioo (-b) b

  · rw [physicalMomentPoint,if_pos hy]
    apply hCut
    exact
      ⟨by simpa only [cartPoint_im] using
          Ioo_subset_Icc_self hy,
        by simp only [cartPoint_re,cartPoint_im]⟩

  · have hy0 : y ≠ 0 := by
      intro H
      subst y
      exact hy ⟨by linarith,hb⟩

    rw [physicalMomentPoint,if_neg hy]

    apply Complex.mem_slitPlane_iff.mpr
    exact Or.inr (by simpa only [cartPoint_im]
      using hy0)

/-- Exact derivative away from the two joining
    points. Both physical tails point upward. -/
theorem firstModeBase_hasDerivAt
    {a b y : ℝ} {χ : ℝ → ℝ}
    (hder : ∀ t ∈ Ioo (-b) b,
      HasDerivAt χ (deriv χ t) t)
    (hy₁ : y ≠ -b)
    (hy₂ : y ≠ b) :
    HasDerivAt
      (physicalMomentPoint a b χ)
      (physicalMomentTangent b (deriv χ) y)
      y := by

  by_cases hy : y ∈ Ioo (-b) b

  · rw [physicalMomentTangent,if_pos hy]

    apply
      (graph_hasDerivAt (χ := χ)
        (hder y hy)).congr_of_eventuallyEq

    filter_upwards
      [isOpen_Ioo.mem_nhds hy] with t ht

    simp [physicalMomentPoint,ht]

  · rw [physicalMomentTangent,if_neg hy]

    have hside :
        y ∈ Iio (-b) ∪ Ioi b := by

      rcases lt_or_ge y (-b) with h | h

      · exact Or.inl h

      · right
        change b < y

        by_contra! H

        exact hy
          ⟨lt_of_le_of_ne h hy₁.symm,
            lt_of_le_of_ne H hy₂⟩

    apply
      (vertical_hasDerivAt a y).
        congr_of_eventuallyEq

    filter_upwards
      [(isOpen_Iio.union isOpen_Ioi).
        mem_nhds hside] with t ht

    have ht' : t ∉ Ioo (-b) b := by
      intro H
      rcases ht with h | h
      · exact (not_lt_of_ge h.le) H.1
      · exact (not_lt_of_ge h.le) H.2

    simp [physicalMomentPoint,ht']

/-- Finite contour identity for a holomorphic
    function on the slit plane.

    x₀ need not lie to the left of the base
    contour. Horizontal integrals are oriented
    from x₀ to a, even if a is negative. -/
theorem firstMode_base_rectangle_eq
    {G : ℂ → ℂ}
    {a b x₀ T : ℝ} {χ : ℝ → ℝ}
    (hG : AnalyticOnNhd ℂ G Complex.slitPlane)
    (hb : 0 < b)
    (hx₀ : 0 < x₀)
    (hT : b < T)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b)=a ∧ χ b=a)
    (hder : ∀ y ∈ Ioo (-b) b,
      HasDerivAt χ (deriv χ y) y)
    (hCut : curvedCut b χ ⊆ Complex.slitPlane)
    (hI : Integrable (fun y =>
      G (physicalMomentPoint a b χ y) *
        physicalMomentTangent b (deriv χ) y))
    (hLine : Integrable (fun y =>
      G (cartPoint x₀ y)*I)) :
    (∫ y in (-T)..T,
      G (physicalMomentPoint a b χ y) *
        physicalMomentTangent b (deriv χ) y) -
      (∫ y in (-T)..T,
        G (cartPoint x₀ y)*I) =
      (∫ x in x₀..a, G (cartPoint x T)) -
      (∫ x in x₀..a, G (cartPoint x (-T))) := by

  let γ := physicalMomentPoint a b χ
  let g (y : ℝ) :=
    G (γ y)*physicalMomentTangent b (deriv χ) y

  have hT₀ : 0 < T := hb.trans hT
  have horder : -T ≤ T := by linarith

  have hγc : Continuous γ :=
    physicalMomentPoint_continuous hχ hends

  have hVc : Continuous (cartPoint x₀) := by
    unfold cartPoint
    fun_prop

  have hHc (Y : ℝ) :
      Continuous (fun x : ℝ => cartPoint x Y) := by
    unfold cartPoint
    fun_prop

  let S₁ := γ '' Icc (-T) T
  let S₂ := cartPoint x₀ '' Icc (-T) T
  let S₃ := (fun x : ℝ => cartPoint x T) ''
    uIcc x₀ a
  let S₄ := (fun x : ℝ => cartPoint x (-T)) ''
    uIcc x₀ a

  let S := (S₁ ∪ S₂) ∪ (S₃ ∪ S₄)

  have hS : IsCompact S :=
    ((isCompact_Icc.image hγc).union
      (isCompact_Icc.image hVc)).union
        ((isCompact_uIcc.image (hHc T)).union
          (isCompact_uIcc.image (hHc (-T))))

  have hmapγ (y : ℝ) (hy : y ∈ Icc (-T) T) :
      γ y ∈ S :=
    Or.inl (Or.inl ⟨y,hy,rfl⟩)

  have hmapV (y : ℝ) (hy : y ∈ Icc (-T) T) :
      cartPoint x₀ y ∈ S :=
    Or.inl (Or.inr ⟨y,hy,rfl⟩)

  have hmapHPlus (x : ℝ) (hx : x ∈ uIcc x₀ a) :
      cartPoint x T ∈ S :=
    Or.inr (Or.inl ⟨x,hx,rfl⟩)

  have hmapHMinus (x : ℝ) (hx : x ∈ uIcc x₀ a) :
      cartPoint x (-T) ∈ S :=
    Or.inr (Or.inr ⟨x,hx,rfl⟩)

  have hne : S.Nonempty :=
    ⟨γ 0,hmapγ 0 ⟨by linarith,hT₀.le⟩⟩

  have hSub : S ⊆ Complex.slitPlane := by

    intro z hz

    change z ∈ (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) at hz

    rcases hz with (hz | hz) | (hz | hz)

    · rcases hz with ⟨y,hy,rfl⟩
      exact firstModeBase_mem_slitPlane hb hCut y

    · rcases hz with ⟨y,hy,rfl⟩
      exact Complex.mem_slitPlane_iff.mpr
        (Or.inl (by simpa using hx₀))

    · rcases hz with ⟨x,hx,rfl⟩
      exact Complex.mem_slitPlane_iff.mpr
        (Or.inr (by simpa using hT₀.ne'))

    · rcases hz with ⟨x,hx,rfl⟩
      exact Complex.mem_slitPlane_iff.mpr
        (Or.inr (by simpa using hT₀.ne'))

  obtain ⟨P,hP⟩ :=
    slit_primitive_on_compact hG hS hne hSub

  have hPC : ContinuousOn P S :=
    fun z hz => (hP z hz).
      continuousAt.continuousWithinAt

  have hGC : ContinuousOn G S :=
    hG.continuousOn.mono hSub

  have hFTC
      (l r : ℝ) (hlr : l ≤ r)
      (hsub : Icc l r ⊆ Icc (-T) T)
      (htips : ∀ y ∈ Ioo l r,
        y ≠ -b ∧ y ≠ b) :
      (∫ y in l..r, g y) =
        P (γ r)-P (γ l) := by

    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun y => P (γ y)) hlr

    · exact hPC.comp hγc.continuousOn
        (fun y hy => hmapγ y (hsub hy))

    · intro y hy

      have hγD :=
        firstModeBase_hasDerivAt hder
          (htips y hy).1 (htips y hy).2

      exact
        (hP _ (hmapγ y
          (hsub (Ioo_subset_Icc_self hy)))).comp
            (h := γ) y hγD

    · exact hI.intervalIntegrable

  have H₁ :=
    hFTC (-T) (-b)
      (by linarith)
      (Icc_subset_Icc le_rfl (by linarith))
      (by
        intro y hy
        exact ⟨ne_of_lt hy.2,
          ne_of_lt
            (hy.2.trans (by linarith))⟩)

  have H₂ :=
    hFTC (-b) b
      (by linarith)
      (Icc_subset_Icc
        (by linarith) hT.le)
      (by
        intro y hy
        exact ⟨ne_of_gt hy.1,ne_of_lt hy.2⟩)

  have H₃ :=
    hFTC b T hT.le
      (Icc_subset_Icc (by linarith) le_rfl)
      (by
        intro y hy
        exact ⟨ne_of_gt
          ((show -b < b by linarith).trans hy.1),
          ne_of_gt hy.1⟩)

  have hI₁ : IntervalIntegrable g volume (-T) (-b) :=
    hI.intervalIntegrable
  have hI₂ : IntervalIntegrable g volume (-b) b :=
    hI.intervalIntegrable
  have hI₃ : IntervalIntegrable g volume b T :=
    hI.intervalIntegrable

  have hΓ :
      (∫ y in (-T)..T,g y) =
        P (cartPoint a T)-P (cartPoint a (-T)) := by

    have hePlus : γ T = cartPoint a T := by
      unfold γ physicalMomentPoint
      rw [if_neg (fun H =>
        (not_lt_of_ge hT.le) H.2)]

    have heMinus : γ (-T) = cartPoint a (-T) := by
      unfold γ physicalMomentPoint
      rw [if_neg (fun H => by linarith [H.1])]

    calc
      _ =
        ((∫ y in (-T)..(-b),g y) +
          (∫ y in (-b)..b,g y)) +
            (∫ y in b..T,g y) := by

        rw [intervalIntegral.integral_add_adjacent_intervals
          hI₁ hI₂,
          intervalIntegral.integral_add_adjacent_intervals
            (hI₁.trans hI₂) hI₃]

      _ = _ := by
        rw [H₁,H₂,H₃,hePlus,heMinus]
        ring

  have hV :
      (∫ y in (-T)..T,G (cartPoint x₀ y)*I) =
        P (cartPoint x₀ T) -
          P (cartPoint x₀ (-T)) := by

    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => P (cartPoint x₀ y))

    · intro y hy

      rw [uIcc_of_le horder] at hy

      exact
        (hP _ (hmapV y hy)).comp
          (h := cartPoint x₀) y
          (vertical_hasDerivAt x₀ y)

    · exact hLine.intervalIntegrable

  have hHoriz (Y : ℝ)
      (hmap : ∀ x ∈ uIcc x₀ a,
        cartPoint x Y ∈ S) :
      (∫ x in x₀..a,G (cartPoint x Y)) =
        P (cartPoint a Y)-P (cartPoint x₀ Y) := by

    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => P (cartPoint x Y))

    · intro x hx

      simpa only [Function.comp_def,mul_one] using
        (hP _ (hmap x hx)).comp
          (h := fun x => cartPoint x Y)
          x (horizontal_hasDerivAt Y x)

    · exact
        (hGC.comp (hHc Y).continuousOn
          hmap).intervalIntegrable

  change
    (∫ y in (-T)..T,g y) -
      (∫ y in (-T)..T,G (cartPoint x₀ y)*I) = _

  rw [hΓ,hV,hHoriz T hmapHPlus,
    hHoriz (-T) hmapHMinus]

  ring

end
end Nuttall.DeficitII
