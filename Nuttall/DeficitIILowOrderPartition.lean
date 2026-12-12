import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Nuttall.DeficitII

open MeasureTheory
open scoped BigOperators

noncomputable section

variable {α : Type*} [MeasurableSpace α]

/-- Integral on a genuine restricted product measure. -/
def c8Rect
    (μ : Measure α)
    (G : α × α → ℂ)
    (S T : Set α) : ℂ :=
  ∫ z, G z ∂((μ.restrict S).prod (μ.restrict T))

/-- Complement of the four near rectangles. -/
def c8FarPairs (U V : Set α) : Set (α × α) :=
  ((U ∪ V) ×ˢ (U ∪ V))ᶜ

section Partition

variable (μ : Measure α) [SigmaFinite μ]

/-- The C4 product space and the ordinary Cartesian
product carry the same integral under enumeration. -/
theorem c8_integral_finTwo
    (G : α × α → ℂ) :
    (∫ x : Fin 2 → α, G (x 0, x 1)
      ∂(Measure.pi (fun _ : Fin 2 => μ))) =
    ∫ z, G z ∂(μ.prod μ) := by
  exact
    (measurePreserving_finTwoArrow μ).integral_comp' G

theorem c8_rect_eq_setIntegral
    (G : α × α → ℂ)
    (S T : Set α) :
    c8Rect μ G S T =
      ∫ z in S ×ˢ T, G z ∂(μ.prod μ) := by
  unfold c8Rect
  rw [Measure.prod_restrict]

/-- Split the first coordinate of a rectangle. -/
theorem c8_rect_union_left
    (G : α × α → ℂ)
    (hG : Integrable G (μ.prod μ))
    (U V T : Set α)
    (hUV : Disjoint U V)
    (hV : MeasurableSet V)
    (hT : MeasurableSet T) :
    c8Rect μ G (U ∪ V) T =
      c8Rect μ G U T + c8Rect μ G V T := by
  simp only [c8_rect_eq_setIntegral, Set.union_prod]
  exact setIntegral_union
    (Set.disjoint_prod.mpr (Or.inl hUV))
    (hV.prod hT)
    hG.integrableOn hG.integrableOn

/-- Split the second coordinate of a rectangle. -/
theorem c8_rect_union_right
    (G : α × α → ℂ)
    (hG : Integrable G (μ.prod μ))
    (S U V : Set α)
    (hUV : Disjoint U V)
    (hS : MeasurableSet S)
    (hV : MeasurableSet V) :
    c8Rect μ G S (U ∪ V) =
      c8Rect μ G S U + c8Rect μ G S V := by
  simp only [c8_rect_eq_setIntegral, Set.prod_union]
  exact setIntegral_union
    (Set.disjoint_prod.mpr (Or.inr hUV))
    (hS.prod hV)
    hG.integrableOn hG.integrableOn

/-- Exact decomposition of the near product region. -/
theorem c8_four_rectangles
    (G : α × α → ℂ)
    (hG : Integrable G (μ.prod μ))
    (U V : Set α)
    (hU : MeasurableSet U)
    (hV : MeasurableSet V)
    (hUV : Disjoint U V) :
    c8Rect μ G (U ∪ V) (U ∪ V) =
      (c8Rect μ G U U + c8Rect μ G U V) +
      (c8Rect μ G V U + c8Rect μ G V V) := by
  rw [c8_rect_union_left μ G hG U V (U ∪ V)
    hUV hV (hU.union hV)]
  rw [c8_rect_union_right μ G hG U U V hUV hU hV,
    c8_rect_union_right μ G hG V U V hUV hV hV]

/-- Full integral: four near rectangles and one
remainder containing every pair with a far point. -/
theorem c8_pair_partition
    (G : α × α → ℂ)
    (hG : Integrable G (μ.prod μ))
    (U V : Set α)
    (hU : MeasurableSet U)
    (hV : MeasurableSet V)
    (hUV : Disjoint U V) :
    (∫ z, G z ∂(μ.prod μ)) =
      ((c8Rect μ G U U + c8Rect μ G U V) +
        (c8Rect μ G V U + c8Rect μ G V V)) +
      (∫ z in c8FarPairs U V, G z ∂(μ.prod μ)) := by
  have hN : MeasurableSet (U ∪ V) := hU.union hV
  calc
    _ = c8Rect μ G (U ∪ V) (U ∪ V) +
          (∫ z in c8FarPairs U V,
            G z ∂(μ.prod μ)) := by
      rw [c8_rect_eq_setIntegral, c8FarPairs]
      exact
        (integral_add_compl (hN.prod hN) hG).symm
    _ = _ := by
      rw [c8_four_rectangles μ G hG U V hU hV hUV]

/-- First-order decomposition. -/
theorem c8_single_partition
    (G : α → ℂ)
    (hG : Integrable G μ)
    (U V : Set α)
    (hU : MeasurableSet U)
    (hV : MeasurableSet V)
    (hUV : Disjoint U V) :
    (∫ x, G x ∂μ) =
      ((∫ x in U, G x ∂μ) +
        (∫ x in V, G x ∂μ)) +
      (∫ x in (U ∪ V)ᶜ, G x ∂μ) := by
  calc
    _ = (∫ x in U ∪ V, G x ∂μ) +
          (∫ x in (U ∪ V)ᶜ, G x ∂μ) :=
      (integral_add_compl (hU.union hV) hG).symm
    _ = _ := by
      rw [setIntegral_union hUV hV
        hG.integrableOn hG.integrableOn]

end Partition

def c8Mass
    (μ : Measure α)
    (w : α → ℂ)
    (S : Set α) : ℂ :=
  ∫ x in S, w x ∂μ

def c8AbsMass
    (μ : Measure α)
    (w : α → ℂ)
    (S : Set α) : ℝ :=
  ∫ x in S, ‖w x‖ ∂μ

def c8WeightedPair
    (D : α × α → ℂ)
    (w : α → ℂ) :
    α × α → ℂ :=
  fun z => D z * (w z.1 * w z.2)

/-- Generic error estimate on a measurable set. -/
theorem c8_set_error
    {β : Type*} [MeasurableSpace β]
    (ν : Measure β)
    (S : Set β)
    (hS : MeasurableSet S)
    (f g : β → ℂ)
    (r : β → ℝ)
    (hf : Integrable f ν)
    (hg : Integrable g ν)
    (hr : Integrable r ν)
    (h : ∀ x ∈ S, ‖f x - g x‖ ≤ r x) :
    ‖(∫ x in S, f x ∂ν) -
      (∫ x in S, g x ∂ν)‖ ≤
      ∫ x in S, r x ∂ν := by
  have hf' : Integrable f (ν.restrict S) :=
    hf.restrict
  have hg' : Integrable g (ν.restrict S) :=
    hg.restrict
  have hd : Integrable
      (fun x => f x - g x) (ν.restrict S) :=
    hf'.sub' hg'
  rw [← integral_sub hf' hg']
  exact
    (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on
        hd.norm hr.integrableOn hS h)

section Weighted

variable (μ : Measure α) [SigmaFinite μ]

/-- Frozen determinant on a restricted product
factors into two complex masses. -/
theorem c8_rect_frozen
    (w : α → ℂ)
    (S T : Set α)
    (d : ℂ) :
    c8Rect μ
      (fun z => d * (w z.1 * w z.2)) S T =
      d * (c8Mass μ w S * c8Mass μ w T) := by
  rw [c8_rect_eq_setIntegral,
    integral_const_mul, setIntegral_prod_mul]
  rfl

/-- Error of freezing a determinant on one rectangle.
The bound uses absolute masses, not absolute values
of complex masses. -/
theorem c8_rect_error
    (D : α × α → ℂ)
    (w : α → ℂ)
    (hw : Integrable w μ)
    (hG : Integrable (c8WeightedPair D w)
      (μ.prod μ))
    (S T : Set α)
    (hS : MeasurableSet S)
    (hT : MeasurableSet T)
    (d : ℂ)
    (η : ℝ)
    (hD : ∀ z ∈ S ×ˢ T, ‖D z - d‖ ≤ η) :
    ‖c8Rect μ (c8WeightedPair D w) S T -
      d * (c8Mass μ w S * c8Mass μ w T)‖ ≤
      η * (c8AbsMass μ w S * c8AbsMass μ w T) := by
  have hfrozen : Integrable
      (fun z : α × α => d * (w z.1 * w z.2))
      (μ.prod μ) :=
    (hw.mul_prod hw).const_mul d
  have hr : Integrable
      (fun z : α × α =>
        η * (‖w z.1‖ * ‖w z.2‖))
      (μ.prod μ) :=
    (hw.norm.mul_prod hw.norm).const_mul η
  have H := c8_set_error
    (μ.prod μ) (S ×ˢ T) (hS.prod hT)
    (c8WeightedPair D w)
    (fun z => d * (w z.1 * w z.2))
    (fun z => η * (‖w z.1‖ * ‖w z.2‖))
    hG hfrozen hr
    (by
      intro z hz
      unfold c8WeightedPair
      rw [← sub_mul, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hD z hz)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  calc
    _ = ‖(∫ z in S ×ˢ T,
            c8WeightedPair D w z ∂(μ.prod μ)) -
          (∫ z in S ×ˢ T,
            d * (w z.1 * w z.2) ∂(μ.prod μ))‖ := by
      rw [← c8_rect_frozen μ w S T d]
      simp only [c8_rect_eq_setIntegral]
    _ ≤ _ := by
      have hprod := setIntegral_prod_mul (μ := μ) (ν := μ)
        (fun x : α => ‖w x‖) (fun x : α => ‖w x‖) S T
      simp only [integral_const_mul] at H
      rw [hprod] at H
      rw [integral_const_mul]
      exact H

/-- Exact cancellation of the factor two
for the two frozen mixed rectangles. -/
theorem c8_mixed_factor
    (w : α → ℂ)
    (U V : Set α)
    (d : ℂ) :
    (c8Rect μ
        (fun z => d * (w z.1 * w z.2)) U V +
      c8Rect μ
        (fun z => d * (w z.1 * w z.2)) V U) / 2 =
      d * (c8Mass μ w U * c8Mass μ w V) := by
  rw [c8_rect_frozen, c8_rect_frozen]
  ring

/-- Additivity of the absolute mass of the near region. -/
theorem c8_absMass_union
    (w : α → ℂ)
    (hw : Integrable w μ)
    (U V : Set α)
    (hV : MeasurableSet V)
    (hUV : Disjoint U V) :
    c8AbsMass μ w (U ∪ V) =
      c8AbsMass μ w U + c8AbsMass μ w V := by
  unfold c8AbsMass
  exact setIntegral_union hUV hV
    hw.norm.integrableOn hw.norm.integrableOn

/-- Exact absolute product mass of all pairs
with at least one far coordinate. -/
theorem c8_far_pair_mass
    (w : α → ℂ)
    (hw : Integrable w μ)
    (U V : Set α)
    (hU : MeasurableSet U)
    (hV : MeasurableSet V)
    (hUV : Disjoint U V) :
    (∫ z in c8FarPairs U V,
      ‖w z.1‖ * ‖w z.2‖ ∂(μ.prod μ)) =
      (∫ x, ‖w x‖ ∂μ) ^ 2 -
      (c8AbsMass μ w U +
        c8AbsMass μ w V) ^ 2 := by
  have hN := hU.union hV
  have hp := hw.norm.mul_prod hw.norm
  unfold c8FarPairs
  have hfull := integral_prod_mul (μ := μ) (ν := μ)
    (fun x : α => ‖w x‖) (fun x : α => ‖w x‖)
  have hnear := setIntegral_prod_mul (μ := μ) (ν := μ)
    (fun x : α => ‖w x‖) (fun x : α => ‖w x‖) (U ∪ V) (U ∪ V)
  rw [setIntegral_compl (hN.prod hN) hp, hfull, hnear]
  change
    (∫ x, ‖w x‖ ∂μ) *
      (∫ x, ‖w x‖ ∂μ) -
      c8AbsMass μ w (U ∪ V) *
        c8AbsMass μ w (U ∪ V) = _
  rw [c8_absMass_union μ w hw U V hV hUV]
  ring

/-- Discard the actual far remainder. -/
theorem c8_far_error
    (D : α × α → ℂ)
    (w : α → ℂ)
    (hw : Integrable w μ)
    (hG : Integrable (c8WeightedPair D w)
      (μ.prod μ))
    (U V : Set α)
    (hU : MeasurableSet U)
    (hV : MeasurableSet V)
    (hUV : Disjoint U V)
    (B : ℝ)
    (hD : ∀ z ∈ c8FarPairs U V, ‖D z‖ ≤ B) :
    ‖∫ z in c8FarPairs U V,
      c8WeightedPair D w z ∂(μ.prod μ)‖ ≤
      B * ((∫ x, ‖w x‖ ∂μ) ^ 2 -
        (c8AbsMass μ w U +
          c8AbsMass μ w V) ^ 2) := by
  have hN := hU.union hV
  have hF : MeasurableSet (c8FarPairs U V) :=
    (hN.prod hN).compl
  have hr : Integrable
      (fun z : α × α =>
        B * (‖w z.1‖ * ‖w z.2‖))
      (μ.prod μ) :=
    (hw.norm.mul_prod hw.norm).const_mul B
  have hz : Integrable
      (fun _ : α × α => (0 : ℂ))
      (μ.prod μ) := by simp
  have H := c8_set_error
    (μ.prod μ) (c8FarPairs U V) hF
    (c8WeightedPair D w)
    (fun _ => 0)
    (fun z => B * (‖w z.1‖ * ‖w z.2‖))
    hG hz hr
    (by
      intro z hz
      unfold c8WeightedPair
      rw [sub_zero, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hD z hz)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  simp only [integral_zero, sub_zero] at H
  rw [integral_const_mul,
    c8_far_pair_mass μ w hw U V hU hV hUV] at H
  exact H

end Weighted

private theorem c8_add_bound
    {a b : ℂ} {A B : ℝ}
    (ha : ‖a‖ ≤ A)
    (hb : ‖b‖ ≤ B) :
    ‖a + b‖ ≤ A + B :=
  (norm_add_le a b).trans (add_le_add ha hb)

/-- Algebraic assembly including the exact factor 1/2. -/
theorem c8_half_error
    (zUU zUV zVU zVV zF d : ℂ)
    (eUU eUV eVU eVV eF : ℝ)
    (hUU : ‖zUU‖ ≤ eUU)
    (hUV : ‖zUV - d‖ ≤ eUV)
    (hVU : ‖zVU - d‖ ≤ eVU)
    (hVV : ‖zVV‖ ≤ eVV)
    (hF : ‖zF‖ ≤ eF) :
    ‖((zUU + zUV) + (zVU + zVV) + zF) / 2 -
      d‖ ≤
      ((eUU + eUV) + (eVU + eVV) + eF) / 2 := by
  have he :
      ((zUU + zUV) + (zVU + zVV) + zF) / 2 - d =
        ((zUU + (zUV - d)) +
          ((zVU - d) + zVV) + zF) / 2 := by
    ring
  rw [he, norm_div, Complex.norm_two]
  exact div_le_div_of_nonneg_right
    (c8_add_bound
      (c8_add_bound
        (c8_add_bound hUU hUV)
        (c8_add_bound hVU hVV))
      hF)
    (by norm_num)

/-- Complete second-order reduction using actual
restricted product integrals.

A bounds same-side determinants.
B bounds the mixed freezing error.
C bounds determinants on the far region.
-/
theorem c8_second_order_bound
    (μ : Measure α) [SigmaFinite μ]
    (D : α × α → ℂ)
    (w : α → ℂ)
    (hw : Integrable w μ)
    (hG : Integrable (c8WeightedPair D w)
      (μ.prod μ))
    (U V : Set α)
    (hU : MeasurableSet U)
    (hV : MeasurableSet V)
    (hUV : Disjoint U V)
    (d : ℂ)
    (A B C : ℝ)
    (hUU : ∀ z ∈ U ×ˢ U, ‖D z‖ ≤ A)
    (hVV : ∀ z ∈ V ×ˢ V, ‖D z‖ ≤ A)
    (hUV' : ∀ z ∈ U ×ˢ V, ‖D z - d‖ ≤ B)
    (hVU' : ∀ z ∈ V ×ˢ U, ‖D z - d‖ ≤ B)
    (hF : ∀ z ∈ c8FarPairs U V, ‖D z‖ ≤ C) :
    ‖(∫ z, c8WeightedPair D w z ∂(μ.prod μ)) / 2 -
      d * (c8Mass μ w U * c8Mass μ w V)‖ ≤
      ((A * (c8AbsMass μ w U * c8AbsMass μ w U) +
        B * (c8AbsMass μ w U * c8AbsMass μ w V)) +
       (B * (c8AbsMass μ w V * c8AbsMass μ w U) +
        A * (c8AbsMass μ w V * c8AbsMass μ w V)) +
       C * ((∫ x, ‖w x‖ ∂μ) ^ 2 -
         (c8AbsMass μ w U +
           c8AbsMass μ w V) ^ 2)) / 2 := by
  have eUU := c8_rect_error μ D w hw hG
    U U hU hU 0 A
    (by simpa only [sub_zero] using hUU)
  have eVV := c8_rect_error μ D w hw hG
    V V hV hV 0 A
    (by simpa only [sub_zero] using hVV)
  have eUV := c8_rect_error μ D w hw hG
    U V hU hV d B hUV'
  have eVU := c8_rect_error μ D w hw hG
    V U hV hU d B hVU'
  have eF := c8_far_error μ D w hw hG
    U V hU hV hUV C hF
  simp only [zero_mul, sub_zero] at eUU eVV
  rw [mul_comm (c8Mass μ w V) (c8Mass μ w U)] at eVU
  rw [c8_pair_partition μ
    (c8WeightedPair D w) hG U V hU hV hUV]
  exact c8_half_error
    _ _ _ _ _ _ _ _ _ _ _
    eUU eUV eVU eVV eF

theorem c8_single_error
    (μ : Measure α)
    (K w : α → ℂ)
    (hw : Integrable w μ)
    (hG : Integrable (fun x => K x * w x) μ)
    (S : Set α)
    (hS : MeasurableSet S)
    (d : ℂ)
    (η : ℝ)
    (hK : ∀ x ∈ S, ‖K x - d‖ ≤ η) :
    ‖(∫ x in S, K x * w x ∂μ) -
      d * c8Mass μ w S‖ ≤
      η * c8AbsMass μ w S := by
  have H := c8_set_error μ S hS
    (fun x => K x * w x)
    (fun x => d * w x)
    (fun x => η * ‖w x‖)
    hG (hw.const_mul d) (hw.norm.const_mul η)
    (by
      intro x hx
      rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hK x hx) (norm_nonneg _))
  simpa only [integral_const_mul,
    c8Mass, c8AbsMass] using H

/-- Complete first-order reduction on two measurable
windows and their complement. -/
theorem c8_first_order_bound
    (μ : Measure α) [SigmaFinite μ]
    (K w : α → ℂ)
    (hw : Integrable w μ)
    (hG : Integrable (fun x => K x * w x) μ)
    (U V : Set α)
    (hU : MeasurableSet U)
    (hV : MeasurableSet V)
    (hUV : Disjoint U V)
    (dU dV : ℂ)
    (η B : ℝ)
    (hKU : ∀ x ∈ U, ‖K x - dU‖ ≤ η)
    (hKV : ∀ x ∈ V, ‖K x - dV‖ ≤ η)
    (hKF : ∀ x ∈ (U ∪ V)ᶜ, ‖K x‖ ≤ B) :
    ‖(∫ x, K x * w x ∂μ) -
      (dU * c8Mass μ w U +
        dV * c8Mass μ w V)‖ ≤
      η * c8AbsMass μ w U +
      η * c8AbsMass μ w V +
      B * c8AbsMass μ w (U ∪ V)ᶜ := by
  have eU := c8_single_error μ K w hw hG
    U hU dU η hKU
  have eV := c8_single_error μ K w hw hG
    V hV dV η hKV
  have eF := c8_single_error μ K w hw hG
    (U ∪ V)ᶜ (hU.union hV).compl 0 B
    (by simpa only [sub_zero] using hKF)
  simp only [zero_mul, sub_zero] at eF
  rw [c8_single_partition μ
    (fun x => K x * w x) hG U V hU hV hUV]
  have he :
      (((∫ x in U, K x * w x ∂μ) +
          (∫ x in V, K x * w x ∂μ)) +
        (∫ x in (U ∪ V)ᶜ, K x * w x ∂μ)) -
        (dU * c8Mass μ w U +
          dV * c8Mass μ w V) =
      (((∫ x in U, K x * w x ∂μ) -
          dU * c8Mass μ w U) +
        ((∫ x in V, K x * w x ∂μ) -
          dV * c8Mass μ w V)) +
        (∫ x in (U ∪ V)ᶜ, K x * w x ∂μ) := by
    ring
  rw [he]
  exact c8_add_bound (c8_add_bound eU eV) eF

end

end Nuttall.DeficitII
