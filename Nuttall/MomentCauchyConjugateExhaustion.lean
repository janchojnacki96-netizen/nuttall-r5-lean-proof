import Nuttall.MomentRadiusGapThreshold
import Nuttall.SectorFiniteInvolutionProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators

namespace Nuttall

open Complex
open scoped BigOperators ComplexConjugate

/-- A radius gap separates whole orbits of any radius-preserving
involution; it cannot cut a conjugate pair into two parts. -/
theorem cauchy_prefix_involution_closed {R : ℕ → ℝ} (hR : Monotone R)
    {i : ℕ} (hgap : strictRadiusGap R i)
    (σ : ℕ → ℕ) (hσ : ∀ j, R (σ j)=R j) :
    ∀ a, a ≤ i → σ a ≤ i := by
  intro a ha
  by_contra! h
  have B := (hR ha).trans_lt ((show R i<R (i+1) from hgap).trans_le (hR h))
  rw [hσ] at B
  exact lt_irrefl _ B

theorem cauchy_tail_involution_closed {R : ℕ → ℝ} (hR : Monotone R)
    {i : ℕ} (hgap : strictRadiusGap R i)
    (σ : ℕ → ℕ) (hσ : Function.Involutive σ) (hσR : ∀ j, R (σ j)=R j) :
    ∀ a, i<a → i<σ a := by
  intro a ha
  by_contra! h
  have B := cauchy_prefix_involution_closed hR hgap σ hσR (σ a) h
  rw [hσ a] at B
  omega

/-- Close a finite portion of the tail under conjugation before
using it in a truncated product. The price is at most twice as many
tail indices; convergence still follows by cofinality. -/
def cauchyConjugateTail (σ : ℕ → ℕ) (i k : ℕ) : Finset ℕ :=
  let T := (Finset.range k).filter (fun a => i<a)
  T ∪ T.image σ

theorem cauchyConjugateTail_mem_gt (σ : ℕ → ℕ) {i : ℕ}
    (hσ : ∀ a, i<a → i<σ a) {k a : ℕ} (ha : a ∈ cauchyConjugateTail σ i k) :
    i<a := by
  rcases Finset.mem_union.mp ha with h|h
  · exact (Finset.mem_filter.mp h).2
  · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    exact hσ b (Finset.mem_filter.mp hb).2

theorem cauchyConjugateTail_closed (σ : ℕ → ℕ) (hσ : Function.Involutive σ)
    (i k : ℕ) {a : ℕ} (ha : a ∈ cauchyConjugateTail σ i k) :
    σ a ∈ cauchyConjugateTail σ i k := by
  rcases Finset.mem_union.mp ha with h|h
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,h,rfl⟩)
  · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    rw [hσ b]
    exact Finset.mem_union_left _ hb

theorem monotone_cauchyConjugateTail (σ : ℕ → ℕ) (i : ℕ) :
    Monotone (cauchyConjugateTail σ i) := by
  intro k l h
  have H : (Finset.range k).filter (fun a => i<a) ⊆
      (Finset.range l).filter (fun a => i<a) :=
    Finset.filter_subset_filter _ (Finset.range_mono h)
  exact Finset.union_subset_union H (Finset.image_subset_image H)

theorem cauchyConjugateTail_covers (σ : ℕ → ℕ) {i a : ℕ} (ha : i<a) :
    ∃ k, a ∈ cauchyConjugateTail σ i k :=
  ⟨a+1,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ha⟩)⟩

/-- A fixed real factor contributes its strictly positive value and a
conjugate pair contributes its nonzero squared norm. This supplies
the positive prefix normalization in the radius-gap argument. -/
theorem cauchy_prefix_conjugate_product_pos {α K : Type*} [DecidableEq α] [LinearOrder K]
    (S : Finset α) (σ : α → α) (hσ : Function.Involutive σ) (key : α → K)
    (z : α → ℂ) (hclosed : ∀ a∈S, σ a∈S)
    (hkey : ∀ a∈S, key a=key (σ a) → σ a=a)
    (hconj : ∀ a∈S, z (σ a)=conj (z a)) (hnz : ∀ a∈S, z a≠0)
    (hfixed : ∀ a∈S, σ a=a → 0<(z a).re) :
    ∃ c : ℝ, 0<c ∧ (c:ℂ)=∏ a∈S, z a := by
  classical
  let F := S.filter (fun a => σ a=a)
  let P := S.filter (fun a => key a<key (σ a))
  have hf (a : α) (ha : a∈F) : ((z a).re:ℂ)=z a := by
    obtain ⟨hS,hEq⟩ := Finset.mem_filter.mp ha
    have H := hconj a hS
    rw [hEq] at H
    have Hi := congrArg Complex.im H
    change (z a).im = -(z a).im at Hi
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im]
      linarith only [Hi]
  have hp (a : α) (ha : a∈P) : ((‖z a‖^2:ℝ):ℂ)=z a*z (σ a) := by
    rw [hconj a (Finset.mem_filter.mp ha).1]
    rw [Complex.ofReal_pow]
    exact (Complex.mul_conj' (z a)).symm
  refine ⟨(∏ a∈F, (z a).re)*(∏ a∈P, ‖z a‖^2), ?_, ?_⟩
  · exact mul_pos
      (Finset.prod_pos fun a ha => hfixed a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2)
      (Finset.prod_pos fun a ha => pow_pos (norm_pos_iff.mpr (hnz a (Finset.mem_filter.mp ha).1)) _)
  · rw [prod_finset_eq_fixed_mul_paired S σ hσ key z hclosed hkey]
    change _ = (∏ a∈F, z a)*(∏ a∈P, z a*z (σ a))
    simp only [Complex.ofReal_mul,Complex.ofReal_prod]
    congr 1
    · exact Finset.prod_congr rfl hf
    · exact Finset.prod_congr rfl hp

#print axioms cauchy_prefix_involution_closed
#print axioms monotone_cauchyConjugateTail
#print axioms cauchy_prefix_conjugate_product_pos

end Nuttall
