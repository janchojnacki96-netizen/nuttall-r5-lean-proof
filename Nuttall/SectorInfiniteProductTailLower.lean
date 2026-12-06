import Nuttall.SectorFarProductTail
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Group

namespace Nuttall

open Complex Filter
open scoped BigOperators Topology

/-- The nonzero denominator and quotient estimate are consequences solely
of its norm lower bound. Keep this real calculation separate from products. -/
private theorem divide_norm_le_of_exp_lower {f P : ℂ} {A L : ℝ}
    (hf : ‖f‖≤Real.exp A) (hL : Real.exp (-L)≤‖P‖) :
    P≠0 ∧ ‖f/P‖≤Real.exp (A+L) := by
  have hP : 0<‖P‖ := (Real.exp_pos _).trans_le hL
  refine ⟨norm_pos_iff.mp hP,?_⟩
  rw [norm_div]
  calc
    ‖f‖/‖P‖ ≤ Real.exp A/‖P‖ := div_le_div_of_nonneg_right hf hP.le
    _ ≤ Real.exp A/Real.exp (-L) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.exp_pos _) hL
    _ = _ := by rw [← Real.exp_sub,sub_neg_eq_add]

private theorem near_exp_log_cast {B : ℝ} (hB : 0 < B) (n : ℕ) :
    (1/B)^n = Real.exp (-(n:ℝ)*Real.log B) := by
  have H : Real.exp ((n:ℝ)*Real.log B) = B^n :=
    (Real.exp_nat_mul (Real.log B) n).trans (congrArg (fun x : ℝ => x^n) (Real.exp_log hB))
  calc
    (1/B)^n = (B^n)⁻¹ := by simp only [one_div, inv_pow]
    _ = (Real.exp ((n:ℝ)*Real.log B))⁻¹ := congrArg (fun x : ℝ => x⁻¹) H.symm
    _ = _ := by rw [neg_mul,Real.exp_neg]

private theorem near_far_exp_factor {B : ℝ} (hB : 0 < B) (n : ℕ) (Z M : ℝ) :
    Real.exp (-((n:ℝ)*Real.log B+2*Z*M)) =
      (1/B)^n * Real.exp (-2*Z*M) := by
  calc
    _ = Real.exp (-(n:ℝ)*Real.log B+(-2*Z*M)) := by congr 1 <;> ring
    _ = _ := by rw [Real.exp_add,near_exp_log_cast hB]

set_option maxHeartbeats 1500000 in
private theorem split_product_norm_lower {ι : Type*}
    (w : ι → ℂ) (z : ℂ) (S : Finset ι) {B : ℝ} (hB : 0<B)
    (hs : Summable (fun i => ‖(w i)⁻¹‖))
    (hne : ∀ i∈S, w i≠0) (hnear : ∀ i∈S, ‖w i‖≤B)
    (hsep : ∀ i∈S, 1≤‖w i-z‖) (hfar : ∀ i∉S, ‖z/w i‖≤1/2) :
    let P := ∏' i,(1-z/w i)
    let L := (S.card:ℝ)*Real.log B+2*‖z‖*(∑' i : {i // i∉S}, ‖(w i.val)⁻¹‖)
    Real.exp (-L)≤‖P‖ := by
  let P := ∏' i,(1-z/w i)
  let M := ∑' i : {i // i∉S}, ‖(w i.val)⁻¹‖
  let L := (S.card:ℝ)*Real.log B+2*‖z‖*M
  change Real.exp (-L)≤‖P‖
  have he (i : ι) : ‖z/w i‖=‖z‖*‖(w i)⁻¹‖ := by rw [div_eq_mul_inv,norm_mul]
  have hFarNorm : Summable (fun i : {i // i∉S} => ‖z/w i.val‖) := by
    simpa only [he, Function.comp_apply] using (hs.subtype (fun i => i∉S)).mul_left ‖z‖
  have hFarProd : Multipliable (fun i : {i // i∉S} => 1-z/w i.val) := by
    simpa only [sub_eq_add_neg] using
      multipliable_one_add_of_summable (f:=fun i : {i // i∉S} => -(z/w i.val))
        (by simpa only [norm_neg] using hFarNorm)
  have hN := near_product_norm_ge_of_separation S w z hB hne hnear hsep
  have hF := far_tprod_norm_ge_of_small_ratio (fun i : {i // i∉S} => w i.val) z
    (hs.subtype (fun i => i∉S)) (fun i => hfar i.val i.property)
  have hF' : Real.exp (-2*‖z‖*M) ≤ ‖∏' i : {i // i∉S},(1-z/w i.val)‖ := hF
  let Q : ℂ := ∏ i ∈ S,(1-z/w i)
  let T : ℂ := ∏' i : {i // i∉S},(1-z/w i.val)
  -- Complex multiplication has a zero, so use the monoid version of
  -- the complement theorem, not a lemma for topological groups.
  have hQ : HasProd (fun i : (S : Set ι) => 1-z/w i.val) Q := by
    change HasProd (fun i : (S : Set ι) => 1-z/w i.val) (∏ i ∈ S,(1-z/w i))
    rw [← S.tprod_subtype' (fun i => 1-z/w i)]
    exact (hasProd_fintype (fun i : (S : Set ι) => 1-z/w i.val)).multipliable.hasProd
  have hT : HasProd (fun i : ((S : Set ι)ᶜ : Set ι) => 1-z/w i.val) T :=
    hFarProd.hasProd
  have hBoth : HasProd (fun i : ι => 1-z/w i) (Q*T) :=
    HasProd.mul_compl (s:=(S : Set ι)) hQ hT
  have hSplit : Q*T=P := hBoth.tprod_eq.symm
  have hMult : (1/B)^S.card*Real.exp (-2*‖z‖*M) ≤ ‖Q‖*‖T‖ :=
    mul_le_mul hN hF' (Real.exp_pos _).le (norm_nonneg Q)
  calc
    Real.exp (-L) = (1/B)^S.card*Real.exp (-2*‖z‖*M) := near_far_exp_factor hB S.card ‖z‖ M
    _ ≤ ‖Q‖*‖T‖ := hMult
    _ = ‖Q*T‖ := (norm_mul Q T).symm
    _ = ‖P‖ := congrArg norm hSplit

set_option maxHeartbeats 4000000 in
/-- Combine the separated finite group and the absolutely convergent
tail on the same circle. The denominator is nonzero there, and the
logarithmic cost of the tail depends on its total reciprocal mass. -/
theorem split_product_ratio_bound {ι : Type*}
    (w : ι → ℂ) (z : ℂ) (S : Finset ι) (f : ℂ) {A B : ℝ} (hB : 0<B)
    (hs : Summable (fun i => ‖(w i)⁻¹‖))
    (hne : ∀ i∈S, w i≠0) (hnear : ∀ i∈S, ‖w i‖≤B)
    (hsep : ∀ i∈S, 1≤‖w i-z‖) (hfar : ∀ i∉S, ‖z/w i‖≤1/2)
    (hf : ‖f‖≤Real.exp A) :
    let P := ∏' i,(1-z/w i)
    let L := (S.card:ℝ)*Real.log B+2*‖z‖*(∑' i : {i // i∉S}, ‖(w i.val)⁻¹‖)
    P≠0 ∧ ‖f/P‖≤Real.exp (A+L) := by
  dsimp only
  exact divide_norm_le_of_exp_lower hf (split_product_norm_lower w z S hB hs hne hnear hsep hfar)

#print axioms split_product_ratio_bound

end Nuttall
