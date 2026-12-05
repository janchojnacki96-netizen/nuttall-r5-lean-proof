import Mathlib.Data.List.SignVariations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Order.LiminfLimsup

namespace Nuttall

open Filter
open scoped ENNReal

/-- Count strict changes on the positive half-line by supremizing over
all finite strictly ordered samples with nonzero values. The extended
codomain also covers functions with infinitely many sign changes. -/
noncomputable def positiveSignVariationCount (f : ℝ → ℝ) : ℝ≥0∞ :=
  sSup {q | ∃ (n : ℕ) (ts : Fin n → ℝ),
    StrictMono ts ∧ (∀ i, 0 < ts i) ∧ (∀ i, f (ts i) ≠ 0) ∧
    q = ((List.ofFn (fun i => f (ts i))).signVariations : ℝ≥0∞)}

theorem positiveSignVariationCount_ge_sample (f : ℝ → ℝ) {n : ℕ} (ts : Fin n → ℝ)
    (ht : StrictMono ts) (hp : ∀ i, 0 < ts i) (hn : ∀ i, f (ts i) ≠ 0) :
    ((List.ofFn (fun i => f (ts i))).signVariations : ℝ≥0∞) ≤ positiveSignVariationCount f :=
  le_sSup ⟨n,ts,ht,hp,hn,rfl⟩

/-- Convert the finite-witness formulation of a sign oscillation bound
into the literal liminf statement for the total sign-count supremum. -/
theorem liminf_positiveSignVariationCount_ge (f : ℕ → ℝ → ℝ) {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ a : ℝ, 0 < a → a < C →
      ∀ᶠ k : ℕ in atTop, ∃ (n : ℕ) (ts : Fin n → ℝ),
        StrictMono ts ∧ (∀ i, 0 < ts i) ∧ (∀ i, f k (ts i) ≠ 0) ∧
        a*(k:ℝ)*Real.log (k:ℝ) ≤
          ((List.ofFn (fun i => f k (ts i))).signVariations : ℝ)) :
    ENNReal.ofReal C ≤ liminf (fun k : ℕ =>
      positiveSignVariationCount (f k)/ENNReal.ofReal ((k:ℝ)*Real.log (k:ℝ))) atTop := by
  let v (k : ℕ) := positiveSignVariationCount (f k)/ENNReal.ofReal ((k:ℝ)*Real.log (k:ℝ))
  change ENNReal.ofReal C ≤ liminf v atTop
  by_contra! hbad
  have hbₜ : liminf v atTop ≠ ⊤ := (hbad.trans_le le_top).ne
  have hbase : (liminf v atTop).toReal < C := by
    simpa only [ENNReal.toReal_ofReal hC] using
      (ENNReal.toReal_lt_toReal hbₜ ENNReal.ofReal_ne_top).2 hbad
  let a := ((liminf v atTop).toReal+C)/2
  have ha₀ : 0 ≤ (liminf v atTop).toReal := ENNReal.toReal_nonneg
  have ha : 0 < a := by dsimp [a]; linarith only [hbase,ha₀]
  have ha' : a < C := by dsimp [a]; linarith only [hbase]
  have hba : (liminf v atTop).toReal < a := by dsimp [a]; linarith only [hbase]
  have hEv : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal a ≤ v k := by
    filter_upwards [h a ha ha',eventually_ge_atTop (2:ℕ)] with k hk h₂
    obtain ⟨n,ts,hm,hp,hn,hv⟩ := hk
    let d : ℝ := (k:ℝ)*Real.log (k:ℝ)
    have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
    have hd : 0 < d := mul_pos (zero_lt_one.trans hk') (Real.log_pos hk')
    change ENNReal.ofReal a ≤ positiveSignVariationCount (f k)/ENNReal.ofReal d
    apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hd).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
    rw [← ENNReal.ofReal_mul ha.le]
    have hm₁ : a*d ≤ ((List.ofFn (fun i => f k (ts i))).signVariations : ℝ) := by
      dsimp [d]
      rw [← mul_assoc]
      exact hv
    refine (ENNReal.ofReal_le_ofReal hm₁).trans ?_
    rw [ENNReal.ofReal_natCast]
    exact positiveSignVariationCount_ge_sample _ ts hm hp hn
  have hL : ENNReal.ofReal a ≤ liminf v atTop := le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (fun _ => le_top)) hEv
  have hR : liminf v atTop < ENNReal.ofReal a :=
    (ENNReal.toReal_lt_toReal hbₜ ENNReal.ofReal_ne_top).1 (by rwa [ENNReal.toReal_ofReal ha.le])
  exact hR.not_ge hL

#print axioms liminf_positiveSignVariationCount_ge

end Nuttall
