import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! Uniform avoidance of finitely many roots and nodes on a real interval. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set

def exclusionIntervals {n : ℕ} (centers : Fin n → ℝ) (δ : ℝ) : Set ℝ :=
  ⋃ i, Ioo (centers i - δ) (centers i + δ)

theorem volume_exclusionIntervals_le {n : ℕ} (centers : Fin n → ℝ)
    {δ : ℝ} (_hδ : 0 ≤ δ) :
    volume (exclusionIntervals centers δ) ≤ ENNReal.ofReal (2*δ*n) := by
  unfold exclusionIntervals
  refine (measure_iUnion_le _).trans ?_
  simp only [tsum_fintype, Real.volume_Ioo]
  have E (i : Fin n) : centers i + δ - (centers i - δ) = 2*δ := by ring
  simp_rw [E, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  rw [mul_comm (n : ℝ)]

/-- Removing intervals of total length at most half the reference
interval leaves at least half the Lebesgue mass. -/
theorem volume_avoidance_ge_half {n : ℕ} (centers : Fin n → ℝ)
    {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 ≤ δ) (hcost : 2*δ*n ≤ (b-a)/2) :
    ENNReal.ofReal ((b-a)/2) ≤ volume (Icc a b \ exclusionIntervals centers δ) := by
  let G := Icc a b \ exclusionIntervals centers δ
  have H := volume_exclusionIntervals_le centers hδ
  have Hhalf : volume (exclusionIntervals centers δ) ≤ ENNReal.ofReal ((b-a)/2) :=
    H.trans (ENNReal.ofReal_le_ofReal hcost)
  have hg : volume G ≠ ⊤ := ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    (measure_mono sdiff_subset)
  have hsub : Icc a b ⊆ G ∪ exclusionIntervals centers δ := by
    intro x hx
    by_cases h : x ∈ exclusionIntervals centers δ
    · exact Or.inr h
    · exact Or.inl ⟨hx,h⟩
  have E : volume (Icc a b) ≤ volume G + ENNReal.ofReal ((b-a)/2) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_right Hhalf _))
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg, ENNReal.ofReal_ne_top⟩) E
  rw [ENNReal.toReal_add hg ENNReal.ofReal_ne_top, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    ENNReal.toReal_ofReal (by linarith : 0 ≤ (b-a)/2)] at hr
  rw [← ENNReal.ofReal_toReal hg]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem abs_sub_ge_of_avoids {n : ℕ} (centers : Fin n → ℝ) {δ u : ℝ}
    (hu : u ∉ exclusionIntervals centers δ) (i : Fin n) :
    δ ≤ |u-centers i| := by
  by_contra! h
  apply hu
  refine mem_iUnion.mpr ⟨i, ?_⟩
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  exact ⟨by linarith, by linarith⟩

/-- Uniform in the root magnitude: the normalization 1+|r| cancels
from the comparison of central and tail bounds. -/
theorem normalized_root_factor_lower {u b δ : ℝ} (r : ℂ)
    (hu : |u| ≤ b) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hm : δ ≤ |u-r.re|) :
    δ/(2+b) ≤ ‖(u : ℂ)-r‖/(1+‖r‖) := by
  have hb : 0 ≤ b := (abs_nonneg u).trans hu
  have hR : δ ≤ ‖(u:ℂ)-r‖ := hm.trans (by
    simpa using Complex.abs_re_le_norm ((u:ℂ)-r))
  have ht : ‖r‖ ≤ ‖(u:ℂ)-r‖+b := by
    calc
      _ = ‖(u:ℂ)-((u:ℂ)-r)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖(u:ℂ)‖+‖(u:ℂ)-r‖ := norm_sub_le _ _
      _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
  apply (div_le_div_iff₀ (by linarith : 0 < 2+b) (by positivity : 0 < 1+‖r‖)).mpr
  have E := mul_le_mul_of_nonneg_left ht hδ
  have E' := mul_le_mul_of_nonneg_right hδ₁ (norm_nonneg ((u:ℂ)-r))
  have E'' := mul_le_mul_of_nonneg_right hR (show 0 ≤ 1+b by linarith)
  nlinarith only [E, E', E'']

/-- Exponential Vandermonde factor, normalized by exp(4v).
The rational constant 4/5 suffices on 0 ≤ δ ≤ 1. -/
theorem normalized_exp_factor_lower {u v δ : ℝ}
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (h : δ ≤ |u-v|) :
    (4/5)*δ ≤ |Real.exp (4*(u-v))-1| := by
  by_cases hv : 0 ≤ u-v
  · rw [abs_of_nonneg hv] at h
    have H := Real.add_one_le_exp (4*(u-v))
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hh : δ ≤ v-u := by rw [abs_of_neg (lt_of_not_ge hv)] at h; linarith
    have h₁ : 1+4*δ ≤ Real.exp (4*(v-u)) := by
      linarith [Real.add_one_le_exp (4*(v-u))]
    have h₂ : (1+4*δ) * Real.exp (4*(u-v)) ≤ 1 := by
      have E := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (4*(u-v))).le
      rw [← Real.exp_add, show 4*(v-u)+4*(u-v)=0 by ring, Real.exp_zero] at E
      exact E
    have h₃ : Real.exp (4*(u-v)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr h₃)]
    nlinarith only [h₂, mul_nonneg hδ (sub_nonneg.mpr hδ₁),
      mul_nonneg (show 0 ≤ 4-4*δ by linarith) (show 0 ≤ 1-Real.exp (4*(u-v)) by linarith)]

#print axioms volume_avoidance_ge_half
#print axioms normalized_root_factor_lower
#print axioms normalized_exp_factor_lower
end Nuttall.LimitTwo
