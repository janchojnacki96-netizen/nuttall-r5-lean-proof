import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons

namespace Nuttall

open MeasureTheory Set

/-- The discrete Gaussian on the scale j/n has a sum bounded linearly
in n. The integral test applies because the summands decrease on the
positive half-line. -/
theorem phiOscillation_gaussian_tsum_ratio_le {b n : ℝ} (hb : 0 < b) (hn : 0 < n) :
    Summable (fun j : ℕ => Real.exp (-b*((j:ℝ)/n)^2)) ∧
      (∑' j : ℕ, Real.exp (-b*((j:ℝ)/n)^2)) ≤ 1+n*Real.sqrt (Real.pi/b)/2 := by
  let c := b/n^2
  have hc : 0 < c := by unfold c; positivity
  let f (x : ℝ) := Real.exp (-c*x^2)
  have hf : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy _) (neg_nonpos.mpr hc.le)
  have hi : IntegrableOn f (Ioi 0) := (integrable_exp_neg_mul_sq hc).integrableOn
  have hnneg : ∀ t ∈ Ioi (0:ℝ), 0 ≤ f t := fun _ _ => Real.exp_nonneg _
  have hcast (j : ℕ) : f j = Real.exp (-b*((j:ℝ)/n)^2) := by
    unfold f c
    congr 1
    rw [div_pow]
    ring
  have hroot : Real.sqrt (Real.pi/c) = n*Real.sqrt (Real.pi/b) := by
    have hd : Real.pi/c = n^2*(Real.pi/b) := by
      unfold c
      field_simp
    rw [hd, Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn.le]
  simp_rw [← hcast]
  refine ⟨hf.summable_of_integrableOn_Ioi_zero hi hnneg, ?_⟩
  have ht := hf.tsum_le_integral hi hnneg
  change (∑' j : ℕ, f j) ≤ f 0 + ∫ x in Ioi 0, Real.exp (-c*x^2) at ht
  rw [integral_gaussian_Ioi, hroot, show f 0 = 1 by simp [f]] at ht
  exact ht

/-- Uniform tail estimate for the high-parameter theta summands. The
polynomial prefactor is absorbed by part of the exponential decay. -/
theorem exists_phiOscillation_high_tsum_le {lo hi β aHi : ℝ}
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n a : ℝ), 1 ≤ n → lo ≤ a → a ≤ hi →
      ∀ k : ℕ, k ≠ 0 →
      let Aj (j : ℕ) := a*((j:ℝ)/n)^2
      let f (j : ℕ) := if aHi ≤ Aj j then (1+Aj j)^2 *
          Real.exp (-(k:ℝ)*β*(Aj j-aHi)) else 0
      Summable f ∧ (∑' j : ℕ, f j) ≤ C*n := by
  let s := β*lo/4
  let b := β*lo/2
  let L := 1+hi/s
  let D := L^2*Real.exp (β*aHi)
  let C := D*(1+Real.sqrt (Real.pi/b)/2)
  have hhi0 : 0 < hi := hlo.trans_le hhi
  have hs : 0 < s := by unfold s; positivity
  have hb : 0 < b := by unfold b; positivity
  have hL : 0 < L := by unfold L; positivity
  have hD : 0 < D := by unfold D; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro n a hn ha ha' k hk
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have ha0 : 0 < a := hlo.trans_le ha
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
  let Aj (j : ℕ) := a*((j:ℝ)/n)^2
  let f (j : ℕ) := if aHi ≤ Aj j then (1+Aj j)^2 *
      Real.exp (-(k:ℝ)*β*(Aj j-aHi)) else 0
  change Summable f ∧ (∑' j : ℕ, f j) ≤ C*n
  have hf0 (j : ℕ) : 0 ≤ f j := by unfold f; split <;> positivity
  have hmajor (j : ℕ) : f j ≤ D*Real.exp (-b*((j:ℝ)/n)^2) := by
    let x := (j:ℝ)/n
    by_cases hj : aHi ≤ Aj j
    · have hx : 0 ≤ x^2 := sq_nonneg x
      have hA : lo*x^2 ≤ Aj j := mul_le_mul_of_nonneg_right ha hx
      have hB : Aj j ≤ hi*x^2 := mul_le_mul_of_nonneg_right ha' hx
      have hpoly : 1+Aj j ≤ L*Real.exp (s*x^2) := by
        have h1 : 1 ≤ L := by unfold L; linarith [div_nonneg hhi0.le hs.le]
        have hl : hi ≤ L*s := by
          have hLs : L*s = s+hi := by unfold L; field_simp
          rw [hLs]; linarith
        have hp := mul_le_mul_of_nonneg_right hl hx
        calc
          _ ≤ L*(1+s*x^2) := by nlinarith only [h1,hp,hB]
          _ ≤ _ := mul_le_mul_of_nonneg_left (by
            simpa [add_comm] using Real.add_one_le_exp (s*x^2)) hL.le
      have hp : (1+Aj j)^2 ≤ L^2*Real.exp (2*(s*x^2)) := by
        have h := pow_le_pow_left₀ (show 0 ≤ 1+Aj j by unfold Aj; positivity)
          hpoly 2
        rw [show 2*(s*x^2) = s*x^2+s*x^2 by ring, Real.exp_add, ← pow_two]
        simpa only [mul_pow] using h
      have he : -(k:ℝ)*β*(Aj j-aHi) ≤ β*aHi-β*lo*x^2 := by
        have hm := mul_le_mul_of_nonneg_right hk1
          (mul_nonneg hβ.le (sub_nonneg.mpr hj))
        have hm' := mul_le_mul_of_nonneg_left hA hβ.le
        nlinarith only [hm,hm']
      rw [show f j = (1+Aj j)^2*Real.exp (-(k:ℝ)*β*(Aj j-aHi)) by simp [f,hj]]
      refine (mul_le_mul hp (Real.exp_le_exp.mpr he) (Real.exp_nonneg _) (by positivity)).trans_eq ?_
      change L^2*Real.exp (2*(s*x^2))*Real.exp (β*aHi-β*lo*x^2) =
        D*Real.exp (-b*x^2)
      dsimp only [D]
      rw [mul_assoc, ← Real.exp_add,
        show 2*(s*x^2)+(β*aHi-β*lo*x^2) = β*aHi-b*x^2 by unfold s b; ring,
        sub_eq_add_neg, Real.exp_add, ← mul_assoc, neg_mul]
    · simp only [f, ite_eq_right hj]
      positivity
  have hsum := phiOscillation_gaussian_tsum_ratio_le hb hn0
  have hgs := hsum.1.mul_left D
  have hfs := Summable.of_nonneg_of_le hf0 hmajor hgs
  refine ⟨hfs,?_⟩
  calc
    _ ≤ ∑' j : ℕ, D*Real.exp (-b*((j:ℝ)/n)^2) := hfs.tsum_le_tsum hmajor hgs
    _ = D*(∑' j : ℕ, Real.exp (-b*((j:ℝ)/n)^2)) := tsum_mul_left
    _ ≤ D*(1+n*Real.sqrt (Real.pi/b)/2) := mul_le_mul_of_nonneg_left hsum.2 hD.le
    _ ≤ C*n := by
      have h := mul_le_mul_of_nonneg_left hn hD.le
      unfold C
      nlinarith only [h]

#print axioms phiOscillation_gaussian_tsum_ratio_le
#print axioms exists_phiOscillation_high_tsum_le

end Nuttall
