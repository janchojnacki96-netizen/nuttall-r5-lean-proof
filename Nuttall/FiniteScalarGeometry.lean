import Nuttall.ThetaKnot
import Mathlib.Algebra.Order.Floor.Semifield

namespace Nuttall

/-- The lower rank endpoint is sufficient for the dimension parameters
in the scalar norm test. The upper rank endpoint is not used here. -/
theorem scalarRankBlock_dimensions {R r p k : ℕ} (hR : 1 ≤ R) (hr : R ≤ r)
    (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r) :
    let M := 2*r-p+k-2
    let h := 2*r-p-k
    let M₀ := 2*R-2-R/20
    R ≤ M+1 ∧ 2*(k-1) ≤ M ∧ M+h ≥ 2*R-2 ∧
      (h < R/20 → M₀ ≤ M) ∧ (R/20 ≤ h → 2*(R/40) ≤ h) := by
  dsimp only
  omega

/-- The large-deficit branch of the scalar test can replace the exponent
by twice the integer quotient R/40 at every rank above R. -/
theorem scalarRankBlock_largeDeficit_pow_le {R h : ℕ} {s : ℝ}
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) (hh : R/20 ≤ h) :
    s^h ≤ (s^2)^(R/40) := by
  rw [← pow_mul]
  exact pow_le_pow_of_le_one hs₀ hs₁ (by omega)

theorem scalarIndexWindow {first last : ℕ} {u : ℝ} (hf : 0 < first)
    (hfirst : first ≤ lastActiveTheta u) (hlast : lastActiveTheta u ≤ last) :
    Real.log (first:ℝ) < 2*u ∧ 2*u ≤ Real.log ((last:ℝ)+1) := by
  have hp : 0 < (first:ℝ) := by exact_mod_cast hf
  have hcast : (lastActiveTheta u : ℝ) ≤ last := by exact_mod_cast hlast
  have hl : Real.exp (2*u) ≤ (last:ℝ)+1 :=
    (exp_two_mul_le_lastActiveTheta_succ u).trans (add_le_add hcast le_rfl)
  exact ⟨(Real.log_lt_iff_lt_exp hp).2 ((le_lastActiveTheta_iff hf u).mp hfirst),
    (Real.le_log_iff_exp_le (by positivity)).2 hl⟩

/-- A natural-number lookup bin is bounded by the two integer divisions
used in the scalar replay, provided the scaled logarithm enclosures hold. -/
theorem scalarLookupBin_bounds {H J first last n logN logFirst logNext : ℕ} {u : ℝ}
    (hH : 0 < H) (hJ : 0 < J) (hpos : 0 < u) (hfirst : 0 < first)
    (hmin : first ≤ lastActiveTheta u) (hmax : lastActiveTheta u ≤ last)
    (hn : 0 < n) (hnK : n ≤ lastActiveTheta u) (hlogFirst : 0 < logFirst)
    (hlN : (logN:ℝ) ≤ (J:ℝ)*Real.log n)
    (huN : (J:ℝ)*Real.log n ≤ (logN:ℝ)+1)
    (hlF : (logFirst:ℝ) ≤ (J:ℝ)*Real.log first)
    (huL : (J:ℝ)*Real.log ((last:ℝ)+1) ≤ (logNext:ℝ)+1) :
    let bin := ⌊(H:ℝ)*(thetaKnot n/u)⌋₊
    H*logN/(logNext+1) ≤ bin ∧ bin ≤ min H (H*(logN+1)/logFirst) := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have hf : 0 < (logFirst:ℝ) := by exact_mod_cast hlogFirst
  have hN : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  obtain ⟨hL, hU⟩ := scalarIndexWindow hfirst hmin hmax
  have hleft : (logFirst:ℝ) ≤ (J:ℝ)*(2*u) :=
    hlF.trans (mul_le_mul_of_nonneg_left hL.le hj.le)
  have hright : (J:ℝ)*(2*u) ≤ (logNext:ℝ)+1 :=
    (mul_le_mul_of_nonneg_left hU hj.le).trans huL
  have hD : 0 < (J:ℝ)*(2*u) := by positivity
  have heq : thetaKnot n/u = ((J:ℝ)*Real.log n)/((J:ℝ)*(2*u)) := by
    unfold thetaKnot
    field_simp
  have hlow : (H:ℝ)*(logN:ℝ)/((logNext:ℝ)+1) ≤ (H:ℝ)*(thetaKnot n/u) := by
    rw [heq, ← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlN hH'.le)
      (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) hD hright)
  have hhigh : (H:ℝ)*(thetaKnot n/u) ≤ (H:ℝ)*((logN:ℝ)+1)/(logFirst:ℝ) := by
    rw [heq, ← mul_div_assoc]
    exact (div_le_div_of_nonneg_left (by positivity) hf hleft).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huN hH'.le) hf.le)
  have hscaled₀ : 0 ≤ (H:ℝ)*(thetaKnot n/u) := by
    unfold thetaKnot
    positivity
  have hscaled₁ : (H:ℝ)*(thetaKnot n/u) < (H:ℝ) := by
    have hn' := (le_lastActiveTheta_iff hn u).mp hnK
    have ht := (thetaKnot_lt_iff n hn u).mpr hn'
    have hd := (div_lt_one hpos).mpr ht
    simpa only [mul_one] using mul_lt_mul_of_pos_left hd hH'
  have hbin₀ := Nat.floor_le_floor hlow
  have hbin₁ := Nat.floor_le_floor hhigh
  norm_cast at hbin₀ hbin₁
  rw [Nat.floor_div_natCast, Nat.floor_natCast] at hbin₀ hbin₁
  exact ⟨hbin₀, le_min (Nat.le_of_lt ((Nat.floor_lt hscaled₀).2 hscaled₁)) hbin₁⟩

#print axioms scalarRankBlock_dimensions
#print axioms scalarRankBlock_largeDeficit_pow_le
#print axioms scalarLookupBin_bounds

end Nuttall
