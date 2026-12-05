import Nuttall.ThetaKnot

namespace Nuttall

open scoped BigOperators

private def scalarExpTaylor (q : ℚ) : ℚ :=
  ∑ j ∈ Finset.range 20, (q/16)^j / (j.factorial:ℚ)

def scalarExpLower (q : ℚ) : ℚ := (max 0 (scalarExpTaylor q - 1/10^18))^16
private def scalarExpUpper (q : ℚ) : ℚ := (scalarExpTaylor q + 1/10^18)^16

theorem scalarExp_bounds {q : ℚ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 16) :
    (scalarExpLower q : ℝ) ≤ Real.exp (q:ℝ) ∧
      Real.exp (q:ℝ) ≤ (scalarExpUpper q : ℝ) := by
  have hq₀' : 0 ≤ (q:ℝ) := by exact_mod_cast hq₀
  have hq₁' : (q:ℝ) ≤ 16 := by exact_mod_cast hq₁
  have hx : |(q:ℝ)/16| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have h := Real.exp_bound (n := 20) hx (by decide)
  have hcast : (scalarExpTaylor q : ℝ) =
      ∑ j ∈ Finset.range 20, ((q:ℝ)/16)^j / (j.factorial:ℝ) := by
    simp only [scalarExpTaylor, Rat.cast_sum, Rat.cast_div, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_ofNat]
  rw [← hcast] at h
  have hbound : |Real.exp ((q:ℝ)/16) - (scalarExpTaylor q : ℝ)| ≤ (1:ℝ)/10^18 := by
    refine h.trans ?_
    calc
      _ ≤ (1:ℝ)^20 * ((20:ℝ)+1) / ((Nat.factorial 20:ℝ)*20) := by
        have hh := pow_le_pow_left₀ (abs_nonneg _) hx 20
        have hm := mul_le_mul_of_nonneg_right hh
          (by positivity : (0:ℝ) ≤ 21/((Nat.factorial 20:ℝ)*20))
        norm_num only [Nat.cast_succ, Nat.cast_ofNat] at hm ⊢
        simpa only [← mul_div_assoc, show (20:ℝ)+1 = 21 by norm_num] using hm
      _ ≤ _ := by norm_num [Nat.factorial]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hbound
  have hfactor : Real.exp (q:ℝ) = Real.exp ((q:ℝ)/16)^16 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hfactor, scalarExpLower, scalarExpUpper,
    Rat.cast_pow, Rat.cast_pow, Rat.cast_mono.map_max]
  push_cast
  refine ⟨pow_le_pow_left₀ (le_max_left _ _) ?_ _, pow_le_pow_left₀ (Real.exp_pos _).le ?_ _⟩
  · exact max_le (Real.exp_pos _).le (by linarith)
  · linarith

def scalarExpUpperBound (q : ℚ) : ℚ := scalarExpUpper q

theorem scalarExpUpperBound_sound {q : ℚ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 16) :
    Real.exp (q:ℝ) ≤ (scalarExpUpperBound q:ℝ) := (scalarExp_bounds hq₀ hq₁).2

/-- A rational exponential enclosure certifies the integer part. -/
def checkScalarExpFloor (q : ℚ) (n : ℕ) : Bool :=
  decide (0 ≤ q) && decide (q ≤ 16) &&
    decide ((n:ℚ) ≤ scalarExpLower q) && decide (scalarExpUpper q < (n:ℚ)+1)

theorem scalarExpFloor_bounds {q : ℚ} {n : ℕ} (h : checkScalarExpFloor q n = true) :
    (n:ℝ) ≤ Real.exp (q:ℝ) ∧ Real.exp (q:ℝ) < (n:ℝ)+1 := by
  simp only [checkScalarExpFloor, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hq₀, hq₁⟩, hlo⟩, hhi⟩ := h
  obtain ⟨hl, hh⟩ := scalarExp_bounds hq₀ hq₁
  exact ⟨(show (n:ℝ) ≤ (scalarExpLower q:ℝ) by exact_mod_cast hlo).trans hl,
    hh.trans_lt (by exact_mod_cast hhi)⟩

/-- Certify the fixed-point logarithm bin by checking exponentials at
its two rational endpoints. -/
def checkScalarLogBin (J n L : ℕ) : Bool :=
  decide (0 < J) && decide (0 < n) && decide (L+1 ≤ 16*J) &&
    decide (scalarExpUpper ((L:ℚ)/(J:ℚ)) ≤ (n:ℚ)) &&
    decide ((n:ℚ) ≤ scalarExpLower (((L:ℚ)+1)/(J:ℚ)))

theorem scalarLogBin_bounds {J n L : ℕ} (h : checkScalarLogBin J n L = true) :
    (L:ℝ) ≤ (J:ℝ)*Real.log n ∧ (J:ℝ)*Real.log n ≤ (L:ℝ)+1 := by
  simp only [checkScalarLogBin, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hJ, hn⟩, hL⟩, hlo⟩, hhi⟩ := h
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hjq : 0 < (J:ℚ) := by exact_mod_cast hJ
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hLq : (L:ℚ)+1 ≤ 16*(J:ℚ) := by exact_mod_cast hL
  have h₁ := (scalarExp_bounds (q := (L:ℚ)/(J:ℚ)) (by positivity)
    ((div_le_iff₀ hjq).2 (by linarith))).2
  have h₂ := (scalarExp_bounds (q := ((L:ℚ)+1)/(J:ℚ)) (by positivity)
    ((div_le_iff₀ hjq).2 hLq)).1
  have hlo' : (scalarExpUpper ((L:ℚ)/(J:ℚ)):ℝ) ≤ (n:ℝ) := by exact_mod_cast hlo
  have hhi' : (n:ℝ) ≤ (scalarExpLower (((L:ℚ)+1)/(J:ℚ)):ℝ) := by exact_mod_cast hhi
  have ha := (Real.le_log_iff_exp_le hn').2 (h₁.trans hlo')
  have hb := (Real.log_le_iff_le_exp hn').2 (hhi'.trans h₂)
  push_cast at ha hb
  exact ⟨by rw [mul_comm]; exact (div_le_iff₀ hj).1 ha,
    by rw [mul_comm]; exact (le_div_iff₀ hj).1 hb⟩

#print axioms scalarLogBin_bounds

end Nuttall
