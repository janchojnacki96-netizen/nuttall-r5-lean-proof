import Nuttall.FiniteSliceCutoffs

namespace Nuttall

/-- A sharper check using an explicit rational upper bound for the logarithm
of the prefactor. The legacy logarithm bound can lose one hundredth of
cutoff in the lower ranks. -/
def checkPreciseFiniteSliceCutoff (row : FiniteSliceCutoff) (prefUnits : ℕ) : Bool :=
  let S := row.lastRank
  let b := (row.cutoffHundredths:ℚ)/100
  let c := (row.logUpper:ℚ)/10^7
  let a := (prefUnits:ℚ)/10^7
  let E := (scalarExpLower (2*b))^2
  let P := (3141592/1000000:ℚ)
  decide (1 ≤ b ∧ b ≤ (S:ℚ) ∧ 2*b ≤ 16 ∧ c ≤ 16 ∧ a/2 ≤ 16) &&
    decide (b ≤ scalarExpLower c ∧ 4 ≤ E ∧
      24*(S:ℚ)^2*(2*(S:ℚ)+b) ≤ (scalarExpLower (a/2))^2) &&
    decide (6*(S:ℚ)+4 < 4*P*E) &&
    decide (a+(4*(S:ℚ)+2)*b+2*(S:ℚ)*c+9*(S:ℚ) < P*(E-4))

theorem preciseFiniteSliceCutoff_sound {row : FiniteSliceCutoff} {prefUnits : ℕ}
    (h : checkPreciseFiniteSliceCutoff row prefUnits = true) :
    let S := row.lastRank
    let b := row.cutoff
    1 ≤ b ∧ 6*(S:ℝ)+4 < 4*Real.pi*Real.exp (4*b) ∧
      Real.log (24*(S:ℝ)^2*(2*(S:ℝ)+b))+(4*(S:ℝ)+2)*b+
        2*(S:ℝ)*Real.log b+9*(S:ℝ)-Real.pi*(Real.exp (4*b)-4) < 0 := by
  let S := row.lastRank
  let bq := (row.cutoffHundredths:ℚ)/100
  let cq := (row.logUpper:ℚ)/10^7
  let aq := (prefUnits:ℚ)/10^7
  let Eq := (scalarExpLower (2*bq))^2
  let Pq := (3141592/1000000:ℚ)
  let b := row.cutoff
  have hbq : (bq:ℝ) = b := by simp [bq, b, FiniteSliceCutoff.cutoff]
  simp only [checkPreciseFiniteSliceCutoff, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hb₁,hbS,hb₁₆,hc₁₆,ha₃₂⟩,hlog,hE₄,hpref⟩,hslope⟩,hscore⟩ := h
  have h₁ : 1 ≤ b := by rw [← hbq]; exact_mod_cast hb₁
  have hS₀ : 0 < (S:ℝ) := by
    have hS : b ≤ (S:ℝ) := by rw [← hbq]; exact_mod_cast hbS
    linarith only [h₁,hS]
  have hc : 0 ≤ cq := by positivity
  have hb₀ : 0 < b := by linarith
  have hlog' : Real.log b ≤ (cq:ℝ) := by
    have hL := (scalarExp_bounds hc hc₁₆).1
    apply (Real.log_le_iff_le_exp hb₀).2
    rw [← hbq]
    exact (by exact_mod_cast hlog : (bq:ℝ) ≤ (scalarExpLower cq:ℝ)).trans hL
  have hE₄' : 4 ≤ (Eq:ℝ) := by exact_mod_cast hE₄
  have hE : (Eq:ℝ) ≤ Real.exp (4*b) := by
    have hbq₁ : 1 ≤ bq := hb₁
    have he := (scalarExp_bounds (q := 2*bq) (by linarith only [hbq₁]) hb₁₆).1
    have hcast : (((2*bq:ℚ):ℝ)) = 2*b := by push_cast; rw [hbq]
    rw [hcast] at he
    have hnonneg : 0 ≤ (scalarExpLower (2*bq):ℝ) := by unfold scalarExpLower; push_cast; positivity
    calc
      _ = (scalarExpLower (2*bq):ℝ)^2 := Rat.cast_pow _ _
      _ ≤ Real.exp (2*b)^2 := pow_le_pow_left₀ hnonneg he _
      _ = _ := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hP : (Pq:ℝ) ≤ Real.pi := by
    have hpi := Real.pi_gt_d6.le
    norm_num [Pq] at hpi ⊢
    exact hpi
  have hP₀ : 0 ≤ (Pq:ℝ) := by positivity
  have hslope' : 6*(S:ℝ)+4 < 4*(Pq:ℝ)*(Eq:ℝ) := by exact_mod_cast hslope
  have hscore' : (aq:ℝ)+(4*(S:ℝ)+2)*b+
      2*(S:ℝ)*(cq:ℝ)+9*(S:ℝ) < (Pq:ℝ)*((Eq:ℝ)-4) := by
    have hq : aq+(4*(S:ℚ)+2)*bq+
        2*(S:ℚ)*cq+9*(S:ℚ) < Pq*(Eq-4) := hscore
    have hcast := (Rat.cast_lt (K := ℝ)).mpr hq
    push_cast at hcast
    rwa [hbq] at hcast
  refine ⟨h₁, hslope'.trans_le ?_, ?_⟩
  · gcongr
  have hleft : Real.log (24*(S:ℝ)^2*(2*(S:ℝ)+b)) ≤ (aq:ℝ) := by
    have H := (scalarExp_bounds (q := aq/2) (by positivity) ha₃₂).1
    have H' : (scalarExpLower (aq/2):ℝ)^2 ≤ Real.exp (aq:ℝ) := by
      have h := pow_le_pow_left₀ (show 0 ≤ (scalarExpLower (aq/2):ℝ) by
        unfold scalarExpLower
        push_cast
        positivity) H 2
      push_cast at h
      rw [pow_two (Real.exp _), ← Real.exp_add, show (aq:ℝ)/2+(aq:ℝ)/2 = (aq:ℝ) by ring] at h
      exact h
    apply (Real.log_le_iff_le_exp (by positivity)).2
    have hcst : (24*(S:ℝ)^2*(2*(S:ℝ)+b)) ≤ (scalarExpLower (aq/2):ℝ)^2 := by
      rw [← hbq]
      exact_mod_cast hpref
    exact hcst.trans H'
  have hright : (Pq:ℝ)*((Eq:ℝ)-4) ≤ Real.pi*(Real.exp (4*b)-4) := by gcongr
  have hmul := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ 2*(S:ℝ) by positivity)
  change Real.log (24*(S:ℝ)^2*(2*(S:ℝ)+b))+(4*(S:ℝ)+2)*b+
    2*(S:ℝ)*Real.log b+9*(S:ℝ)-Real.pi*(Real.exp (4*b)-4) < 0
  exact sub_neg.mpr (((add_le_add (add_le_add (add_le_add hleft le_rfl) hmul) le_rfl).trans_lt
    hscore').trans_le hright)

#print axioms preciseFiniteSliceCutoff_sound

end Nuttall
