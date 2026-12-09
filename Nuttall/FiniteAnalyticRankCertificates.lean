import Nuttall.FiniteAnalyticShiftBound
import Nuttall.FiniteSliceCutoffs

namespace Nuttall

/-- The square roots are rounded outward by integer square roots.
The exponential bounds use the same rational enclosure as the cutoffs. -/
def finiteAnalyticEarlierScore (R b : ℕ) : ℚ :=
  let q := (b:ℚ)/100
  let x := (173/500)/q
  let qroot := ((Nat.sqrt (20000*b)+1:ℕ):ℚ)/1000
  ((887/1000)/(Nat.sqrt R:ℚ))*
    (2*scalarExpUpperBound ((35/100)*q)*(1+35/100)/(2*x^2*(93/100))+
     2*scalarExpUpperBound ((60/100)*q)*(1+60/100)/(2*(35/100)^2*(80/100))+
     2*scalarExpUpperBound ((82/100)*q)*(1+82/100)/(2*(60/100)^2*(57/100))+
     4*qroot*scalarExpUpperBound q*(71/100)/(82/100)^2)+
  2*scalarExpUpperBound q*(2*(1/10^8)+(2*q/(R:ℚ))*(1/x))

private theorem finiteAnalyticEarlierScore_sound {R b : ℕ}
    (hR : 16405453 ≤ R) (hb : 0 < b) (hb₇ : b ≤ 700) :
    finiteAnalyticEarlierBound (R:ℝ) ((b:ℝ)/100) ≤
      (finiteAnalyticEarlierScore R b:ℝ) := by
  let q : ℚ := (b:ℚ)/100
  let B : ℝ := (b:ℝ)/100
  let U (a : ℚ) : ℝ := (scalarExpUpperBound a:ℝ)
  let root : ℝ := ((Nat.sqrt (20000*b):ℝ)+1)/1000
  have hq : (q:ℝ) = B := by simp [q,B]
  have hb' : 0 < B := by unfold B; positivity
  have hB : B ≤ 7 := by
    unfold B
    have : (b:ℝ) ≤ 700 := by exact_mod_cast hb₇
    linarith
  have hq₀ : 0 ≤ q := by positivity
  have hq₇ : q ≤ 7 := by
    have h : (q:ℝ) ≤ 7 := hq.symm ▸ hB
    exact_mod_cast h
  have hR₀ : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hlow : (Nat.sqrt R:ℝ) ≤ Real.sqrt (R:ℝ) := by
    apply (Real.le_sqrt (by positivity) hR₀.le).2
    exact_mod_cast Nat.sqrt_le' R
  have hlow₀ : 0 < (Nat.sqrt R:ℝ) := by
    exact_mod_cast (show 0 < Nat.sqrt R from (Nat.le_sqrt.2 (by omega : 1^2 ≤ R)))
  have hroot : Real.sqrt (2*B) ≤ root := by
    have hnat := (Nat.lt_succ_sqrt' (20000*b)).le
    have hreal : (20000:ℝ)*(b:ℝ) ≤ ((Nat.sqrt (20000*b)+1:ℕ):ℝ)^2 := by exact_mod_cast hnat
    simp only [Nat.cast_add, Nat.cast_one] at hreal
    refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
    unfold root B
    rw [div_pow]
    apply (le_div_iff₀ (by norm_num)).2
    linarith only [hreal]
  have hExp {a : ℚ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
      Real.exp ((a:ℝ)*B) ≤ U (a*q) := by
    have haq : 0 ≤ a*q := mul_nonneg ha hq₀
    have hmax : a*q ≤ 16 :=
      (mul_le_of_le_one_left hq₀ ha₁).trans (hq₇.trans (by norm_num))
    simpa only [Rat.cast_mul, hq] using scalarExpUpperBound_sound haq hmax
  have hExp₁ := hExp (a := 35/100) (by norm_num) (by norm_num)
  have hExp₂ := hExp (a := 60/100) (by norm_num) (by norm_num)
  have hExp₃ := hExp (a := 82/100) (by norm_num) (by norm_num)
  have hExp₄ : Real.exp B ≤ U q := by
    simpa only [hq] using scalarExpUpperBound_sound hq₀ (hq₇.trans (by norm_num : (7:ℚ) ≤ 16))
  push_cast at hExp₁ hExp₂ hExp₃
  unfold finiteAnalyticEarlierBound finiteAnalyticEarlierScore
  push_cast
  change let x := (173/500:ℝ)/B
         ((887/1000)/Real.sqrt (R:ℝ))*
          (2*Real.exp ((35/100)*B)*(1+35/100)/(2*x^2*(93/100))+
           2*Real.exp ((60/100)*B)*(1+60/100)/(2*(35/100)^2*(80/100))+
           2*Real.exp ((82/100)*B)*(1+82/100)/(2*(60/100)^2*(57/100))+
           4*Real.sqrt (2*B)*Real.exp B*(71/100)/(82/100)^2)+
          2*Real.exp B*(2*(1/10^8)+(2*B/(R:ℝ))*(1/x)) ≤
        ((887/1000)/(Nat.sqrt R:ℝ))*
          (2*U ((35/100)*q)*(1+35/100)/(2*x^2*(93/100))+
           2*U ((60/100)*q)*(1+60/100)/(2*(35/100)^2*(80/100))+
           2*U ((82/100)*q)*(1+82/100)/(2*(60/100)^2*(57/100))+
           4*root*U q*(71/100)/(82/100)^2)+
          2*U q*(2*(1/10^8)+(2*B/(R:ℝ))*(1/x))
  intro x
  have hlinear (e E c d : ℝ) (he : e ≤ E) (hc : 0 ≤ c) (hd : 0 ≤ d) :
      2*e*c/d ≤ 2*E*c/d :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) hc) hd
  have h₁ := hlinear _ _ (1+35/100) (2*x^2*(93/100)) hExp₁ (by norm_num) (by positivity)
  have h₂ := hlinear _ _ (1+60/100) (2*(35/100)^2*(80/100)) hExp₂ (by norm_num) (by norm_num)
  have h₃ := hlinear _ _ (1+82/100) (2*(60/100)^2*(57/100)) hExp₃ (by norm_num) (by norm_num)
  have h₄ : 4*Real.sqrt (2*B)*Real.exp B*(71/100)/(82/100)^2 ≤
      4*root*U q*(71/100)/(82/100)^2 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hroot (by norm_num))
      hExp₄ (Real.exp_nonneg _) (by positivity)) (by norm_num)
  have ha : (887/1000:ℝ)/Real.sqrt R ≤ (887/1000)/(Nat.sqrt R:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hlow₀ hlow
  have hflat := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hExp₄ (by norm_num : (0:ℝ) ≤ 2))
    (show 0 ≤ 2*(1/10^8)+(2*B/(R:ℝ))*(1/x) by dsimp only [x]; positivity)
  exact add_le_add
    (mul_le_mul ha (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) (by positivity) (by positivity))
    hflat

private def checkAnalyticRank (row : FiniteSliceCutoff) : Bool :=
  decide (16405453 ≤ row.firstRank ∧ 0 < row.cutoffHundredths ∧ row.cutoffHundredths ≤ 700) &&
    decide ((1/250:ℚ)+(1+1/250)/100+finiteAnalyticEarlierScore row.firstRank row.cutoffHundredths < 1)

private theorem preprintAnalyticRankCertificates_checked :
    preprintFiniteSliceCutoffs.all
      (fun row => decide (row.lastRank < 16405453) || checkAnalyticRank row) = true := by
  native_decide

theorem preprintAnalyticRankCertificate_sound {row : FiniteSliceCutoff}
    (hrow : row ∈ preprintFiniteSliceCutoffs) (hR : 16405453 ≤ row.lastRank) :
    16405453 ≤ row.firstRank ∧ row.cutoff ≤ 7 ∧
      1/250+(1+1/250)/100+finiteAnalyticEarlierBound (row.firstRank:ℝ) row.cutoff < 1 := by
  have h := List.all_eq_true.mp preprintAnalyticRankCertificates_checked row hrow
  simp only [Bool.or_eq_true, decide_eq_true_eq, checkAnalyticRank, Bool.and_eq_true] at h
  obtain ⟨⟨hfirst, hb, hb₇⟩, hs⟩ := h.resolve_left (not_lt_of_ge hR)
  have hB : row.cutoff ≤ 7 := by
    unfold FiniteSliceCutoff.cutoff
    have : (row.cutoffHundredths:ℝ) ≤ 700 := by exact_mod_cast hb₇
    linarith
  have hs' : (1/250:ℝ)+(1+1/250)/100+
      (finiteAnalyticEarlierScore row.firstRank row.cutoffHundredths:ℝ) < 1 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hs
    push_cast at h
    exact h
  exact ⟨hfirst, hB, (add_le_add le_rfl (finiteAnalyticEarlierScore_sound hfirst hb hb₇)).trans_lt hs'⟩

end Nuttall
