import Nuttall.LimitTwoTodaCentralScale
import Nuttall.LimitTwoTodaTailAsymptotic

/-! The actual first-mode version of (8.1) on each fixed positive
interval. The denominator and the two neighbors all keep their
physical sign; the boundary numerator has rank q+1. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set Filter
open scoped Topology

private theorem todaFirstMode_error_le_one {D Q : ℝ} (hD : 0 ≤ D) (hQ : 1 ≤ Q)
    (hSmall : 12*(1+D)*(2+3*D) ≤ Q^4) :
    2*Real.exp (-Q^4)*(1+D*Q^4)*(2+3*(D*Q^4)) ≤ 1 ∧ Real.exp (-Q^4) ≤ 1/2 := by
  let X := Q^4
  let ε := Real.exp (-X)
  have hX : 1 ≤ X := one_le_pow₀ hQ
  have hx : 0 < X := zero_lt_one.trans_le hX
  have he : 0 ≤ ε := by unfold ε; positivity
  have hExp' := Real.pow_div_factorial_le_exp X hx.le 3
  norm_num at hExp'
  have hExp : ε*X^3 ≤ 6 := by
    have H := mul_le_mul_of_nonneg_left hExp' he
    have E : ε*Real.exp X=1 := by unfold ε; rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    rw [E] at H
    linarith only [H]
  have f1 : 1+D*X ≤ (1+D)*X := by linarith only [hX]
  have f2 : 2+3*(D*X) ≤ (2+3*D)*X := by linarith only [hX]
  have hM : 2*ε*(1+D*X)*(2+3*(D*X)) ≤ 1 := by
    have H : 2*ε*(1+D*X)*(2+3*(D*X)) ≤ 2*ε*((1+D)*X)*((2+3*D)*X) := by
      gcongr
    apply H.trans
    suffices E : (2*ε*((1+D)*X)*((2+3*D)*X))*X ≤ 1*X by
      exact (mul_le_mul_iff_left₀ hx).mp E
    calc
      _ = (2*(1+D)*(2+3*D))*(ε*X^3) := by ring
      _ ≤ (2*(1+D)*(2+3*D))*6 := mul_le_mul_of_nonneg_left hExp (by positivity)
      _ = 12*(1+D)*(2+3*D) := by ring
      _ ≤ _ := by simpa only [one_mul] using hSmall
  have hε : ε ≤ 1/2 := by
    have HH : 2*ε ≤ 2*ε*(1+D*X)*(2+3*(D*X)) :=
      (le_mul_of_one_le_right (by positivity) (by linarith only [mul_nonneg hD hx.le] : (1:ℝ) ≤ 1+D*X)).trans
        (le_mul_of_one_le_right (by positivity) (by linarith only [mul_nonneg hD hx.le]))
    linarith only [HH,hM]
  exact ⟨hM,hε⟩

/-- Full signed first physical mode curvature, with no full-theta RR
assumption and no unresolved mass-ratio hypotheses. -/
theorem eventually_firstMode_neg_log_curvature_le (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ p : ℕ, p ≤ q → ∀ t ∈ Ioc (0:ℝ) T,
        let P := signedTodaJet (p+1) (psiFirstMode (2*q))
        0 < P t ∧ -deriv (deriv (fun x => Real.log (P x))) t ≤ C*(q:ℝ)^2/(Real.log q)^2 := by
  obtain ⟨C,D,hC,hD,hCentral⟩ := exists_eventually_todaCentralMass_jets_and_neg_log_curvature_le T
  refine ⟨C+1,by positivity,?_⟩
  let S := 12*(1+D)*(2+3*D)
  have hCast : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hCast
  filter_upwards [hCentral,eventually_firstMode_joint_relative_tail T,eventually_ge_atTop (6:ℕ),
    hCast.eventually (eventually_ge_atTop (max 1 S)),hLog.eventually (eventually_ge_atTop 1)]
    with q hCent hTail hq hQ hLogq p hp t ht P
  have hq1 : (1:ℝ) ≤ q := (le_max_left ..).trans hQ
  have hQ4 : S ≤ (q:ℝ)^4 := ((le_max_right ..).trans hQ).trans
    (le_self_pow₀ hq1 (by norm_num : 4 ≠ 0))
  obtain ⟨he1,he2⟩ := todaFirstMode_error_le_one hD.le hq1 hQ4
  obtain ⟨hZ,hD1,hD2,hL⟩ := hCent p hp t ht
  obtain ⟨_,_,hE0,hE1,hE2⟩ := hTail p hp t ht
  obtain ⟨hPos,H⟩ := firstMode_neg_log_curvature_le_of_tail
    (p := p+1) (m := 2*q) (by omega) (by omega) (by omega) ht.1
    hZ (Real.exp_pos _).le he2 hE0 hE1 hE2 hD1 hD2 hL
  have hLogQ : Real.log (q:ℝ) ≤ q :=
    (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hq1)).trans (by linarith)
  have hScale : (1:ℝ) ≤ (q:ℝ)^2/(Real.log q)^2 :=
    (le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hLogq))).mpr (by
      simpa only [one_mul] using pow_le_pow_left₀ (zero_le_one.trans hLogq) hLogQ 2)
  exact ⟨hPos,H.trans (by nlinarith only [he1,hScale,show (C+1)*(q:ℝ)^2/(Real.log q)^2 =
          C*(q:ℝ)^2/(Real.log q)^2+(q:ℝ)^2/(Real.log q)^2 by ring])⟩

/-- Quantitative (8.1) for the signed first physical mode at integration
level 2q, all 1≤j≤q, including the critical boundary j=q. -/
theorem eventually_firstMode_toda_ratios_le (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ j : ℕ, 1 ≤ j → j ≤ q → ∀ t ∈ Ioc (0:ℝ) T,
        let P := fun k => signedTodaJet k (psiFirstMode (2*q)) t
        let R := P (j-1)*P (j+1)/(P j)^2
        0 ≤ R ∧ R ≤ C*(q:ℝ)^2/(Real.log q)^2 := by
  obtain ⟨C,hC,H⟩ := eventually_firstMode_neg_log_curvature_le T
  refine ⟨C,hC,H.mono ?_⟩
  intro q H j hj hjq t ht P R
  let f := psiFirstMode (2*q)
  have H0 : ∀ k : ℕ, k ≤ q+1 → 0 < P k := by
    intro k hk
    cases k with
    | zero => simp [P,signedTodaJet,wronskian,kernelMinorSign]
    | succ k => exact (H k (by omega) t ht).1
  have E : j-1+1=j := by omega
  have hSmall : wronskian f (j-1) t ≠ 0 :=
    (mul_ne_zero_iff.mp (H0 (j-1) (by omega)).ne').2
  have hp : 0 < signedTodaJet (j-1+1) f t := by rw [E]; exact H0 j (by omega)
  have J := signedTodaJet_ratio_eq_neg_log_curvature (j-1) f (todaFirstMode_contDiff _) t hSmall hp
  rw [E,show j-1+2=j+1 by omega] at J
  have hh := (H (j-1) (by omega) t ht).2
  rw [E] at hh
  exact ⟨div_nonneg (mul_nonneg (H0 (j-1) (by omega)).le (H0 (j+1) (by omega)).le)
    (sq_nonneg (P j)),J.trans_le hh⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_firstMode_neg_log_curvature_le
#print axioms Nuttall.LimitTwo.eventually_firstMode_toda_ratios_le
