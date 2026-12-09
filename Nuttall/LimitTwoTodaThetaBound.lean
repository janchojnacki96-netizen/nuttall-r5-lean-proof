import Nuttall.LimitTwoTodaFirstModelBound
import Nuttall.LimitTwoThetaScalarDenominators

/-! Equation (8.1) for actual full theta at level 2q.
The rank q+1 numerator is the two-deficit block: it is
not an instance of the nonnegative-deficit comparison. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set Filter
open scoped Topology

/-- Compare the actual signed consecutive Hankels at every rank from
zero through q, and only at the common physical level 2q. -/
theorem eventually_theta_signedHankel_le_ge_firstMode :
    ∀ᶠ q : ℕ in atTop, ∀ P ≤ q, ∀ t ≥ (0:ℝ),
      let F := signedThetaHankel P (2*q) t
      let G := signedTodaJet P (psiFirstMode (2*q)) t
      let κ := 2*Real.exp 104000
      0 < F ∧ 0 < G ∧ F ≤ κ*G ∧ G ≤ κ*F := by
  filter_upwards [eventually_actual_consecutiveBase_integral_compare,eventually_ge_atTop (4:ℕ)]
    with q H hq P hP t ht F G κ
  by_cases hp : P=0
  · subst P
    have h : 1 ≤ κ := by
      unfold κ
      linarith only [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 104000)]
    simpa [F,G,signedThetaHankel,signedTodaJet,kernelMinorSign,wronskian] using h
  let n := 2*q-P-2
  have hm : n+P+2=2*q := by dsimp [n]; omega
  have hF : F = physicalCofactorScale P t *
      fullModeCofactorIntegral (thetaScale t) n (0 : Fin (P+1)) := by
    unfold F
    rw [← hm,signedThetaHankel_eq_signedMomentBlock (by omega) (by omega)]
    exact (signedMomentBlock_eq_paired_integrals ht (by omega) (a := n+2-(P-1)) rfl).1
  have hG : G = physicalCofactorScale P t *
      modeCofactorIntegral (thetaScale t) n (0 : Fin (P+1)) := by
    unfold G
    rw [← hm,signedFirstModeHankel_eq_signedMomentBlock (by omega) (by omega)]
    exact (signedMomentBlock_eq_paired_integrals ht (by omega) (a := n+2-(P-1)) rfl).2
  obtain ⟨hFpos,hGpos,hFG,hGF⟩ := H P (by omega) hP t ht
  have Hs := physicalCofactorScale_pos P t
  rw [hF,hG]
  refine ⟨mul_pos Hs hFpos,mul_pos Hs hGpos,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hFG Hs.le).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left hGF Hs.le).trans_eq (by ring)

/-- The orientation and upper bound of the physical boundary
numerator. The upper bound uses exactly h=2, applied at level 2q,
not an extra integration or an assumed comparison of low minors. -/
theorem eventually_theta_boundaryHankel_le_firstMode_of_RR (T : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ r > q+1, reverseSignRegular (psi (2*q)) r →
      ∀ t ∈ Ioc (0:ℝ) T,
        let F := signedThetaHankel (q+1) (2*q) t
        let G := signedTodaJet (q+1) (psiFirstMode (2*q)) t
        0 < F ∧ F ≤ (110592*(2*Real.exp 104000)^5)*G := by
  obtain ⟨Q,H⟩ := eventually_atTop.1 (eventually_actual_twoDeficit_Hankel_le_of_RR T)
  filter_upwards [eventually_ge_atTop Q] with q hq r hr hRR t ht F G
  have hlevel : 2*(q+1)-2=2*q := by omega
  have h := H (q+1) (by omega) r hr (by rwa [hlevel]) t ht
  exact ⟨signed_wronskian_psi_of_reverseSignRegular hRR (by omega) hr ht.1,by
    simpa only [hlevel] using h⟩

/-- The actual inequality (8.1) for all j, including j=q,
on each fixed positive compact-time range under the same
contradiction-hypothesis RR at order r>q+1, level 2q. -/
theorem eventually_theta_todaRatios_le_of_RR (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r > q+1, reverseSignRegular (psi (2*q)) r →
        ∀ j : ℕ, 1 ≤ j → j ≤ q → ∀ t ∈ Ioc (0:ℝ) T,
          let F := fun k => signedThetaHankel k (2*q) t
          let R := F (j-1)*F (j+1)/(F j)^2
          0 ≤ R ∧ R ≤ C*(q:ℝ)^2/(Real.log q)^2 := by
  obtain ⟨C,hC,H⟩ := eventually_firstMode_toda_ratios_le T
  let κ : ℝ := 2*Real.exp 104000
  let B : ℝ := 110592*κ^5
  let D : ℝ := κ^3*B
  have hκ : 1 ≤ κ := by
    unfold κ
    linarith only [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 104000)]
  have hκ₀ : 0 < κ := zero_lt_one.trans_le hκ
  have hB : κ ≤ B := by
    have H := le_self_pow₀ hκ (by norm_num : 5 ≠ 0)
    exact H.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hB₀ : 0 < B := hκ₀.trans_le hB
  have hD : 0 < D := mul_pos (pow_pos hκ₀ _) hB₀
  refine ⟨D*C,mul_pos hD hC,?_⟩
  filter_upwards [H,eventually_theta_signedHankel_le_ge_firstMode,
    eventually_theta_boundaryHankel_le_firstMode_of_RR T] with q HM HC HB r hr hRR j hj hjq t ht F R
  let G := fun k => signedTodaJet k (psiFirstMode (2*q)) t
  obtain ⟨hF₁,hG₁,hF₁G₁,_⟩ := HC (j-1) (by omega) t ht.1.le
  obtain ⟨hF₀,hG₀,_,hG₀F₀⟩ := HC j hjq t ht.1.le
  have hLast : 0 < F (j+1) ∧ F (j+1) ≤ B*G (j+1) := by
    by_cases h : j=q
    · subst j
      exact HB r hr hRR t ht
    · obtain ⟨hF,hG,hFG,_⟩ := HC (j+1) (by omega) t ht.1.le
      exact ⟨hF,hFG.trans (mul_le_mul_of_nonneg_right hB hG.le)⟩
  have hNonneg : 0 ≤ R := div_nonneg (mul_nonneg hF₁.le hLast.1.le) (sq_nonneg (F j))
  have hNum : F (j-1)*F (j+1) ≤ (κ*G (j-1))*(B*G (j+1)) :=
    mul_le_mul hF₁G₁ hLast.2 hLast.1.le (mul_nonneg hκ₀.le hG₁.le)
  have hGlast : 0 ≤ G (j+1) := by
    exact nonneg_of_mul_nonneg_right (hLast.1.le.trans hLast.2) hB₀
  have hDen : (G j)^2 ≤ (κ*F j)^2 := pow_le_pow_left₀ hG₀.le hG₀F₀ 2
  have hR : R ≤ D*(G (j-1)*G (j+1)/(G j)^2) := by
    have hF2 : 0 < (F j)^2 := sq_pos_of_pos hF₀
    have hG2 : 0 < (G j)^2 := sq_pos_of_pos hG₀
    calc
      R ≤ ((κ*G (j-1))*(B*G (j+1)))/(F j)^2 :=
        div_le_div_of_nonneg_right hNum hF2.le
      _ = (((κ*G (j-1))*(B*G (j+1)))*κ^2)/(κ*F j)^2 := by
        rw [mul_pow]
        field_simp
        ring
      _ ≤ (((κ*G (j-1))*(B*G (j+1)))*κ^2)/(G j)^2 :=
        div_le_div_of_nonneg_left (by positivity) hG2 hDen
      _ = D*(G (j-1)*G (j+1)/(G j)^2) := by unfold D; ring
  have Hq := (HM j hj hjq t ht).2
  exact ⟨hNonneg,hR.trans ((mul_le_mul_of_nonneg_left Hq hD.le).trans_eq (by ring))⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_theta_signedHankel_le_ge_firstMode
#print axioms Nuttall.LimitTwo.eventually_theta_boundaryHankel_le_firstMode_of_RR
#print axioms Nuttall.LimitTwo.eventually_theta_todaRatios_le_of_RR
