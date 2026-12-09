import Nuttall.LimitTwoThetaScalarDenominators
import Nuttall.LimitTwoThetaInverseColumnBound
import Nuttall.LimitTwoCoefficientTransfer

/-! Actual §7.4: the scalar and normalized columns at their physical
indices, with the one-sided low step under the stated RR hypothesis. -/

namespace Nuttall.LimitTwo

open Filter Set
open scoped Topology

private theorem abs_scalarHankelDet_eq_of_signed_nonneg {h : ℕ → ℝ} {P a : ℕ}
    (hp : 0 ≤ signedMomentBlock h P a) :
    |scalarHankelDet h P a| = signedMomentBlock h P a := by
  rw [← abs_of_nonneg hp]
  change |scalarHankelDet h P a| = |kernelMinorSign P * scalarHankelDet h P a|
  simp [kernelMinorSign, abs_mul, abs_pow]

private theorem paired_absMomentBlock_estimate {P n a : ℕ} {t M : ℝ} (ht : 0 ≤ t)
    (hn : P-1 ≤ n+2) (ha : n+2-(P-1)=a)
    (hF : 0 ≤ signedMomentBlock (thetaMoment t) P a)
    (hG : 0 < modeCofactorIntegral (thetaScale t) n (0 : Fin (P+1)))
    (H : fullModeCofactorIntegral (thetaScale t) n (0 : Fin (P+1)) ≤
      M*modeCofactorIntegral (thetaScale t) n (0 : Fin (P+1))) :
    |scalarHankelDet (thetaMoment t) P a| ≤ M*|scalarHankelDet (firstModeMoment t) P a| := by
  obtain ⟨EF,EG⟩ := signedMomentBlock_eq_paired_integrals ht hn ha
  rw [abs_scalarHankelDet_eq_of_signed_nonneg hF,
    abs_scalarHankelDet_eq_of_signed_nonneg (by rw [EG]; exact (mul_pos (physicalCofactorScale_pos _ _) hG).le),
    EF, EG, mul_left_comm M]
  exact mul_le_mul_of_nonneg_left H (physicalCofactorScale_pos _ _).le

private theorem paired_absMomentBlock_reverse {P n a : ℕ} {t M : ℝ} (ht : 0 ≤ t)
    (hn : P-1 ≤ n+2) (ha : n+2-(P-1)=a)
    (hF : 0 < fullModeCofactorIntegral (thetaScale t) n (0 : Fin (P+1)))
    (hG : 0 < modeCofactorIntegral (thetaScale t) n (0 : Fin (P+1)))
    (H : modeCofactorIntegral (thetaScale t) n (0 : Fin (P+1)) ≤
      M*fullModeCofactorIntegral (thetaScale t) n (0 : Fin (P+1))) :
    0 < |scalarHankelDet (thetaMoment t) P a| ∧
    0 < |scalarHankelDet (firstModeMoment t) P a| ∧
    |scalarHankelDet (firstModeMoment t) P a| ≤ M*|scalarHankelDet (thetaMoment t) P a| := by
  obtain ⟨EF,EG⟩ := signedMomentBlock_eq_paired_integrals ht hn ha
  have hf := mul_pos (physicalCofactorScale_pos P t) hF
  have hg := mul_pos (physicalCofactorScale_pos P t) hG
  rw [abs_scalarHankelDet_eq_of_signed_nonneg (by rw [EF]; exact hf.le),
    abs_scalarHankelDet_eq_of_signed_nonneg (by rw [EG]; exact hg.le), EF, EG]
  refine ⟨hf,hg,?_⟩
  rw [mul_left_comm M]
  exact mul_le_mul_of_nonneg_left H (physicalCofactorScale_pos _ _).le

private theorem mul_comparison_ratios {f g u v B K : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hg : 0 ≤ g) (hB : 0 ≤ B) (hf : f ≤ B*g) (hvu : v ≤ K*u) :
    f/u ≤ (B*K)*(g/v) := by
  apply (div_le_iff₀ hu).mpr
  calc
    f ≤ B*g := hf
    _ = ((B*g)/v)*v := by field_simp
    _ ≤ ((B*g)/v)*(K*u) := mul_le_mul_of_nonneg_left hvu (by positivity)
    _ = _ := by ring

noncomputable def thetaScalarLoss : ℝ := 768*(2*Real.exp 104000)^6

/-- §7.4 scalar bound at the exact four Hankel levels: (q+1,2q+1),
(q,2q+1), (q−1,2q), and (q,2q). No additional integration. -/
theorem thetaScalar_mul_columnZero_le_eventually_compact_of_RR (T : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ (hq₀ : 0 < q), ∀ r : ℕ, q+1 < r →
      reverseSignRegular (psi (2*q)) r → ∀ t ∈ Ioc (0:ℝ) T,
      let h := thetaMoment t
      let c := firstInverseColumn h q
      let C := firstInverseColumn h (q+1)
      let d := columnDifference c C
      |momentPair h 0 d / d 0| * |c ⟨0,hq₀⟩| ≤
        thetaScalarLoss * (336*modeCofactorShapeConst*(q:ℝ)^3/Real.log q) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventually_actual_lowBase_integral_le_of_RR T)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (firstModel_low_cofactor_extrapolation_eventually_compact T)
  filter_upwards [eventually_actual_criticalBase_integral_compare,
    eventually_actual_rightBase_integral_compare, eventually_actual_cofactor_integrals_compare,
    firstModeScalar_and_hankelProduct_le_eventually_compact T, eventually_ge_atTop (max N M),
    eventually_ge_atTop (4:ℕ)] with q hC hR hO hScalar hqN hq
  intro hq₀ r hr hRR t ht h c C d
  let X := thetaScale t
  let K := 2*Real.exp 104000
  have hK : 0 < K := by positivity
  have htI : t ∈ Icc (0:ℝ) T := ⟨ht.1.le,ht.2⟩
  have hX : Real.pi ≤ X := by
    unfold X thetaScale
    exact le_mul_of_one_le_right Real.pi_pos.le (Real.one_le_exp_iff.mpr (by linarith [ht.1]))
  have hRRmid : reverseSignRegular (psi (2*q+1)) r :=
    reverseSignRegular.psi_of_le (by omega) hRR
  have hRRlarge : reverseSignRegular (psi (2*(q+1))) r :=
    reverseSignRegular.psi_of_le (by omega) hRR
  have hLow := hN (q+1) (((le_max_left N M).trans hqN).trans (by omega)) r hr
    (show reverseSignRegular (psi (2*(q+1)-1)) r by rwa [show 2*(q+1)-1=2*q+1 by omega]) t ht
  have hModel := hM (q+1) (((le_max_right N M).trans hqN).trans (by omega)) t htI
  have hLF : 0 < signedMomentBlock h (q+1) 0 := by
    have W := signed_wronskian_psi_of_reverseSignRegular hRRmid (by omega) hr ht.1
    change 0 < signedThetaHankel (q+1) (2*q+1) t at W
    rwa [show 2*q+1=(q-2)+(q+1)+2 by omega,
      signedThetaHankel_eq_signedMomentBlock (by omega) (by omega),
      show q-2+2-(q+1-1)=0 by omega] at W
  have hL : |scalarHankelDet h (q+1) 0| ≤
      (768*K^3)*|scalarHankelDet (firstModeMoment t) (q+1) 0| := by
    apply paired_absMomentBlock_estimate (P := q+1) (n := q+1-3) ht.1.le
      (by omega) (by omega) hLF.le
    · simpa only [thetaScale] using hModel.1
    · exact hLow
  have hRight := hR X hX
  have hRight' := paired_absMomentBlock_reverse (P := q) (n := q-1) (a := 2)
    ht.1.le (by omega) (by omega) hRight.1 hRight.2.1 hRight.2.2.2
  have hCenter := hC t ht.1.le
  have hCenter' := paired_absMomentBlock_reverse (P := q) (n := q-2) (a := 1)
    ht.1.le (by omega) (by omega) hCenter.1 hCenter.2.1 hCenter.2.2.2
  have hOther' :
      0 < fullModeCofactorIntegral X (q-1) (0 : Fin ((q-1)+1)) ∧
      0 < modeCofactorIntegral X (q-1) (0 : Fin ((q-1)+1)) ∧
      fullModeCofactorIntegral X (q-1) (0 : Fin ((q-1)+1)) ≤
        K*modeCofactorIntegral X (q-1) (0 : Fin ((q-1)+1)) := by
    obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero hq₀.ne'
    subst q
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
    subst p
    have H := hO b (b+1) (by omega) (by omega) (by omega) X hX 0
    exact ⟨H.1,H.2.1,H.2.2.1⟩
  obtain ⟨hPosF,hPosG,hUp⟩ := hOther'
  have hO' : |scalarHankelDet h (q-1) 3| ≤
      K*|scalarHankelDet (firstModeMoment t) (q-1) 3| := by
    apply paired_absMomentBlock_estimate (P := q-1) (n := q-1) (a := 3)
      ht.1.le (by omega) (by omega) ?_ hPosG hUp
    rw [(signedMomentBlock_eq_paired_integrals (P := q-1) (n := q-1) (a := 3)
      ht.1.le (by omega) (by omega)).1]
    exact (mul_pos (physicalCofactorScale_pos _ _) hPosF).le
  have hU := mul_comparison_ratios hRight'.1 hRight'.2.1 (abs_nonneg _) (by positivity)
    hL hRight'.2.2
  have hV := mul_comparison_ratios hCenter'.1 hCenter'.2.1 (abs_nonneg _) hK.le
    hO' hCenter'.2.2
  have hA : (shiftedMomentMatrix h q).det ≠ 0 := by
    unfold h
    rw [thetaShiftedMoment_det]
    exact (mul_ne_zero_iff.mp
      (signed_wronskian_psi_of_reverseSignRegular hRR (by omega) (by omega) ht.1).ne').2
  have hB : (shiftedMomentMatrix h (q+1)).det ≠ 0 := by
    unfold h
    rw [thetaShiftedMoment_det]
    exact (mul_ne_zero_iff.mp
      (signed_wronskian_psi_of_reverseSignRegular hRRlarge (by omega) hr ht.1).ne').2
  have hd : d 0 ≠ 0 := by
    obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero hq₀.ne'
    subst q
    exact (thetaGeronimus_of_reverseSignRegular hRR hr ht.1).2.2.1
  rw [geronimus_scalar_abs_product_eq h hq₀ hA hB hd (abs_pos.mp hRight'.1)]
  simp only [abs_div]
  have hSc := (hScalar hq₀ t htI).2
  simp only [abs_div] at hSc
  calc
    _ ≤ _ := mul_le_mul hU hV (by positivity) (by positivity)
    _ = thetaScalarLoss * ((|scalarHankelDet (firstModeMoment t) (q+1) 0| /
          |scalarHankelDet (firstModeMoment t) q 2|) * (|scalarHankelDet (firstModeMoment t) (q-1) 3| /
          |scalarHankelDet (firstModeMoment t) q 1|)) := by unfold thetaScalarLoss K; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSc (by unfold thetaScalarLoss; positivity)

noncomputable def thetaBorderAmplitude (q : ℕ) : ℝ :=
  thetaColumnAmplitude q * (1 + thetaScalarLoss * thetaColumnAmplitude q)

/-- The full-theta coefficient bound (7.4), under RR at the exact
integration level 2q, at any rank strictly larger than q+1.
All constants are uniform on each fixed range 0<t≤T. -/
theorem thetaBorderVector_factorial_bound_eventually_compact_of_RR (T : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∀ r : ℕ, q+1 < r →
      reverseSignRegular (psi (2*q)) r → ∀ t ∈ Ioc (0:ℝ) T,
      ∀ i : Fin q, |borderVector (thetaMoment t) q i| ≤
        thetaBorderAmplitude q * (2*thetaColumnScale q)^(i.val+1) / ((i.val+1).factorial : ℝ) := by
  filter_upwards [thetaTwoInverseColumns_factorial_bound_of_RR T,
    thetaScalar_mul_columnZero_le_eventually_compact_of_RR T,
    eventually_ge_atTop (4:ℕ)] with q hCols hS hq
  intro r hr hRR t ht
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
  let q := p+1
  let A := thetaColumnAmplitude q
  let K := thetaColumnScale q
  let M := thetaScalarLoss
  have hA : 0 ≤ A := by unfold A thetaColumnAmplitude; positivity
  have hM : 0 ≤ M := by unfold M thetaScalarLoss; positivity
  have hShape : 0 < modeCofactorShapeConst := zero_lt_one.trans_le (le_max_left ..)
  have hlog : 0 < Real.log q := by
    apply Real.log_pos
    exact_mod_cast (show 1 < q from by dsimp [q]; omega)
  have hK : 0 ≤ K := by
    unfold K thetaColumnScale
    positivity
  have hq₀ : 0 < q := by dsimp [q]; omega
  have hEN : 1 ≤ (Real.exp 104000)^2 := one_le_pow₀ (Real.one_le_exp_iff.mpr (by norm_num))
  have hV : 336*modeCofactorShapeConst*(q:ℝ)^3/Real.log q ≤ A*K := by
    have hR : (0:ℝ) ≤ (q:ℝ)^3 := by positivity
    have hα : (336:ℝ) ≤ 1344*(Real.exp 104000)^2 := by linarith only [hEN]
    unfold A K thetaColumnAmplitude thetaColumnScale
    calc
      _ ≤ ((1344*(Real.exp 104000)^2)*modeCofactorShapeConst*(q:ℝ)^3)/Real.log q :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hα hShape.le) hR) hlog.le
      _ = _ := by ring
  obtain ⟨hc,hC⟩ := hCols hq₀ r hr hRR t ht
  have hγ := (hS hq₀ r hr hRR t ht).trans
    ((mul_le_mul_of_nonneg_left hV hM).trans_eq (by ring : M*(A*K)=M*A*K))
  exact thetaBorderVector_factorial_bound_of_rr hRR hr ht.1 A K M hA hK hM hc hC hγ

private theorem thetaBorderAmplitude_poly :
    ∀ᶠ q : ℕ in atTop, 1 ≤ thetaBorderAmplitude q ∧ thetaBorderAmplitude q ≤ (q:ℝ)^3 := by
  let a := 336*(Real.exp 104000)^2
  let b := 1+thetaScalarLoss*a
  have ha : 1 ≤ a := by
    have H : 1 ≤ (Real.exp 104000)^2 := one_le_pow₀ (Real.one_le_exp_iff.mpr (by norm_num))
    unfold a
    linarith only [H]
  have hb : 1 ≤ b := by
    unfold b thetaScalarLoss
    have H : 0 ≤ 768*(2*Real.exp 104000)^6*a := by positivity
    linarith only [H]
  filter_upwards [eventually_ge_atTop (max (Nat.ceil (a*b)) 1)] with q hq
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast ((le_max_right ..).trans hq : 1 ≤ q)
  have hq₂ : a*b ≤ (q:ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast ((le_max_left ..).trans hq : Nat.ceil (a*b) ≤ q))
  have hA : thetaBorderAmplitude q = (a*q)*(1+thetaScalarLoss*(a*q)) := rfl
  rw [hA]
  constructor
  · have H : (1:ℝ) ≤ a*(q:ℝ) := one_le_mul_of_one_le_of_one_le ha hq₁
    have hP : 0 ≤ thetaScalarLoss*(a*(q:ℝ)) := by unfold thetaScalarLoss; positivity
    exact one_le_mul_of_one_le_of_one_le H (by linarith only [hP])
  · calc
      _ ≤ (a*q)*(b*q) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold b
        nlinarith only [hq₁]
      _ = (a*b)*((q:ℝ)^2) := by ring
      _ ≤ _ := by simpa only [pow_succ, mul_comm _ (q:ℝ)] using
        mul_le_mul_of_nonneg_right hq₂ (sq_nonneg (q:ℝ))

/-- §7.4 with an explicit polynomial prefactor bound and unchanged
q²/log(q) scale. -/
theorem thetaBorderVector_7_4_eventually_compact_of_RR (T : ℝ) :
    ∀ᶠ q : ℕ in atTop,
      1 ≤ thetaBorderAmplitude q ∧ thetaBorderAmplitude q ≤ (q:ℝ)^3 ∧
        ∀ r : ℕ, q+1 < r → reverseSignRegular (psi (2*q)) r →
          ∀ t ∈ Ioc (0:ℝ) T, ∀ i : Fin q,
            |borderVector (thetaMoment t) q i| ≤
              thetaBorderAmplitude q * (2*thetaColumnScale q)^(i.val+1) / ((i.val+1).factorial : ℝ) := by
  filter_upwards [thetaBorderAmplitude_poly, thetaBorderVector_factorial_bound_eventually_compact_of_RR T]
    with q hE hQ
  exact ⟨hE.1,hE.2,hQ⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.thetaScalar_mul_columnZero_le_eventually_compact_of_RR
#print axioms Nuttall.LimitTwo.thetaBorderVector_7_4_eventually_compact_of_RR
