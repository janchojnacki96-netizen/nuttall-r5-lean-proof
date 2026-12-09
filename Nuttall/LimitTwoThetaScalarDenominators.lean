import Nuttall.LimitTwoActualSignedCube
import Nuttall.LimitTwoModelConsecutiveTail
import Nuttall.LimitTwoFirstModeScalar
import Nuttall.LimitTwoModelCutMoment
import Nuttall.LimitTwoRRExtrapolation
import Nuttall.LimitTwoSignedToda

/-! The two genuine denominator families in the Geronimus scalar. -/

namespace Nuttall.LimitTwo

open Filter Set Matrix MeasureTheory
open scoped Topology

theorem fullModel_base_cofactor_reindex {p : ℕ} (X : ℝ) (a : ℕ) :
    fullModeCofactorIntegral X a (0 : Fin (p+1)) =
      fullModeCofactorIntegral X (a+1) (Fin.last p) ∧
    modeCofactorIntegral X a (0 : Fin (p+1)) =
      modeCofactorIntegral X (a+1) (Fin.last p) := by
  have E (i : Fin p) : a+(i.val+1)=a+1+i.val := by omega
  constructor
  · unfold fullModeCofactorIntegral fullModeCofactorIntegrand
    simp only [Fin.zero_succAbove, Fin.val_succ, Fin.succAbove_last, Fin.val_castSucc, E]
  · unfold modeCofactorIntegral
    simp only [modeCofactorSignedDensity_eq_orthant, Fin.zero_succAbove, Fin.val_succ,
      Fin.succAbove_last, Fin.val_castSucc, E]

private theorem full_consecutive_density_eq {r P : ℕ} (hr : 2 ≤ r) (hP : P ≤ r) (X : ℝ) (u : Fin P → ℝ) :
    fullModeCofactorIntegrand X (2*r-P-2) (0 : Fin (P+1)) u =
      shiftedOrthantIntegrand X (fun (i _ : Fin P) => shiftedMoment (2*r-P+i.val-1)) u := by
  unfold fullModeCofactorIntegrand
  congr 1
  funext i j
  simp only [Fin.zero_succAbove, Fin.val_succ]
  exact congrArg shiftedMoment (by omega)

/-- The signed consecutive mass comparison at all admissible ranks no greater than r. -/
theorem eventually_actual_consecutiveBase_integral_compare :
    ∀ᶠ r : ℕ in atTop, ∀ P : ℕ, 0 < P → P ≤ r → ∀ t : ℝ, 0 ≤ t →
      let X := thetaScale t
      let F := fullModeCofactorIntegral X (2*r-P-2) (0 : Fin (P+1))
      let G := modeCofactorIntegral X (2*r-P-2) (0 : Fin (P+1))
      0 < F ∧ 0 < G ∧ F ≤ (2*Real.exp 104000)*G ∧ G ≤ (2*Real.exp 104000)*F := by
  filter_upwards [eventually_actual_consecutiveBaseCore_compare, eventually_ge_atTop (10^11:ℕ)]
    with r hCore hr P hP hPr t ht
  intro X F G
  let B := shiftCriticalCutoff r
  let Q := thetaCentralCube P B
  let f := fullModeCofactorIntegrand X (2*r-P-2) (0 : Fin (P+1))
  let g := modeCofactorSignedDensity X (2*r-P-2) (0 : Fin (P+1))
  let C := fullModeSignedCore X B (2*r-P-2) (0 : Fin (P+1))
  let D := modelModeSignedCore X B (2*r-P-2) (0 : Fin (P+1))
  have hr' : (10^11:ℝ) ≤ r := by exact_mod_cast hr
  have hB : 0 < B := by
    have H := (shiftCriticalCutoff_large_rank_bounds hr').1
    dsimp [B]
    linarith
  have hX : Real.pi ≤ X := by
    unfold X thetaScale
    exact le_mul_of_one_le_right Real.pi_pos.le (Real.one_le_exp_iff.mpr (by linarith))
  have hQ : MeasurableSet Q := MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  obtain ⟨hS,hC,hD,hCD,hDC,_⟩ := hCore P hP hPr X hX
  have hI : Integrable f (positiveOrthant P) :=
    integrable_shiftedOrthant (by linarith [Real.pi_pos] : 0 < X)
      (fun i => (2*r-P-2)+((0 : Fin (P+1)).succAbove i).val)
  have hJ : Integrable g (positiveOrthant P) := modeCofactorSignedDensity_integrable
    (n := 2*r-P-2) (X := X) (p := P) (by linarith [Real.pi_gt_three]) 0
  have hFcut : (∫ u in Qᶜ, |f u| ∂positiveOrthant P) ≤ (1/4:ℝ)*∫ u, |f u| ∂positiveOrthant P := by
    simp_rw [f, full_consecutive_density_eq (by omega : 2 ≤ r) hPr]
    have H := shiftedOrthant_relative_tail_le (r := r) (p := P) (by omega) hP hPr ht hB
    exact H.trans (mul_le_mul_of_nonneg_right
      (shiftRelativeTailRatio_mul_lt_quarter (by omega) hPr hX).le
      (integral_nonneg (fun _ => abs_nonneg _)))
  have hGcut : (∫ u in Qᶜ, |g u| ∂positiveOrthant P) ≤ (1/4:ℝ)*∫ u, |g u| ∂positiveOrthant P := by
    simpa only [g, abs_modeCofactorSignedDensity] using
      firstModel_consecutiveBase_exterior_le_quarter (by omega : 4 ≤ r) hP hPr hX hB
  have hF := (signed_cube_integral_bounds hQ hI (hS.mono fun _ h => h.1) hFcut).2
  have hG := (signed_cube_integral_bounds hQ hJ (hS.mono fun _ h => h.2) hGcut).2
  change (2/3:ℝ)*C ≤ F ∧ F ≤ (4/3:ℝ)*C at hF
  change (2/3:ℝ)*D ≤ G ∧ G ≤ (4/3:ℝ)*D at hG
  change 0 < C at hC
  change 0 < D at hD
  change C ≤ Real.exp 104000*D at hCD
  change D ≤ Real.exp 104000*C at hDC
  refine ⟨by linarith only [hF.1,hC], by linarith only [hG.1,hD], ?_, ?_⟩
  · calc
      _ ≤ (4/3:ℝ)*C := hF.2
      _ ≤ (4/3:ℝ)*(Real.exp 104000*D) := mul_le_mul_of_nonneg_left hCD (by norm_num)
      _ = (2*Real.exp 104000)*((2/3:ℝ)*D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hG.1 (by positivity)
  · calc
      _ ≤ (4/3:ℝ)*D := hG.2
      _ ≤ (4/3:ℝ)*(Real.exp 104000*C) := mul_le_mul_of_nonneg_left hDC (by norm_num)
      _ = (2*Real.exp 104000)*((2/3:ℝ)*C) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hF.1 (by positivity)

/-- No extra integration is spent on the consecutive denominator at g=0. -/
theorem eventually_actual_criticalBase_integral_compare :
    ∀ᶠ r : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
      let X := thetaScale t
      let F := fullModeCofactorIntegral X (r-2) (0 : Fin (r+1))
      let G := modeCofactorIntegral X (r-2) (0 : Fin (r+1))
      0 < F ∧ 0 < G ∧ F ≤ (2*Real.exp 104000)*G ∧ G ≤ (2*Real.exp 104000)*F := by
  filter_upwards [eventually_actual_consecutiveBase_integral_compare,
    eventually_ge_atTop (4:ℕ)] with r H hr t ht
  simpa only [show 2*r-r-2=r-2 by omega] using H r (by omega) le_rfl t ht

/-- The right neighbor (integration level 2r+1) has the same
two-sided comparison after exact reindexing at spatial rank r+1. -/
theorem eventually_actual_rightBase_integral_compare :
    ∀ᶠ r : ℕ in atTop, ∀ X : ℝ, Real.pi ≤ X →
      let F := fullModeCofactorIntegral X (r-1) (0 : Fin (r+1))
      let G := modeCofactorIntegral X (r-1) (0 : Fin (r+1))
      0 < F ∧ 0 < G ∧ F ≤ (2*Real.exp 104000)*G ∧ G ≤ (2*Real.exp 104000)*F := by
  have H := eventually_actual_cofactor_integrals_compare
  rw [eventually_atTop] at H
  obtain ⟨Q₀,H⟩ := H
  filter_upwards [eventually_ge_atTop Q₀, eventually_ge_atTop (2:ℕ)] with r hr h₂ X hX
  intro F G
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have E := fullModel_base_cofactor_reindex (p := p+1) X p
  have H' := H (p+2) (by omega) p (p+1) (by omega) (by omega) (by omega) X hX (Fin.last (p+1))
  change 0 < fullModeCofactorIntegral X p (0 : Fin (p+2)) ∧
    0 < modeCofactorIntegral X p (0 : Fin (p+2)) ∧ _
  dsimp only [F,G]
  simp only [Nat.succ_sub_one]
  rw [E.1,E.2]
  exact ⟨H'.1,H'.2.1,H'.2.2.1,H'.2.2.2.1⟩

/-- Real signed moment block with a physical lower index. -/
noncomputable def signedMomentBlock (h : ℕ → ℝ) (P a : ℕ) : ℝ :=
  kernelMinorSign P * (Matrix.of fun i j : Fin P => h (i.val+j.val+a)).det

noncomputable def physicalCofactorScale (P : ℕ) (t : ℝ) : ℝ :=
  modeCofactorShiftScale P t/((P.factorial:ℝ)*(2:ℝ)^P)

theorem physicalCofactorScale_pos (P : ℕ) (t : ℝ) : 0 < physicalCofactorScale P t := by
  unfold physicalCofactorScale
  exact div_pos (modeCofactorShiftScale_pos P t) (by positivity)

/-- The normalized Andréief prefactor is literally shared by both kernels
and does not change between the three integration levels at fixed rank. -/
theorem signedMomentBlock_eq_paired_integrals {P n a : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hn : P-1 ≤ n+2) (ha : n+2-(P-1)=a) :
    signedMomentBlock (thetaMoment t) P a =
      physicalCofactorScale P t * fullModeCofactorIntegral (thetaScale t) n (0 : Fin (P+1)) ∧
    signedMomentBlock (firstModeMoment t) P a =
      physicalCofactorScale P t * modeCofactorIntegral (thetaScale t) n (0 : Fin (P+1)) := by
  have E : (Matrix.of fun i j : Fin P => firstModeMoment t (i.val+j.val+a)) =
      firstModeAugmentedMinorMatrix n (0 : Fin (P+1)) t := by
    ext i j
    simp only [firstModeMoment, firstModeAugmentedMinorMatrix, Matrix.of_apply,
      Fin.succAbove_zero, Fin.val_succ, ha]
    exact congrArg (fun k => psiFirstMode k t) (by omega)
  have hF := thetaMoment_hankel_det_eq_full_integral ht hn ha
  have hM := firstModeAugmentedMinor_det_eq_signed_integral hn (0 : Fin (P+1)) ht
  change _ = modeCofactorShiftScale P t * modeCofactorIntegral (thetaScale t) n (0 : Fin (P+1))
    at hM
  rw [← E] at hM
  have hS : ((P.factorial:ℝ)*(2:ℝ)^P) ≠ 0 := by positivity
  constructor
  · unfold signedMomentBlock kernelMinorSign physicalCofactorScale
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hS).mpr (by linear_combination hF)
  · unfold signedMomentBlock kernelMinorSign physicalCofactorScale
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hS).mpr (by linear_combination hM)

/-- At the low, central, and right levels the signed Hankel used in
Toda is exactly a physical moment block (not a reordered scale). -/
theorem signedThetaHankel_eq_signedMomentBlock {P n : ℕ} (hP : 0 < P) (hn : P-1 ≤ n+2)
    (t : ℝ) :
    signedThetaHankel P (n+P+2) t = signedMomentBlock (thetaMoment t) P (n+2-(P-1)) := by
  let a := n+2-(P-1)
  have E : (Matrix.of fun i j : Fin P => thetaMoment t (i.val+j.val+a)) =
      psiMomentBlock P (a+1) t := by
    ext i j
    simp only [thetaMoment, psiMomentBlock, Matrix.of_apply]
    exact congrArg (fun k => psi k t) (by omega)
  unfold signedThetaHankel signedMomentBlock
  rw [E, psiMomentBlock_det]
  have hi : a+1+2*(P-1)=n+P+2 := by dsimp [a]; omega
  rw [hi]

/-- One-sided low comparison at 2P−1. Positivity of the inner
minor in Toda is supplied by the RR hypothesis; no positivity
of the target low cofactor is used to derive this upper bound. -/
theorem eventually_actual_lowBase_integral_le_of_RR (T : ℝ) :
    ∀ᶠ P : ℕ in atTop, ∀ r : ℕ, P < r → reverseSignRegular (psi (2*P-1)) r →
      ∀ t ∈ Ioc (0:ℝ) T,
        fullModeCofactorIntegral (thetaScale t) (P-3) (0 : Fin (P+1)) ≤
          (768*(2*Real.exp 104000)^3)*modeCofactorIntegral (thetaScale t) (P-3) (0 : Fin (P+1)) := by
  filter_upwards [eventually_actual_criticalBase_integral_compare,
    eventually_actual_rightBase_integral_compare, firstModel_low_cofactor_extrapolation_eventually_compact T,
    eventually_ge_atTop (4:ℕ)] with P hC hR hModel hP r hr hRR t ht
  let X := thetaScale t
  let F (i : ℕ) := fullModeCofactorIntegral X i (0 : Fin (P+1))
  let G (i : ℕ) := modeCofactorIntegral X i (0 : Fin (P+1))
  let D := physicalCofactorScale P t
  have hD : 0 < D := physicalCofactorScale_pos P t
  have hX : Real.pi ≤ X := by
    unfold X thetaScale
    exact le_mul_of_one_le_right Real.pi_pos.le (Real.one_le_exp_iff.mpr (by linarith [ht.1]))
  have hCenter := hC t ht.1.le
  have hRight := hR X hX
  have hMod := hModel t ⟨ht.1.le,ht.2⟩
  have E (i : ℕ) (hi : P-3 ≤ i) :
      signedThetaHankel P (i+P+2) t = D*F i := by
    rw [signedThetaHankel_eq_signedMomentBlock (P := P) (n := i) (by omega) (by omega)]
    exact (signedMomentBlock_eq_paired_integrals (P := P) (n := i) ht.1.le (by omega)
      (a := i+2-(P-1)) rfl).1
  have HH := signedThetaHankel_logConcave_of_rr (k := P-1) (s := 1)
    (show reverseSignRegular (psi (1+2*(P-1))) r by
      rwa [show 1+2*(P-1)=2*P-1 by omega]) (by omega) ht.1
  rw [show (P-1)+1=P by omega, show 1+2*(P-1)=P-3+P+2 by omega,
    show P-3+P+2+1=P-2+P+2 by omega,
    show P-3+P+2+2=P-1+P+2 by omega,
    E _ (by omega), E _ (by omega), E _ (by omega)] at HH
  have hfull : F (P-3)*F (P-1) ≤ (F (P-2))^2 := by
    apply (mul_le_mul_iff_right₀ (pow_pos hD 2)).mp
    calc
      _ = (D*F (P-3))*(D*F (P-1)) := by ring
      _ ≤ (D*F (P-2))^2 := HH
      _ = _ := by ring
  exact firstMode_low_comparison 1 (C := 768) (κ := 2*Real.exp 104000)
    (by norm_num) (by positivity) hMod.1.le hMod.2.2.1.le hCenter.1.le hRight.1
    (by simpa only [pow_one] using hfull)
    (by simpa only [pow_one, Nat.reduceAdd, thetaScale] using hMod.2.2.2)
    hCenter.2.2.1 hRight.2.2.2

/-- The signed first-mode Toda jet uses exactly the same moment block
as full theta when the integration level is at least 2(P-1). -/
theorem signedFirstModeHankel_eq_signedMomentBlock {P n : ℕ} (hP : 0 < P) (hn : P-1 ≤ n+2)
    (t : ℝ) :
    signedTodaJet P (psiFirstMode (n+P+2)) t =
      signedMomentBlock (firstModeMoment t) P (n+2-(P-1)) := by
  let m := n+P+2
  let A : Matrix (Fin P) (Fin P) ℝ :=
    Matrix.of (fun i j => psiFirstMode (m-(i.val+j.val)) t)
  have hd : wronskian (psiFirstMode m) P t = A.det := by
    rw [← det_remove_entry_signs A]
    unfold wronskian
    congr 1
    ext i j
    simp only [Matrix.of_apply,A]
    exact iteratedDeriv_psiFirstMode (by have := i.isLt; have := j.isLt; dsimp [m]; omega) t
  have hA : A.submatrix Fin.revPerm Fin.revPerm =
      Matrix.of (fun i j : Fin P => firstModeMoment t (i.val+j.val+(n+2-(P-1)))) := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.revPerm_apply, Matrix.of_apply,A,firstModeMoment]
    congr 1
    rw [Fin.val_rev,Fin.val_rev]
    have := i.isLt
    have := j.isLt
    dsimp [m]
    omega
  unfold signedTodaJet signedMomentBlock
  rw [hd,← hA,Matrix.det_submatrix_equiv_self]

/-- The consecutive model matrix at integration level n+P+2.
Unlike the generic omitted-column matrix, this includes the corner
at level zero: deleting the first weight raises the lowest available
separated index by one before any natural-number subtraction. -/
theorem signedFirstModeHankel_eq_consecutive_integral {P n : ℕ} (hn : P-1 ≤ n+3)
    {t : ℝ} (ht : 0 ≤ t) :
    signedTodaJet P (psiFirstMode (n+P+2)) t =
      physicalCofactorScale P t * modeCofactorIntegral (thetaScale t) n (0 : Fin (P+1)) := by
  let m := n+P+2
  let A : Matrix (Fin P) (Fin P) ℝ :=
    Matrix.of (fun i j => psiFirstMode (m-(P-1)+i.val-j.val) t)
  have hn' : 2*(P-1) ≤ m := by dsimp [m]; omega
  have E : (2:ℝ) • A = Matrix.of (fun (i j : Fin P) =>
      firstModeSeparatedEntry (n+((0 : Fin (P+1)).succAbove i).val) j.val t) := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    simp only [Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,A,Fin.succAbove_zero,Fin.val_succ]
    have hJ : j.val ≤ n+(i.val+1)+2 := by omega
    rw [firstModeSeparatedEntry_eq_twice_tail hJ ht]
    congr 2
    dsimp [m]
    omega
  have H := firstMode_omitted_entry_det_eq_signed_integral (p := P) n 0 ht
  rw [← E, Matrix.det_smul, Fintype.card_fin] at H
  change (P.factorial:ℝ)*((2:ℝ)^P*A.det) =
    modeCofactorShiftScale P t * modeCofactorIntegral (thetaScale t) n (0 : Fin (P+1)) at H
  unfold signedTodaJet kernelMinorSign physicalCofactorScale
  rw [signed_firstMode_wronskian_eq_tail_det hn' t,div_mul_eq_mul_div]
  exact (eq_div_iff (by positivity)).mpr (by linear_combination H)

/-- Exact h=2 in (6.1): a one-sided physical first-mode comparison at
rank P and integration level 2P−2. The RR hypothesis is at that
very level; no signed comparison with a nonnegative deficit is used
at the low level, and no strictness of the target is needed here. -/
theorem eventually_actual_twoDeficit_Hankel_le_of_RR (T : ℝ) :
    ∀ᶠ P : ℕ in atTop, ∀ r : ℕ, P < r → reverseSignRegular (psi (2*P-2)) r →
      ∀ t ∈ Ioc (0:ℝ) T, signedThetaHankel P (2*P-2) t ≤
          (110592*(2*Real.exp 104000)^5)*signedTodaJet P (psiFirstMode (2*P-2)) t := by
  filter_upwards [eventually_actual_criticalBase_integral_compare,
    eventually_actual_rightBase_integral_compare,firstModel_two_deficit_cofactor_extrapolation_eventually_compact T,
    eventually_ge_atTop (8:ℕ)] with P hC hR hModel hP r hr hRR t ht
  let X := thetaScale t
  let F (i : ℕ) := fullModeCofactorIntegral X i (0 : Fin (P+1))
  let G (i : ℕ) := modeCofactorIntegral X i (0 : Fin (P+1))
  let D := physicalCofactorScale P t
  have hD : 0 < D := physicalCofactorScale_pos P t
  have hX : Real.pi ≤ X := by
    unfold X thetaScale
    exact le_mul_of_one_le_right Real.pi_pos.le (Real.one_le_exp_iff.mpr (by linarith [ht.1]))
  have hCenter := hC t ht.1.le
  have hRight := hR X hX
  have hMod := hModel t ⟨ht.1.le,ht.2⟩
  let low := signedThetaHankel P (2*P-2) t
  have E (i : ℕ) (hi : P-3 ≤ i) :
      signedThetaHankel P (i+P+2) t = D*F i := by
    rw [signedThetaHankel_eq_signedMomentBlock (P := P) (n := i) (by omega) (by omega)]
    exact (signedMomentBlock_eq_paired_integrals (P := P) (n := i) ht.1.le (by omega)
      (a := i+2-(P-1)) rfl).1
  have HH := signedThetaHankel_extrapolate_two_of_rr (k := P-1) (r := r)
    (show reverseSignRegular (psi (2*(P-1))) r by
      rwa [show 2*(P-1)=2*P-2 by omega]) (by omega) ht.1
  rw [show (P-1)+1=P by omega,
    show 2*(P-1)+2=P-2+P+2 by omega,
    show 2*(P-1)+3=P-1+P+2 by omega,
    show 2*(P-1)=2*P-2 by omega, E _ (by omega), E _ (by omega)] at HH
  change low*(D*F (P-1))^2 ≤ (D*F (P-2))^3 at HH
  have hfull : (low/D)*(F (P-1))^2 ≤ (F (P-2))^3 := by
    apply (mul_le_mul_iff_right₀ (pow_pos hD 3)).mp
    calc
      _ = low*(D*F (P-1))^2 := by field_simp
      _ ≤ (D*F (P-2))^3 := HH
      _ = _ := by ring
  have hLow := firstMode_low_comparison 2 (C := 110592) (κ := 2*Real.exp 104000)
    (by norm_num) (by positivity) hMod.1.le hMod.2.2.1.le hCenter.1.le hRight.1
    hfull (by simpa only [Nat.reduceAdd,thetaScale] using hMod.2.2.2)
    hCenter.2.2.1 hRight.2.2.2
  change low/D ≤ (110592*(2*Real.exp 104000)^5)*G (P-4) at hLow
  have hM : signedTodaJet P (psiFirstMode (2*P-2)) t = D*G (P-4) := by
    rw [show 2*P-2=P-4+P+2 by omega]
    exact signedFirstModeHankel_eq_consecutive_integral (P := P) (n := P-4) (by omega) ht.1.le
  rw [hM]
  exact ((div_le_iff₀ hD).mp hLow).trans_eq (by ring)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_actual_criticalBase_integral_compare

#print axioms Nuttall.LimitTwo.eventually_actual_rightBase_integral_compare

#print axioms Nuttall.LimitTwo.signedMomentBlock_eq_paired_integrals
#print axioms Nuttall.LimitTwo.signedThetaHankel_eq_signedMomentBlock

#print axioms Nuttall.LimitTwo.eventually_actual_lowBase_integral_le_of_RR

#print axioms Nuttall.LimitTwo.eventually_actual_consecutiveBase_integral_compare
#print axioms Nuttall.LimitTwo.signedFirstModeHankel_eq_signedMomentBlock
#print axioms Nuttall.LimitTwo.signedFirstModeHankel_eq_consecutive_integral
#print axioms Nuttall.LimitTwo.eventually_actual_twoDeficit_Hankel_le_of_RR
