import Nuttall.LimitTwoMellinNeighborSum
import Nuttall.LimitTwoActualDifferentialTail

/-! The exact finite near-mode set, the termwise differential
decomposition, and finite domination of positive integrated modes. -/
namespace Nuttall.LimitTwo

open Complex Filter Set MeasureTheory
open scoped BigOperators Topology

private theorem abs_mellin_coordinate_is_mask (a n : ℕ) (t : ℝ) :
    |mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t| =
      |Real.log ((Real.pi*Real.exp (4*t)*(n:ℝ)^2)/((a:ℝ)*(2/Real.pi)))| := by
  unfold mellinModePhaseCoordinate
  congr 2
  ring

/-- There is a finite set containing all and only the true positive
near indices at a physical time. Its exact membership records the
same strict mask as the transformed mode. -/
theorem exists_mellinNearModeIndexFinset {a : ℕ} (ha : 0<a) (t δ : ℝ) :
    ∃ S : Finset ℕ, ∀ n : ℕ, n∈S ↔
      0<n ∧ |mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t|<δ := by
  let X (n : ℕ) := mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t
  have haR : 0<(a:ℝ) := by exact_mod_cast ha
  let B := Real.exp δ*((a:ℝ)*(2/Real.pi))/(Real.pi*Real.exp (4*t))
  obtain ⟨N,hN⟩ := exists_nat_gt B
  classical
  refine ⟨(Finset.range N).filter (fun n => 0<n ∧ |X n|<δ),?_⟩
  intro n
  rw [Finset.mem_filter,Finset.mem_range]
  refine ⟨And.right,?_⟩
  intro H
  refine ⟨?_,H⟩
  have hn : 0<(n:ℝ) := by exact_mod_cast H.1
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast (show 1≤n from H.1)
  have hN₂ : (n:ℝ)≤(n:ℝ)^2 := by nlinarith only [hn₁,sq_nonneg ((n:ℝ)-1)]
  have hX : 0<((n:ℝ)^2*Real.pi*Real.exp (4*t))/((a:ℝ)*(2/Real.pi)) :=
    by positivity [Real.pi_pos]
  have H₀ : X n<δ := (le_abs_self _).trans_lt H.2
  have H₁ := Real.exp_lt_exp.mpr H₀
  change Real.exp (Real.log (((n:ℝ)^2*Real.pi*Real.exp (4*t))/((a:ℝ)*(2/Real.pi))))<Real.exp δ at H₁
  rw [Real.exp_log hX] at H₁
  have H₂ := (div_lt_iff₀ (show 0<(a:ℝ)*(2/Real.pi) by positivity [Real.pi_pos])).mp H₁
  have H₃ : (n:ℝ)^2<B := by
    unfold B
    exact (lt_div_iff₀ (show 0<Real.pi*Real.exp (4*t) by positivity [Real.pi_pos])).mpr (by
      simpa only [mul_assoc] using H₂)
  exact_mod_cast hN₂.trans_lt (H₃.trans hN)

theorem summable_iteratedDeriv_phiSummand (h : ℕ) (t : ℝ) :
    Summable (fun n => iteratedDeriv h (W5.phiSummand n) t) := by
  simpa only [iteratedDeriv_phiSummand_eq_auxiliary] using
    auxiliaryWeightedSummand_summable (phiJetPolynomial h) t

theorem tsum_iteratedDeriv_phiSummand (h : ℕ) (t : ℝ) :
    (∑' n, iteratedDeriv h (W5.phiSummand n) t)=iteratedDeriv h (psi 0) t := by
  simp_rw [iteratedDeriv_phiSummand_eq_auxiliary]
  exact (iteratedDeriv_phi_eq_tsum h t).symm

private theorem iteratedDeriv_phiSummand_zero_eq (h : ℕ) (t : ℝ) :
    iteratedDeriv h (W5.phiSummand 0) t=0 := by
  rw [show W5.phiSummand 0=(fun _ : ℝ => (0:ℝ)) from funext (fun t => W5.phiSummand_zero t)]
  simp [iteratedDeriv_const]

/-- Exactly split the derivative series at the actual near mask.
The n=0 term is zero even when the derivative order itself is zero. -/
theorem finite_near_add_far_eq_derivative {a h : ℕ} {t δ : ℝ} {S : Finset ℕ}
    (hS : ∀ n : ℕ, n∈S ↔
      0<n ∧ |mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t|<δ) :
    (∑ n∈S, iteratedDeriv h (W5.phiSummand n) t)+
      (∑' n, farThetaDerivativeSigned a h t δ n)=iteratedDeriv h (psi 0) t := by
  classical
  let f (n : ℕ) := iteratedDeriv h (W5.phiSummand n) t
  let g (n : ℕ) := if n∈S then f n else 0
  have hG : Summable g := summable_of_ne_finset_zero (s:=S) (fun n hn => by simp [g,hn])
  have hF : Summable f := summable_iteratedDeriv_phiSummand h t
  have E (n : ℕ) : farThetaDerivativeSigned a h t δ n=f n-g n := by
    have hX := abs_mellin_coordinate_is_mask a n t
    change (if 0<n ∧ δ≤|Real.log ((Real.pi*Real.exp (4*t)*(n:ℝ)^2)/
      ((a:ℝ)*(2/Real.pi)))| then iteratedDeriv h (W5.phiSummand n) t else 0)=f n-g n
    by_cases hn : 0<n
    · by_cases hnS : n∈S
      · have H := ((hS n).mp hnS).2
        rw [hX] at H
        simp [g,hn,hnS,not_le_of_gt H]
      · have H : δ≤|mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t| := by
          exact le_of_not_gt (fun h => hnS ((hS n).mpr ⟨hn,h⟩))
        rw [hX] at H
        simp [g,hn,hnS,H,f]
    · have hn0 : n=0 := by omega
      have hnS : n∉S := fun h => hn ((hS n).mp h).1
      have Hf : f n=0 := by rw [hn0]; exact iteratedDeriv_phiSummand_zero_eq h t
      simp [g,hn,hnS,Hf]
  simp_rw [E]
  rw [hF.tsum_sub hG,tsum_eq_sum (s:=S) (f:=g) (fun n hn => by simp [g,hn])]
  have H : (∑ n∈S, g n)=∑ n∈S, f n := by
    exact Finset.sum_congr rfl fun n hn => if_pos hn
  rw [H,tsum_iteratedDeriv_phiSummand]
  abel

private theorem continuous_tailIterate_mode {n : ℕ} (hn : 0<n) (k : ℕ) :
    Continuous (tailIterate (W5.phiSummand n) k) := by
  let σ : ℝ := -1
  have hσ : σ<0 := by norm_num [σ]
  let Z := (n:ℝ)^2*Real.pi
  have hZ : 0<Z := by unfold Z; positivity [Real.pi_pos,show 0<(n:ℝ) by exact_mod_cast hn]
  let A := mellinIntegratedModeFactor Z k
  have HC : Continuous (mellinLineTimeIntegral σ A 0) := by
    have HD : Differentiable ℝ (mellinLineTimeIntegral σ A 0) := by
      intro t
      exact (mellinLineTimeIntegral_hasDerivAt_succ
      (continuous_mellinIntegratedModeFactor_on_line hσ hZ k)
      (mellinIntegratedModeFactor_vertical_pow_integrable hσ hZ k 0)
        (mellinIntegratedModeFactor_vertical_pow_integrable hσ hZ k 1) t).differentiableAt
    exact HD.continuous
  have E : (fun t => (mellinLineTimeIntegral σ A 0 t).re)=tailIterate (W5.phiSummand n) k := by
    funext t
    rw [mellinLineTimeIntegral_phiSummand_tailIterate hn hσ,Complex.ofReal_re]
  rw [← E]
  exact Complex.continuous_re.comp HC

/-- Any finite collection of positive integrated modes is dominated
by the whole positive integrated theta. The proof only interchanges
a finite sum with each integral. -/
theorem finite_tailIterate_mode_sum_nonneg_le_psi (k : ℕ) {S : Finset ℕ}
    (hS : ∀ n∈S, 0<n) (t : ℝ) (ht : 0≤t) :
    (∀ n∈S, 0≤tailIterate (W5.phiSummand n) k t) ∧
      (∑ n∈S, tailIterate (W5.phiSummand n) k t)≤psi k t := by
  induction k generalizing t with
  | zero =>
    refine ⟨fun n _ => W5.phiSummand_nonneg_of_nonneg n t ht,?_⟩
    change (∑ n∈S,W5.phiSummand n t)≤W5.Phi t
    rw [W5.Phi_eq_tsum_phiSummand]
    exact (W5.phiSummand_summable t).sum_le_tsum S (fun n _ => W5.phiSummand_nonneg_of_nonneg n t ht)
  | succ k ih =>
    have hInt (n : ℕ) (hn : n∈S) : IntegrableOn (tailIterate (W5.phiSummand n) k) (Ici t) := by
      apply (psi_integrableOn k t).mono' (continuous_tailIterate_mode (hS n hn) k).aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
      have HU := ih u (ht.trans hu)
      rw [Real.norm_eq_abs,abs_of_nonneg (HU.1 n hn)]
      exact (Finset.single_le_sum HU.1 hn).trans HU.2
    refine ⟨?_,?_⟩
    · intro n hn
      change 0≤∫ u in Ici t, tailIterate (W5.phiSummand n) k u
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
      exact (ih u (ht.trans hu)).1 n hn
    · change (∑ n∈S, ∫ u in Ici t, tailIterate (W5.phiSummand n) k u)≤∫ u in Ici t, psi k u
      rw [← integral_finsetSum S hInt]
      have H : IntegrableOn (fun u => ∑ n∈S,tailIterate (W5.phiSummand n) k u) (Ici t) :=
        by
          change Integrable (fun u => ∑ n∈S,tailIterate (W5.phiSummand n) k u) (volume.restrict (Ici t))
          convert integrable_finsetSum' S hInt using 1
          funext u
          rw [Finset.sum_apply]
      apply integral_mono_ae H (psi_integrableOn k t)
      filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
      exact (ih u (ht.trans hu)).2

/-- Each whole coefficient contribution of the actual critical family. -/
noncomputable def criticalModeCoefficientTerm (q a : ℕ) (t : ℝ) (l : ℕ) : ℝ :=
  if l≤a then thetaDifferentialCoefficient q t l*iteratedDeriv (a-l) (psi 0) t
  else thetaIntegratedCoefficient q a t (l-a)*psi (l-a) t

theorem criticalFamily_eq_criticalModeCoefficientTerms {q a r : ℕ} {t : ℝ}
    (hRR : reverseSignRegular (psi (2*q)) r) (hr : q<r) (ht : 0<t) :
    criticalFamily (2*q) q a t =
      ∑ l∈Finset.range (q+1), criticalModeCoefficientTerm q a t l := by
  rw [criticalFamily_eq_actual_differential_and_integrated hRR hr ht,Finset.sum_range_succ']
  have H₀ : criticalModeCoefficientTerm q a t 0=iteratedDeriv a (psi 0) t := by
    simp [criticalModeCoefficientTerm]
  rw [H₀,← Fin.sum_univ_eq_sum_range]
  conv_rhs => rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  let l := j.val+1
  by_cases hl : l≤a
  · simp [criticalModeCoefficientTerm,l] at hl ⊢
    rw [if_pos hl,if_pos hl]
  · change (if l≤a then _ else _) = criticalModeCoefficientTerm q a t l
    rw [if_neg hl,criticalModeCoefficientTerm,if_neg hl]
    have hAl : a+(l-a)=l := by omega
    have hk : 0<l-a := by omega
    have hlq : l≤q := j.isLt
    have H := thetaIntegratedCoefficient_apply (q:=q) (a:=a) (k:=l-a) (t:=t) hk
      (hAl.symm ▸ hlq)
    have HJ : (⟨a+(l-a)-1,by omega⟩:Fin q)=j := by
      apply Fin.ext
      simp [hAl,l]
    rw [HJ,hAl] at H
    exact H.symm

private theorem finite_sum_split_three (F : ℕ → ℝ) {q a B : ℕ}
    (hBa : B≤a) (haq : a≤q) :
    (∑ l∈Finset.range (q+1), F l) =
      (∑ l∈Finset.range (B+1), F l)+
      (∑ v∈Finset.Icc 1 (a-B), F (B+v))+
      (∑ k∈Finset.Icc 1 (q-a), F (a+k)) := by
  classical
  have H (u v : ℕ) (huv : u≤v) :
      (∑ l∈Finset.range (v+1), F l) =
        (∑ l∈Finset.range (u+1), F l)+(∑ k∈Finset.Icc 1 (v-u), F (u+k)) := by
    let S := Finset.range (v+1)
    have H₁ : S.filter (fun l => l≤u)=Finset.range (u+1) := by
      ext j; simp [S]; omega
    have H₂ : S.filter (fun l => ¬l≤u)=(Finset.Icc 1 (v-u)).image (fun k => u+k) := by
      ext j
      simp only [S,Finset.mem_filter,Finset.mem_range,Finset.mem_image,Finset.mem_Icc]
      constructor
      · rintro ⟨hj,hju⟩
        exact ⟨j-u,⟨by omega,by omega⟩,by omega⟩
      · rintro ⟨k,⟨hk,hkv⟩,rfl⟩
        exact ⟨by omega,by omega⟩
    have HH := Finset.sum_filter_add_sum_filter_not S (fun l => l≤u) F
    rw [H₁,H₂,Finset.sum_image (fun j _ k _ H => Nat.add_left_cancel H)] at HH
    exact HH.symm
  rw [H a q haq,H B a hBa]

/-- Exact finite physical near sum plus a remainder majorized by the
already checked absolute integrated/high terms and signed far modes.
The near terms keep the full symbol; high and integrated partial
near sums are bounded independently by the same global majorants. -/
theorem abs_criticalFamily_sub_finite_near_le {q a B r : ℕ} {t δ : ℝ} {S : Finset ℕ}
    (hRR : reverseSignRegular (psi (2*q)) r) (hr : q<r) (ht : 0<t)
    (hBa : B≤a) (haq : a≤q)
    (hS : ∀ n : ℕ, n∈S ↔ 0<n ∧ |mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t|<δ) :
    |criticalFamily (2*q) q a t -
      (∑ n∈S, maskedNearThetaMode (Finset.range (q+1)) q a n t δ)| ≤
      |∑ l∈Finset.range (B+1), thetaDifferentialCoefficient q t l*
        (∑' n, farThetaDerivativeSigned a (a-l) t δ n)|+
        2*thetaDifferentialTailAbs q a B t+2*thetaIntegratedCorrectionAbs q a t := by
  classical
  let F (l : ℕ) := criticalModeCoefficientTerm q a t l
  let G (l : ℕ) := ∑ n∈S, frozenThetaModeTerm q a l n t
  let Far (l : ℕ) := thetaDifferentialCoefficient q t l*
    (∑' n, farThetaDerivativeSigned a (a-l) t δ n)
  let L := Finset.range (B+1)
  let H := Finset.Icc 1 (a-B)
  let I := Finset.Icc 1 (q-a)
  have hSN : ∀ n∈S, 0<n := fun n hn => ((hS n).mp hn).1
  have HSum : (∑ n∈S, maskedNearThetaMode (Finset.range (q+1)) q a n t δ) =
      ∑ l∈Finset.range (q+1), G l := by
    unfold G
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    have HS := (hS n).mp hn
    unfold maskedNearThetaMode
    rw [if_pos ⟨HS.1,(abs_mellin_coordinate_is_mask a n t ▸ HS.2)⟩]
  rw [criticalFamily_eq_criticalModeCoefficientTerms hRR hr ht,HSum]
  change |(∑ l∈Finset.range (q+1), F l)-(∑ l∈Finset.range (q+1), G l)|≤_
  rw [finite_sum_split_three F hBa haq,finite_sum_split_three G hBa haq]
  have E : (∑ l∈L, F l)-(∑ l∈L,G l)=∑ l∈L,Far l := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    have hla : l≤a := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans hBa
    unfold F G Far
    rw [criticalModeCoefficientTerm,if_pos hla]
    simp_rw [frozenThetaModeTerm,if_pos hla,← Finset.mul_sum]
    have J := finite_near_add_far_eq_derivative (h:=a-l) hS
    rw [← J]
    ring
  have HFabs (v : ℕ) (hv : v∈H) : |F (B+v)-G (B+v)|≤
      2*(|thetaDifferentialCoefficient q t (B+v)| *
        (∑' n, |iteratedDeriv (a-(B+v)) (W5.phiSummand n) t|)) := by
    let c := thetaDifferentialCoefficient q t (B+v)
    let f (n : ℕ) := iteratedDeriv (a-(B+v)) (W5.phiSummand n) t
    have hl : B+v≤a := by have J := (Finset.mem_Icc.mp hv).2; omega
    have hs := (summable_iteratedDeriv_phiSummand (a-(B+v)) t).abs
    change Summable (fun n => |f n|) at hs
    have H₁ : |F (B+v)|≤|c| * (∑' n, |f n|) := by
      unfold F
      rw [criticalModeCoefficientTerm,if_pos hl,abs_mul,← tsum_iteratedDeriv_phiSummand]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [Real.norm_eq_abs] using (norm_tsum_le_tsum_norm (f:=f)
          (by simpa only [Real.norm_eq_abs] using hs)))
        (abs_nonneg _)
    have H₂ : |G (B+v)|≤|c| * (∑' n, |f n|) := by
      unfold G
      simp_rw [frozenThetaModeTerm,if_pos hl,← Finset.mul_sum]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (hs.sum_le_tsum S (fun _ _ => abs_nonneg _))) (abs_nonneg _)
    have HT : |F (B+v)-G (B+v)|≤|F (B+v)|+|G (B+v)| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (F (B+v)) (-G (B+v))
    change _≤2*(|c| * (∑' n,|f n|))
    exact HT.trans (by linarith only [H₁,H₂])
  have HGabs (k : ℕ) (hk : k∈I) : |F (a+k)-G (a+k)|≤
      2*|thetaIntegratedCoefficient q a t k*psi k t| := by
    have hk₀ : 0<k := Nat.succ_le_iff.mp (Finset.mem_Icc.mp hk).1
    have hL : ¬a+k≤a := by omega
    have HI := finite_tailIterate_mode_sum_nonneg_le_psi k hSN t ht.le
    have HH : 0≤∑ n∈S, tailIterate (W5.phiSummand n) k t := Finset.sum_nonneg HI.1
    have H₁ : F (a+k)=thetaIntegratedCoefficient q a t k*psi k t := by
      unfold F criticalModeCoefficientTerm
      rw [if_neg hL,Nat.add_sub_cancel_left]
    have H₂ : |G (a+k)|≤|thetaIntegratedCoefficient q a t k*psi k t| := by
      unfold G
      simp_rw [frozenThetaModeTerm,if_neg hL,Nat.add_sub_cancel_left,← Finset.mul_sum]
      rw [abs_mul,abs_mul,abs_of_nonneg HH,abs_of_nonneg (HH.trans HI.2)]
      exact mul_le_mul_of_nonneg_left HI.2 (abs_nonneg _)
    rw [← H₁] at H₂ ⊢
    have HT : |F (a+k)-G (a+k)|≤|F (a+k)|+|G (a+k)| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (F (a+k)) (-G (a+k))
    exact HT.trans (by linarith only [H₂])
  have Hhigh : |(∑ v∈H, F (B+v))-(∑ v∈H,G (B+v))|≤2*thetaDifferentialTailAbs q a B t := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum HFabs).trans_eq (Finset.mul_sum ..).symm)
  have Hinteg : |(∑ k∈I, F (a+k))-(∑ k∈I,G (a+k))|≤2*thetaIntegratedCorrectionAbs q a t := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum HGabs).trans_eq (Finset.mul_sum ..).symm)
  change |(∑ l∈L,F l)+(∑ v∈H,F (B+v))+(∑ k∈I,F (a+k)) -
    ((∑ l∈L,G l)+(∑ v∈H,G (B+v))+(∑ k∈I,G (a+k)))| ≤
    |∑ l∈L,Far l|+2*thetaDifferentialTailAbs q a B t+2*thetaIntegratedCorrectionAbs q a t
  rw [add_sub_add_comm,add_sub_add_comm,E]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add_right Hhigh _)) Hinteg)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.exists_mellinNearModeIndexFinset
#print axioms Nuttall.LimitTwo.finite_near_add_far_eq_derivative
#print axioms Nuttall.LimitTwo.finite_tailIterate_mode_sum_nonneg_le_psi

#print axioms Nuttall.LimitTwo.abs_criticalFamily_sub_finite_near_le
