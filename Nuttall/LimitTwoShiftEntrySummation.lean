import Nuttall.LimitTwoShiftLogdet
import Nuttall.ShiftEarlierSum

/-! Sum the actual earlier theta shifts without losing the residual
gap g. This is the quantitative entry-mass counterpart of the
operator-margin estimate, not a second proof of that margin. -/

namespace Nuttall.LimitTwo

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

/-- Finite earlier-mode estimate with a common spatial cutoff B.
All coefficients and the residual exponent are explicit. -/
theorem sum_earlier_corrected_entryMass_le {M k : ℕ} (hM : 0 < M) (hk : 2*(k-1) ≤ M)
    {u B : ℝ} (hu : 0 < u) (huB : u ≤ B) :
    let K := lastActiveTheta u
    let D := thetaKnot 2/B
    let g := M-2*(k-1)
    let C := 32*Real.sqrt (2*B)*Real.exp B/(D^3*Real.sqrt M)
    let P := (16/D^2)*Real.exp (-D*Real.sqrt M/32)
    let F := 1+u/(M+1)*(1+Real.sqrt (Real.pi*((M:ℝ)+1)))
    (∑ n ∈ Finset.Ico 2 K, (Real.sqrt (n:ℝ))⁻¹ *
      shiftEntryMass (correctedShiftCore M k u (thetaKnot n/u))) ≤
        F*Real.exp (-D*(g:ℝ)/2)*(4*C+2*Real.exp B*P) := by
  intro K D g C P F
  let G := Real.exp (-D*(g:ℝ)/2)
  let q := Real.sqrt (2*B)*Real.exp B
  have hB := hu.trans_le huB
  have hD : 0 < D := div_pos thetaKnot_two_pos hB
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hC : 0 ≤ C := by unfold C; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  have hG : 0 ≤ G := Real.exp_nonneg _
  have hq : 0 < q := by unfold q; positivity
  have hK : (K:ℝ) ≤ Real.exp (2*u) := (lastActiveTheta_lt_exp u).le
  have hbound (n : ℕ) (hn : n ∈ Finset.Ico 2 K) :
      (Real.sqrt (n:ℝ))⁻¹ *
        shiftEntryMass (correctedShiftCore M k u (thetaKnot n/u)) ≤
      (F*G)*(C*(1/Real.sqrt ((n:ℝ)*((K:ℝ)-n))) + P*(1/Real.sqrt (n:ℝ))) := by
    obtain ⟨hn₂, hnK⟩ := Finset.mem_Ico.mp hn
    let d := thetaKnot n/u
    have hd : D ≤ d := thetaKnot_two_div_le hu huB hn₂
    have hd₀ := hD.trans_le hd
    have hd₁ : d < 1 := (activeTheta_shiftFraction hu (by
      rw [activeThetaIndices_eq_Icc]
      exact Finset.mem_Icc.mpr ⟨by omega, hnK.le⟩)).2
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hgap' : 0 < (K:ℝ)-n := sub_pos.2 (by exact_mod_cast hnK)
    have hgap := shiftKnot_gap_lower hu huB (show 0 < n by omega) hnK.le hK
    have hv : Real.sqrt ((K:ℝ)-n)/q ≤ Real.sqrt (1-d) := by
      have hh := Real.sqrt_le_sqrt hgap
      rw [Real.sqrt_div hgap'.le, Real.sqrt_mul (by positivity),
        show Real.exp (2*B) = (Real.exp B)^2 by rw [← Real.exp_nat_mul]; norm_num,
        Real.sqrt_sq (Real.exp_nonneg _)] at hh
      exact hh
    have hv' : Real.sqrt ((K:ℝ)-n) ≤ Real.sqrt (1-d)*q := (div_le_iff₀ hq).mp hv
    have hcos : Real.sqrt (1-d) ≤ shiftCosine d := by
      unfold shiftCosine
      apply Real.sqrt_le_sqrt
      nlinarith [mul_nonneg hd₀.le (sub_nonneg.mpr hd₁.le)]
    have hv'' : Real.sqrt ((K:ℝ)-n) ≤ shiftCosine d*q :=
      hv'.trans (mul_le_mul_of_nonneg_right hcos hq.le)
    have hcos₀ : 0 < shiftCosine d := (Real.sqrt_pos.mpr (sub_pos.mpr hd₁)).trans_le hcos
    have hg : Real.exp (-d*(g:ℝ)/2) ≤ G := by
      unfold G
      exact Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg g)])
    have hx : (16:ℝ)/d^2 * Real.exp (-d*Real.sqrt M/32) ≤ P := by
      have hh := pow_le_pow_left₀ hD.le hd 2
      have he : Real.exp (-d*Real.sqrt M/32) ≤ Real.exp (-D*Real.sqrt M/32) :=
        Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg (M:ℝ))])
      unfold P
      exact mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hh) he
        (Real.exp_nonneg _) (by positivity)
    have hy : (16:ℝ)/d^2 * (2/(shiftCosine d*d*Real.sqrt M)) ≤ C/Real.sqrt ((K:ℝ)-n) := by
      have hden : D^3*Real.sqrt M*Real.sqrt ((K:ℝ)-n) ≤
          d^3*Real.sqrt M*(shiftCosine d*q) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD.le hd 3) (by positivity))
          hv'' (by positivity) (by positivity)
      rw [show (16:ℝ)/d^2 * (2/(shiftCosine d*d*Real.sqrt M)) =
        32/(d^3*shiftCosine d*Real.sqrt M) by field_simp; ring]
      rw [show C = 32*q/(D^3*Real.sqrt M) by unfold C q; ring]
      rw [div_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [hden]
    have hmass : shiftEntryMass (shiftCore M k d) ≤ G*(P+C/Real.sqrt ((K:ℝ)-n)) := by
      refine (shiftEntryMass_shiftCore_le hM hk hd₀ hd₁).trans ?_
      calc
        _ = Real.exp (-d*(g:ℝ)/2) *
            ((16/d^2)*Real.exp (-d*Real.sqrt M/32) +
              (16/d^2)*(2/(shiftCosine d*d*Real.sqrt M))) := by ring
        _ ≤ _ := mul_le_mul hg (add_le_add hx hy) (by positivity) hG
    have hcorr := shiftEntryMass_correctedShiftCore_le hk hu.le hd₀.le hd₁.le
    change shiftEntryMass (correctedShiftCore M k u d) ≤ F*shiftEntryMass (shiftCore M k d) at hcorr
    calc
      _ ≤ (Real.sqrt (n:ℝ))⁻¹ * (F*(G*(P+C/Real.sqrt ((K:ℝ)-n)))) :=
        mul_le_mul_of_nonneg_left (hcorr.trans (mul_le_mul_of_nonneg_left hmass hF)) (by positivity)
      _ = _ := by
        rw [Real.sqrt_mul hn'.le]
        ring
  have hw : (∑ n ∈ Finset.Ico 2 K, 1/Real.sqrt ((n:ℝ)*((K:ℝ)-n))) ≤ 4 := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)).trans
      (sum_cross_inv_sqrt_le_four K)
    intro n hn
    obtain ⟨hn₂, hnK⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_Ico.mpr ⟨by omega, hnK⟩
  have hn := sum_earlier_inv_sqrt_le ((show ((K-1:ℕ):ℝ) ≤ K by exact_mod_cast Nat.sub_le K 1).trans
    (hK.trans (Real.exp_le_exp.mpr (by linarith : 2*u ≤ 2*B))))
  change _ ≤ F*G*(4*C+2*Real.exp B*P)
  calc
    _ ≤ _ := Finset.sum_le_sum hbound
    _ ≤ _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hF hG)
      rw [show 4*C = C*4 by ring, show 2*Real.exp B*P = P*(2*Real.exp B) by ring]
      exact add_le_add (mul_le_mul_of_nonneg_left hw hC) (mul_le_mul_of_nonneg_left hn hP)

private theorem shiftEntryMass_shiftCore_le_outer {M k : ℕ} (hk : 2*(k-1) ≤ M)
    {b : ℝ} (hb : 0 < b) (hb₁ : b < 1) :
    shiftEntryMass (shiftCore M k b) ≤
      Real.exp (-b*((M-2*(k-1):ℕ):ℝ)/2) * (16/b^2) := by
  let g : ℕ := M-2*(k-1)
  let A := Real.exp (-b*(g:ℝ)/2)
  let E (i : Fin k) := Real.exp (-b/2*((i.rev).val:ℝ))
  have h (i j : Fin k) : |shiftCore M k b i j| ≤ A*E i*E j := by
    have hi := i.isLt
    have hj := j.isLt
    let N := M-(i.val+j.val)
    have hN : N = g+(i.rev).val+(j.rev).val := by
      unfold N g; rw [Fin.val_rev, Fin.val_rev]; omega
    have hs := (shiftScale_pos hb.le hb₁).le
    rw [shiftCore_eq_scaled_reflectionPower hb.le hb₁ hk, abs_mul,
      abs_of_nonneg (pow_nonneg hs _)]
    change shiftScale b^N*|shiftReflectionPower M k b i j| ≤ _
    calc
      _ ≤ shiftScale b^N := mul_le_of_le_one_right (pow_nonneg hs _)
        (abs_reflectionPower_entry_le_one (by omega) hb.le hb₁.le i j)
      _ ≤ Real.exp (-b*(N:ℝ)) := shiftScale_pow_le_exp_neg hb.le hb₁.le _
      _ ≤ Real.exp (-b*(N:ℝ)/2) := by
        apply Real.exp_le_exp.mpr
        linarith [mul_nonneg hb.le (Nat.cast_nonneg N)]
      _ = _ := by
        unfold A E
        rw [← Real.exp_add, ← Real.exp_add, hN]
        push_cast
        congr 1
        ring
  change _ ≤ A*(16/b^2)
  unfold shiftEntryMass
  calc
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, A*E i*E j :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h i j))
    _ = A*(∑ i : Fin k, E i)^2 := by
      simp only [← Finset.mul_sum, mul_assoc, pow_two]
      rw [← Finset.sum_mul]
    _ ≤ A*(4/b)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _)
        (shiftEntryMass_geom k hb hb₁.le) 2) (Real.exp_nonneg _)
    _ = _ := by ring

/-- The last positive shift stays bounded away from zero. The universal
one-half lower bound suffices for residual-gap summability. -/
theorem lastActiveTheta_shift_ge_half {u : ℝ} (hu : 0 < u) (hK : 2 ≤ lastActiveTheta u) :
    1/2 ≤ thetaKnot (lastActiveTheta u)/u := by
  let K := lastActiveTheta u
  have hlast : u ≤ thetaKnot (K+1) := by
    by_contra! h
    have H := mem_activeThetaIndices.mpr ⟨show 0 < K+1 by omega, h⟩
    rw [activeThetaIndices_eq_Icc] at H
    exact (not_le_of_gt (Nat.lt_succ_self _)) (Finset.mem_Icc.mp H).2
  have hK' : (2:ℝ) ≤ K := by unfold K; exact_mod_cast hK
  have hlog : Real.log ((K+1:ℕ):ℝ) ≤ 2*Real.log (K:ℝ) := by
    have H : Real.log ((K:ℝ)^2) = 2*Real.log (K:ℝ) := by
      simpa only [Nat.cast_ofNat] using Real.log_pow (K:ℝ) 2
    rw [← H]
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith
  apply (le_div_iff₀ hu).mpr
  change (1/2:ℝ)*u ≤ thetaKnot K
  unfold thetaKnot at hlast ⊢
  linarith

theorem last_corrected_entryMass_le {M k : ℕ} (hk : 2*(k-1) ≤ M)
    {u : ℝ} (hu : 0 < u) (hK : 2 ≤ lastActiveTheta u) :
    let K := lastActiveTheta u
    let g := M-2*(k-1)
    let F := 1+u/(M+1)*(1+Real.sqrt (Real.pi*((M:ℝ)+1)))
    (Real.sqrt (K:ℝ))⁻¹ * shiftEntryMass (correctedShiftCore M k u (thetaKnot K/u)) ≤
      F*(64*Real.exp (-(g:ℝ)/4)/Real.sqrt (K:ℝ)) := by
  intro K g F
  let d := thetaKnot K/u
  have hKp : 0 < (K:ℝ) := by unfold K; exact_mod_cast (show 0 < lastActiveTheta u by omega)
  have hd := lastActiveTheta_shift_ge_half hu hK
  change (1/2:ℝ) ≤ d at hd
  have hd₀ := (by norm_num : (0:ℝ) < 1/2).trans_le hd
  have hKm : K ∈ activeThetaIndices u := by
    rw [activeThetaIndices_eq_Icc]
    exact Finset.mem_Icc.mpr ⟨by unfold K; omega, le_rfl⟩
  have hd₁ := (activeTheta_shiftFraction hu hKm).2
  have H := shiftEntryMass_shiftCore_le_outer hk hd₀ hd₁
  have hE : Real.exp (-d*(g:ℝ)/2) ≤ Real.exp (-(g:ℝ)/4) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg g)]
  have hD : 16/d^2 ≤ (64:ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hd 2
    nlinarith only [H]
  have hS : shiftEntryMass (shiftCore M k d) ≤ 64*Real.exp (-(g:ℝ)/4) := by
    refine H.trans ((mul_le_mul hE hD (by positivity) (Real.exp_nonneg _)).trans_eq (by ring))
  have hF : 0 ≤ F := by unfold F; positivity
  have hA := shiftEntryMass_correctedShiftCore_le hk hu.le hd₀.le hd₁.le
  change _ ≤ F*shiftEntryMass (shiftCore M k d) at hA
  calc
    _ ≤ (Real.sqrt (K:ℝ))⁻¹*(F*(64*Real.exp (-(g:ℝ)/4))) :=
      mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_left hS hF)) (by positivity)
    _ = _ := by ring

private theorem shiftEntryMass_finsetSum_le {ι : Type*} {k : ℕ} (s : Finset ι)
    (A : ι → Matrix (Fin k) (Fin k) ℝ) :
    shiftEntryMass (∑ i ∈ s, A i) ≤ ∑ i ∈ s, shiftEntryMass (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shiftEntryMass]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (shiftEntryMass_add_le _ _).trans (add_le_add le_rfl ih)

/-- The actual comparison error is now controlled at every non-knot
value and every prefix with nonnegative residual gap. No uniformity
in B beyond the explicit finite bound is assumed here. -/
theorem summedCorrectedShift_entryMass_le {M k : ℕ} (hM : 0 < M) (hk : 2*(k-1) ≤ M)
    {u B : ℝ} (hu : 0 < u) (huB : u ≤ B) :
    let K := lastActiveTheta u
    let D := thetaKnot 2/B
    let g := M-2*(k-1)
    let C := 32*Real.sqrt (2*B)*Real.exp B/(D^3*Real.sqrt M)
    let P := (16/D^2)*Real.exp (-D*Real.sqrt M/32)
    let F := 1+u/(M+1)*(1+Real.sqrt (Real.pi*((M:ℝ)+1)))
    shiftEntryMass (summedCorrectedShiftCore M k u-correctedShiftCore M k u 0) ≤
      if 2 ≤ K then
        F*(64*Real.exp (-(g:ℝ)/4)/Real.sqrt (K:ℝ) + Real.exp (-D*(g:ℝ)/2)*(4*C+2*Real.exp B*P))
      else 0 := by
  intro K D g C P F
  let A (n : ℕ) := (Real.sqrt (n:ℝ))⁻¹ • correctedShiftCore M k u (thetaKnot n/u)
  have h₁ : A 1 = correctedShiftCore M k u 0 := by simp [A, thetaKnot]
  have hK : 1 ≤ K := lastActiveTheta_pos hu
  change shiftEntryMass ((∑ n ∈ activeThetaIndices u, A n)-correctedShiftCore M k u 0) ≤ _
  rw [activeThetaIndices_eq_Icc, ← h₁]
  change shiftEntryMass ((∑ n ∈ Finset.Icc 1 K, A n)-A 1) ≤ _
  by_cases hK₂ : 2 ≤ K
  · rw [if_pos hK₂]
    have hset : Finset.Icc 1 K = insert 1 (insert K (Finset.Ico 2 K)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hset, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
    rw [show A 1+(A K+∑ n ∈ Finset.Ico 2 K, A n)-A 1 =
      A K+∑ n ∈ Finset.Ico 2 K, A n by abel]
    refine (shiftEntryMass_add_le _ _).trans ?_
    have hlast := last_corrected_entryMass_le hk hu hK₂
    have hg := sum_earlier_corrected_entryMass_le hM hk hu huB
    change (Real.sqrt (K:ℝ))⁻¹ * shiftEntryMass (correctedShiftCore M k u (thetaKnot K/u)) ≤
      F*(64*Real.exp (-(g:ℝ)/4)/Real.sqrt (K:ℝ)) at hlast
    change (∑ n ∈ Finset.Ico 2 K, (Real.sqrt (n:ℝ))⁻¹ *
      shiftEntryMass (correctedShiftCore M k u (thetaKnot n/u))) ≤
        F*Real.exp (-D*(g:ℝ)/2)*(4*C+2*Real.exp B*P) at hg
    have Hlast : shiftEntryMass (A K) ≤ F*(64*Real.exp (-(g:ℝ)/4)/Real.sqrt (K:ℝ)) := by
      simpa only [A, shiftEntryMass_smul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] using hlast
    exact (add_le_add Hlast ((shiftEntryMass_finsetSum_le _ _).trans
      (by unfold A; simpa only [shiftEntryMass_smul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        using hg))).trans_eq (by ring)
  · rw [if_neg hK₂, show K = 1 by omega]
    simp [shiftEntryMass]

/-- The genuine prefix log comparison with the complete finite
entry-mass envelope substituted. The usual operator margin at the
two endpoints is the only separate matrix-norm hypothesis here. -/
theorem shiftedWeightWronskian_log_abs_le_shiftEnvelope {L k : ℕ} (hL : k ≤ L)
    (hM : 0 < L+k-2) {u B : ℝ} (hu : 0 < u) (huB : u ≤ B)
    (huK : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n) {ρ : ℝ} (hρ : ρ < 1)
    (h₀ : ‖correctedShiftCore (L+k-2) k u 0 - shiftSignMatrix k‖ ≤ ρ)
    (h₁ : ‖summedCorrectedShiftCore (L+k-2) k u - shiftSignMatrix k‖ ≤ ρ) :
    let M := L+k-2
    let K := lastActiveTheta u
    let D := thetaKnot 2/B
    let g := M-2*(k-1)
    let C := 32*Real.sqrt (2*B)*Real.exp B/(D^3*Real.sqrt M)
    let P := (16/D^2)*Real.exp (-D*Real.sqrt M/32)
    let F := 1+u/(M+1)*(1+Real.sqrt (Real.pi*((M:ℝ)+1)))
    |Real.log (shiftedMomentWronskian L k u)-Real.log (modelTailWeightWronskian L k u)| ≤
      (1-ρ)⁻¹ * (if 2 ≤ K then
        F*(64*Real.exp (-(g:ℝ)/4)/Real.sqrt (K:ℝ) + Real.exp (-D*(g:ℝ)/2)*(4*C+2*Real.exp B*P))
      else 0) := by
  intro M K D g C P F
  have H := shiftedWeightWronskian_log_abs_le_of_margin hL hu huK hρ h₀ h₁
  exact H.trans (mul_le_mul_of_nonneg_left
    (summedCorrectedShift_entryMass_le hM (by omega) hu huB)
    (inv_nonneg.mpr (sub_nonneg.mpr hρ.le)))

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.sum_earlier_corrected_entryMass_le

#print axioms Nuttall.LimitTwo.last_corrected_entryMass_le

#print axioms Nuttall.LimitTwo.summedCorrectedShift_entryMass_le

#print axioms Nuttall.LimitTwo.shiftedWeightWronskian_log_abs_le_shiftEnvelope
