import Nuttall.ShiftCentralEntry
import Nuttall.ShiftOffCentral
import Nuttall.ShiftCorrectionNorm
import Mathlib.Algebra.Order.Field.GeomSum

/-! Entrywise alternative to the nuclear-norm estimate in (3.4).
The strong residual-index decay is retained and no unformalized
trace norm on real matrices is used. -/

namespace Nuttall.LimitTwo

open Matrix
open scoped BigOperators

/-- Sum of magnitudes of all entries of a real finite matrix. -/
noncomputable def shiftEntryMass {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, |A i j|

private theorem shiftEntryMass_geom (k : ℕ) {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    (∑ i : Fin k, Real.exp (-b/2*((i.rev).val:ℝ))) ≤ 4/b := by
  let z := Real.exp (-b/2)
  have hz : 0 ≤ z := Real.exp_nonneg _
  have hz₁ : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrec : z ≤ (1+b/2)⁻¹ := by
    unfold z
    rw [show -b/2 = -(b/2) by ring, Real.exp_neg]
    apply inv_anti₀ (by linarith)
    simpa only [add_comm] using Real.add_one_le_exp (b/2)
  have hf : (1+b/2)⁻¹ ≤ 1-b/4 := by
    rw [← one_div]
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hb₁)]
  have he : b/4 ≤ 1-z := by linarith [hrec.trans hf]
  calc
    _ = ∑ i : Fin k, z^(i.rev).val := by
      apply Finset.sum_congr rfl
      intro i _
      unfold z
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ = ∑ i : Fin k, z^i.val := Equiv.sum_comp Fin.revPerm (fun i : Fin k => z^i.val)
    _ = ∑ i ∈ Finset.range k, z^i := Fin.sum_univ_eq_sum_range (fun i => z^i) k
    _ ≤ 1/(1-z) := by
      apply (le_div_iff₀ (sub_pos.mpr hz₁)).mpr
      rw [geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg hz _)
    _ ≤ _ := by
      rw [show (4:ℝ)/b = 1/(b/4) by ring]
      exact one_div_le_one_div_of_le (by linarith) he

/-- The nontrivial perturbation in §3 has bounded total entry mass
with geometric decay in the residual gap. This estimate applies to
the genuine normalized shifted cores and works at the critical corner. -/
theorem shiftEntryMass_shiftCore_le {M k : ℕ} (hM : 0 < M) (hk : 2*(k-1) ≤ M)
    {b : ℝ} (hb : 0 < b) (hb₁ : b < 1) :
    shiftEntryMass (shiftCore M k b) ≤
      Real.exp (-b*((M-2*(k-1):ℕ):ℝ)/2) * (16/b^2) *
        (Real.exp (-b*Real.sqrt M/32) + 2/(shiftCosine b*b*Real.sqrt M)) := by
  let g : ℕ := M-2*(k-1)
  let A := Real.exp (-b*(g:ℝ)/2)
  let E (i : Fin k) := Real.exp (-b/2*((i.rev).val:ℝ))
  let Z := Real.exp (-b*Real.sqrt M/32) + 2/(shiftCosine b*b*Real.sqrt M)
  have hMp : 0 < (M:ℝ) := by exact_mod_cast hM
  have hCos : 0 < shiftCosine b := by
    unfold shiftCosine
    apply Real.sqrt_pos.mpr
    nlinarith [mul_pos (sub_pos.mpr hb₁) (show 0 < 1+b by linarith)]
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hA : 0 ≤ A := Real.exp_nonneg _
  have hE (i : Fin k) : 0 ≤ E i := Real.exp_nonneg _
  have hgeom : ∑ i : Fin k, E i ≤ 4/b := shiftEntryMass_geom k hb hb₁.le
  have hs (i j : Fin k) : |shiftCore M k b i j| ≤ (A*Z)*E i*E j := by
    let N := M-(i.val+j.val)
    let B := Real.exp (-b*(N:ℝ)/2)
    let T := |shiftReflectionPower M k b i j|
    have hi := i.isLt
    have hj := j.isLt
    have hN : N = g+(i.rev).val+(j.rev).val := by
      unfold N g
      rw [Fin.val_rev, Fin.val_rev]
      omega
    have hB : B = A*E i*E j := by
      unfold B A E
      rw [← Real.exp_add, ← Real.exp_add, hN]
      push_cast
      congr 1
      ring
    have hB₀ : 0 ≤ B := Real.exp_nonneg _
    have hB₁ : B ≤ 1 := Real.exp_le_one_iff.mpr (by
      apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (Nat.cast_nonneg N))
    have hT : B*T ≤ Z := by
      by_cases h : (M:ℝ)/2-i.val ≤ Real.sqrt M/16 ∧ (M:ℝ)/2-j.val ≤ Real.sqrt M/16
      · have ht := abs_shiftReflectionPower_entry_central hM hb hb₁ hk i j h.1 h.2
        calc
          _ ≤ 1*T := mul_le_mul_of_nonneg_right hB₁ (abs_nonneg _)
          _ ≤ _ := by unfold T Z; rw [one_mul]; exact ht.trans (le_add_of_nonneg_left (Real.exp_nonneg _))
      · have hN' : Real.sqrt M/16 ≤ (N:ℝ) := by
          unfold N
          rw [Nat.cast_sub (show i.val+j.val ≤ M by omega), Nat.cast_add]
          have hiM : (2:ℝ)*(i.val:ℝ) ≤ M := by exact_mod_cast (show 2*i.val ≤ M by omega)
          have hjM : (2:ℝ)*(j.val:ℝ) ≤ M := by exact_mod_cast (show 2*j.val ≤ M by omega)
          push_neg at h
          by_cases hI : (M:ℝ)/2-i.val ≤ Real.sqrt M/16
          · linarith [h hI]
          · linarith
        have hSmall : B ≤ Real.exp (-b*Real.sqrt M/32) := by
          unfold B
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_left hN' hb.le]
        have hTl : T ≤ 1 := abs_reflectionPower_entry_le_one (by omega) hb.le hb₁.le i j
        calc
          _ ≤ B := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hTl hB₀
          _ ≤ _ := hSmall.trans (le_add_of_nonneg_right (by positivity))
    rw [shiftCore_eq_scaled_reflectionPower hb.le hb₁ hk, abs_mul,
      abs_of_nonneg (pow_nonneg (shiftScale_pos hb.le hb₁).le _)]
    change shiftScale b^N*T ≤ _
    calc
      _ ≤ Real.exp (-b*(N:ℝ))*T := mul_le_mul_of_nonneg_right
        (shiftScale_pow_le_exp_neg hb.le hb₁.le _) (abs_nonneg _)
      _ = B*(B*T) := by unfold B; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ B*Z := mul_le_mul_of_nonneg_left hT hB₀
      _ = _ := by rw [hB]; ring
  unfold shiftEntryMass
  change _ ≤ A*(16/b^2)*Z
  calc
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, (A*Z)*E i*E j :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hs i j))
    _ = (A*Z)*(∑ i : Fin k, E i)^2 := by
      simp only [← Finset.mul_sum, mul_assoc, pow_two]
      rw [← Finset.sum_mul]
    _ ≤ (A*Z)*(4/b)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hE i) hgeom _)
        (mul_nonneg hA hZ)
    _ = _ := by ring

private theorem shiftEntryMass_transpose {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    shiftEntryMass A.transpose = shiftEntryMass A := by
  simp only [shiftEntryMass, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem shiftEntryMass_smul {k : ℕ} (x : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    shiftEntryMass (x • A) = |x| * shiftEntryMass A := by
  simp only [shiftEntryMass, Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

private theorem shiftEntryMass_add_le {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    shiftEntryMass (A+B) ≤ shiftEntryMass A+shiftEntryMass B := by
  unfold shiftEntryMass
  simp only [← Finset.sum_add_distrib, Matrix.add_apply]
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => abs_add_le _ _))

private theorem shiftEntryMass_sub_le {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    shiftEntryMass (A-B) ≤ shiftEntryMass A+shiftEntryMass B := by
  unfold shiftEntryMass
  simp only [← Finset.sum_add_distrib, Matrix.sub_apply]
  exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (A i j) (-(B i j))))

private theorem shiftEntryMass_mul_le_colsum {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ)
    (C : ℝ) (hA : ∀ j, (∑ i, |A i j|) ≤ C) :
    shiftEntryMass (A*B) ≤ C*shiftEntryMass B := by
  unfold shiftEntryMass
  calc
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin k, |A i l| * |B l j| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [Matrix.mul_apply, dotProduct, ← abs_mul]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin k, ∑ l : Fin k, |A i l| * (∑ j : Fin k, |B l j|) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
    _ = ∑ l : Fin k, (∑ i : Fin k, |A i l|)*(∑ j : Fin k, |B l j|) := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro l _
      exact mul_le_mul_of_nonneg_right (hA l) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Correction of the normalized core keeps precisely the factor in
§3: 1 + u/(M+1) times twice the Gaussian column-sum bound.
No extra factor depending on the matrix dimension is used. -/
theorem shiftEntryMass_correctedShiftCore_le {M k : ℕ} (hk : 2*(k-1) ≤ M)
    {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (hb₁ : b ≤ 1) :
    shiftEntryMass (correctedShiftCore M k u b) ≤
      (1+u/(M+1)*(1+Real.sqrt (Real.pi*((M:ℝ)+1)))) *
        shiftEntryMass (shiftCore M k b) := by
  let S := shiftCore M k b
  let V := shiftCorrectionMatrix M k b
  let C := (1+Real.sqrt (Real.pi*((M:ℝ)+1)))/2
  have hC (j : Fin k) : (∑ i, |V i j|) ≤ C := by
    have hK : k ≤ M+1 := by omega
    have H (i : Fin k) : 0 ≤ V i j := shiftCorrectionMatrix_entry_nonneg hK hb₁ i j
    simp_rw [abs_of_nonneg (H _)]
    exact shiftCorrection_colsum hk hb j
  have h₁ := shiftEntryMass_mul_le_colsum V S C hC
  have h₂ : shiftEntryMass (S*V.transpose) ≤ C*shiftEntryMass S := by
    rw [← shiftEntryMass_transpose (S*V.transpose), Matrix.transpose_mul, Matrix.transpose_transpose]
    simpa only [shiftEntryMass_transpose] using shiftEntryMass_mul_le_colsum V S.transpose C hC
  have hx : 0 ≤ u/(M+1:ℝ) := by positivity
  change shiftEntryMass (S - (u/(M+1:ℝ)) • (V*S+S*V.transpose)) ≤ _
  calc
    _ ≤ shiftEntryMass S + shiftEntryMass ((u/(M+1:ℝ)) • (V*S+S*V.transpose)) :=
      shiftEntryMass_sub_le _ _
    _ ≤ shiftEntryMass S + (u/(M+1:ℝ))*(C*shiftEntryMass S+C*shiftEntryMass S) := by
      rw [shiftEntryMass_smul, abs_of_nonneg hx]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((shiftEntryMass_add_le _ _).trans (add_le_add h₁ h₂)) hx)
    _ = _ := by unfold C; ring

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.shiftEntryMass_shiftCore_le

#print axioms Nuttall.LimitTwo.shiftEntryMass_correctedShiftCore_le
