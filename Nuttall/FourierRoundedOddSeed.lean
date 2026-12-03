import Nuttall.FourierRoundedProduct
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace Nuttall

private def packedOddIndex (N k : ℕ) : ℕ := min k (N-k)

private def packedOddSign (N k : ℕ) : ℤ := if k < N/2 then -1 else 1

private def packedOddActive (N k : ℕ) : Prop :=
  0 < packedOddIndex N k ∧ packedOddIndex N k < N/2 ∧ packedOddIndex N k % 2 = 1

private instance (N k : ℕ) : Decidable (packedOddActive N k) := by
  unfold packedOddActive
  infer_instance

/-- Exact conjugate pair seeds for the odd sine weights. Frequencies
zero, Nyquist, and the even frequencies do not contribute. -/
noncomputable def packedOddSeed (N k : ℕ) : ℂ :=
  if packedOddActive N k then
    ⟨0,(packedOddSign N k:ℝ)/(packedOddIndex N k:ℝ)⟩
  else 0

/-- Integer inputs from the signed floor division in the supplement.
The sign is applied after dividing, exactly as for odd_weights. -/
def packedOddSeedGrid (d : ℤ) (N k : ℕ) : FourierGridPair :=
  if packedOddActive N k then
    ⟨0,packedOddSign N k*(d/(packedOddIndex N k:ℤ))⟩
  else ⟨0,0⟩

private theorem abs_packedOddSign (N k : ℕ) : |(packedOddSign N k:ℝ)| = 1 := by
  unfold packedOddSign
  split <;> norm_num

theorem norm_packedOddSeed_le (N k : ℕ) : ‖packedOddSeed N k‖ ≤ 1 := by
  unfold packedOddSeed
  by_cases hk : packedOddActive N k
  · rw [if_pos hk]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |(0:ℝ)|+|(packedOddSign N k:ℝ)/(packedOddIndex N k:ℝ)| ≤ _
    have hi : (1:ℝ) ≤ (packedOddIndex N k:ℝ) := by exact_mod_cast hk.1
    rw [abs_zero,zero_add,abs_div,abs_packedOddSign,abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ (by linarith)).mpr (by simpa using hi)
  · simp [hk]

theorem norm_packedOddSeedGrid_sub_le {d : ℤ} (hd : 0 < d) (N k : ℕ) :
    ‖(packedOddSeedGrid d N k).decode d-packedOddSeed N k‖ ≤ 1/(d:ℝ) := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  unfold packedOddSeedGrid packedOddSeed
  by_cases hk : packedOddActive N k
  · rw [if_pos hk,if_pos hk]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    let m : ℤ := packedOddIndex N k
    let s : ℤ := packedOddSign N k
    have hm : 0 < m := by
      change 0 < (packedOddIndex N k:ℤ)
      exact_mod_cast hk.1
    have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
    have hmcast : (m:ℝ) = (packedOddIndex N k:ℝ) := by dsimp [m]; norm_cast
    have hsabs : |(s:ℝ)| = 1 := abs_packedOddSign N k
    have h₀ : 0 ≤ ((d%m:ℤ):ℝ) := by exact_mod_cast Int.emod_nonneg d hm.ne'
    have h₁ : ((d%m:ℤ):ℝ) < (m:ℝ) := by exact_mod_cast Int.emod_lt_of_pos d hm
    have h₂ : ((d/m:ℤ):ℝ)*(m:ℝ)+((d%m:ℤ):ℝ) = (d:ℝ) := by
      exact_mod_cast Int.ediv_mul_add_emod d m
    simp only [Complex.sub_re,Complex.sub_im,FourierGridPair.decode,Int.cast_zero,zero_div,
      sub_self,abs_zero,zero_add,Nat.cast_ofNat]
    rw [← hmcast]
    change |((s*(d/m):ℤ):ℝ)/(d:ℝ)-(s:ℝ)/(m:ℝ)| ≤ _
    have he : ((s*(d/m):ℤ):ℝ)/(d:ℝ)-(s:ℝ)/(m:ℝ) =
        -(s:ℝ)*(((d%m:ℤ):ℝ)/(m:ℝ))/(d:ℝ) := by
      push_cast
      field_simp [hdR.ne',hmR.ne']
      linear_combination (s:ℝ)*h₂
    rw [he,abs_div,abs_mul,abs_neg,hsabs,one_mul,
      abs_div,abs_of_pos hdR,abs_of_pos hmR,abs_of_nonneg h₀]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hmR).mpr (by simpa using h₁.le)) hdR.le
  · rw [if_neg hk,if_neg hk]
    have hzero : (FourierGridPair.mk 0 0).decode d = 0 := by
      apply Complex.ext <;> simp [FourierGridPair.decode]
    rw [hzero,sub_zero,norm_zero]
    positivity

#print axioms norm_packedOddSeed_le
#print axioms norm_packedOddSeedGrid_sub_le

end Nuttall
