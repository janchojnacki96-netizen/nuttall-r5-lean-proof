import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nuttall

private theorem general_pow_exp_decay_from {X B d : ℝ} (m : ℕ) (hB : 0 < B)
    (hX : B ≤ X) (hd : (m:ℝ)/B ≤ d) :
    (X/B)^m * Real.exp (-d*X) ≤ Real.exp (-d*B) := by
  have hz : X/B ≤ Real.exp ((X-B)/B) := by
    have he := Real.add_one_le_exp ((X-B)/B)
    have heq : (X-B)/B+1 = X/B := by
      field_simp [hB.ne']
      ring
    rwa [heq] at he
  have hp := pow_le_pow_left₀ (div_nonneg (hB.le.trans hX) hB.le) hz m
  rw [← Real.exp_nat_mul] at hp
  calc
    _ ≤ Real.exp ((m:ℝ)*((X-B)/B)) * Real.exp (-d*X) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = Real.exp ((m:ℝ)*((X-B)/B) + -d*X) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hX)
      linarith only [h, show (m:ℝ)*((X-B)/B) = (m:ℝ)/B*(X-B) by ring]

/-- A scalar majorant for the general-rank tail, after the per-matrix
estimate has reduced the nth summand to 27 X n⁴ exp(-n² X/12). -/
noncomputable def phiGeneralTailEnvelope (X : ℝ) (k : ℕ) : ℝ :=
  (27*144*16) * (((k:ℝ)+2)/2)^4 *
    ((X/144) * Real.exp (-(((k:ℝ)+2)^2/12)*X))

private def generalTailDecayExponent (k : ℕ) : ℕ := 12*(k+2)^2

private noncomputable def generalTailDecayMajorant (k : ℕ) : ℝ :=
  (27*144*16) * (((k:ℝ)+2)/2)^4 * (3/8:ℝ)^(generalTailDecayExponent k)

private theorem generalTailEnvelope_le_majorant {X : ℝ} (hX : 144 ≤ X) (k : ℕ) :
    phiGeneralTailEnvelope X k ≤ generalTailDecayMajorant k := by
  have he : Real.exp (-1) ≤ (3:ℝ)/8 := by
    rw [Real.exp_neg]
    exact inv_le_iff_one_le_mul₀ (Real.exp_pos _)
      |>.2 (by linarith only [Real.exp_one_gt_d9])
  have hm := general_pow_exp_decay_from (X := X) (B := 144) (d := ((k:ℝ)+2)^2/12) 1
    (by norm_num) hX (by
      norm_num
      nlinarith only [sq_nonneg (k:ℝ), Nat.cast_nonneg (α := ℝ) k])
  rw [pow_one] at hm
  have he' : Real.exp (-(((k:ℝ)+2)^2/12)*144) ≤
      (3/8:ℝ)^(generalTailDecayExponent k) := by
    rw [show -(((k:ℝ)+2)^2/12)*144 = (generalTailDecayExponent k:ℝ)*(-1) by
      unfold generalTailDecayExponent
      push_cast
      ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he _
  exact mul_le_mul_of_nonneg_left (hm.trans he') (by positivity)

theorem phiTail_gaussian_log_margin {q : ℝ} (hq : 4 ≤ q) :
    q/12 < (q-q⁻¹)/2 - Real.log (10*q/9) := by
  have hq0 : 0 < q := by linarith only [hq]
  have hsmall : Real.log (40/9:ℝ) < 3/2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2) 6
    norm_num [Finset.sum_range_succ] at h
    linarith only [h]
  have hl := Real.log_le_sub_one_of_pos (show 0 < q/4 by positivity)
  have he : Real.log (10*q/9) = Real.log (40/9:ℝ) + Real.log (q/4) := by
    rw [show 10*q/9 = (40/9)*(q/4) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hinv : q⁻¹ ≤ (4:ℝ)⁻¹ := inv_anti₀ (by norm_num) hq
  rw [he]
  linarith only [hq, hsmall, hl, hinv]

/-- The unweighted Gaussian coefficient bound damps the entire tail
when the theta coordinate exceeds the rank. -/
theorem phiTail_gaussian_decay {q X : ℝ} (hq : 4 ≤ q) {p : ℕ} (hX : (p:ℝ) ≤ X) :
    3*(10*q/9)^(p-1)*Real.exp (-((q-q⁻¹)/2)*X) ≤
      3*Real.exp (-(q/12)*X) := by
  have hb : 0 < 10*q/9 := by linarith only [hq]
  have hl : 0 ≤ Real.log (10*q/9) := Real.log_nonneg (by linarith only [hq])
  have hp : ((p-1:ℕ):ℝ) ≤ X := (by exact_mod_cast Nat.sub_le p 1 : ((p-1:ℕ):ℝ) ≤ p).trans hX
  have hn : 0 ≤ X := (Nat.cast_nonneg p).trans hX
  rw [← Real.exp_log hb, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ X * Real.log (10*q/9) + -((q-q⁻¹)/2)*X :=
      add_le_add (mul_le_mul_of_nonneg_right hp hl) le_rfl
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (phiTail_gaussian_log_margin hq).le hn
      nlinarith only [hh]

theorem phiGeneralTailEnvelope_eq (X : ℝ) (k : ℕ) :
    phiGeneralTailEnvelope X k = 27*X*((k:ℝ)+2)^4*Real.exp (-((k:ℝ)+2)^2*X/12) := by
  unfold phiGeneralTailEnvelope
  rw [show -(((k:ℝ)+2)^2/12)*X = -((k:ℝ)+2)^2*X/12 by ring]
  ring

private theorem generalTailMajorant_step (k : ℕ) :
    generalTailDecayMajorant (k+1) ≤ generalTailDecayMajorant k/2 := by
  have hpow : (((k+1:ℕ):ℝ)+2)/2 ≤ (((k:ℝ)+2)/2) * (3/2) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (((k+1:ℕ):ℝ)+2)/2) hpow 4
  have he : generalTailDecayExponent (k+1) = generalTailDecayExponent k + 12*(2*k+5) := by
    unfold generalTailDecayExponent
    ring
  have hdecay : (3/8:ℝ)^(12*(2*k+5)) ≤ (3/8:ℝ)^60 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  unfold generalTailDecayMajorant
  rw [he, pow_add]
  calc
    _ ≤ (27*144*16) * ((((k:ℝ)+2)/2)*(3/2))^4 *
        ((3/8:ℝ)^(generalTailDecayExponent k)*(3/8:ℝ)^60) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity))
        (mul_le_mul_of_nonneg_left hdecay (by positivity)) (by positivity) (by positivity)
    _ = generalTailDecayMajorant k * ((3/2:ℝ)^4*(3/8:ℝ)^60) := by
      unfold generalTailDecayMajorant
      rw [mul_pow]
      ring
    _ ≤ _ := by
      unfold generalTailDecayMajorant
      simpa only [div_eq_mul_inv, one_div, one_mul] using
        (mul_le_mul_of_nonneg_left (by norm_num : (3/2:ℝ)^4*(3/8:ℝ)^60 ≤ 1/2)
          (by positivity : 0 ≤ (27*144*16)*(((k:ℝ)+2)/2)^4*(3/8:ℝ)^(generalTailDecayExponent k)))

theorem phiGeneralTailEnvelope_summable_le {X : ℝ} (hX : 144 ≤ X) :
    Summable (phiGeneralTailEnvelope X) ∧
      ∑' k, phiGeneralTailEnvelope X k < 1 := by
  have hgeom (k : ℕ) : generalTailDecayMajorant k ≤ generalTailDecayMajorant 0 * (1/2:ℝ)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ generalTailDecayMajorant k/2 := generalTailMajorant_step k
        _ ≤ _ := by
          rw [pow_succ]
          exact (div_le_div_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have hbase : ‖(1/2:ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
  have hsum := (summable_geometric_of_norm_lt_one hbase).mul_left (generalTailDecayMajorant 0)
  have hcompare (k : ℕ) := (generalTailEnvelope_le_majorant hX k).trans (hgeom k)
  have hs := hsum.of_nonneg_of_le
    (fun k => show 0 ≤ phiGeneralTailEnvelope X k by unfold phiGeneralTailEnvelope; positivity)
    hcompare
  refine ⟨hs, (hs.tsum_le_tsum hcompare hsum).trans_lt ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hbase]
  norm_num [generalTailDecayMajorant, generalTailDecayExponent]

#print axioms phiTail_gaussian_log_margin
#print axioms phiTail_gaussian_decay
#print axioms phiGeneralTailEnvelope_summable_le

end Nuttall
