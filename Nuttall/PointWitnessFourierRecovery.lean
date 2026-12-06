import Nuttall.PointWitnessFourierCoefficient
import Nuttall.FourierContinuousRecovery
import Nuttall.FourierPeriodizedContinuity
import Nuttall.FourierExactGridPhase
import Nuttall.WitnessFourierErrorConstants

namespace Nuttall

open Set Complex
open scoped Topology

private theorem continuous_witnessMoment_on_real (t L : ℝ) (s : ℕ) :
    Continuous (fun x : ℝ => witnessComplexMoment t L s (x:ℂ)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let U := Ioo (x-1) (x+1)
  have hU : U ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨by linarith,by linarith⟩
  have hmap : MapsTo (fun z : ℝ => (z:ℂ)) U (Icc (x-1) (x+1) ×ℂ uIcc 0 0) := by
    intro z hz
    change x-1 < z ∧ z < x+1 at hz
    exact ⟨⟨hz.1.le,hz.2.le⟩,by simp⟩
  have H := continuousOn_witnessComplexMoment_rect t L s (a:=x-1) (b:=x+1) (h:=0)
    (by norm_num)
  exact (H.comp Complex.continuous_ofReal.continuousOn hmap).continuousAt hU

/-- The actual periodized scaled theta moments form a continuous
function of the real sample coordinate. This follows from a uniform
exponential bound on the real axis, under the real parity identity. -/
theorem continuous_periodizedWitnessMoment
    (hpar : ∀ t : ℝ, phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ))
    {t L T : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hL : 0 ≤ L) (hL' : L ≤ 256)
    (hT : 0 < T) (s : ℕ) :
    Continuous (fun x : ℝ => ∑' n : ℤ, witnessComplexMoment t L s ((x+(n:ℝ)*T:ℝ):ℂ)) := by
  let f (x : ℝ) := witnessComplexMoment t L s (x:ℂ)
  let A := 228*Real.exp (L*(13/4+t))
  let C := 228*Real.exp (-60000+L*(t+1/4)+t)
  let D := A*Real.exp 4+C
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD₁ : A*Real.exp 4 ≤ D := le_add_of_nonneg_right hC
  have hD₂ : C ≤ D := le_add_of_nonneg_left (mul_nonneg hA (Real.exp_pos _).le)
  refine continuous_periodization_of_exp f (continuous_witnessMoment_on_real t L s) hT
    (hC.trans hD₂) ?_
  intro x
  by_cases hx : 4 ≤ |x|
  · have H := witness_complexMoment_vertical_le hpar ht ht' hL hL'
        (y:=0) (by norm_num) (x:=x) rfl hx s
    exact (by simpa [f,C] using H :
      ‖f x‖ ≤ C*Real.exp (-|x|)).trans
      (mul_le_mul_of_nonneg_right hD₂ (Real.exp_pos _).le)
  · have hcont : ‖f x‖ ≤ A := by
      by_cases hw : |t+x| ≤ 3
      · exact witness_complexMoment_compact_le hpar ht hL s
          (by simp) (by simpa [Complex.ofReal_re] using hw)
      · have H := witness_complexMoment_exterior_le hpar ht hL hL' s (z:=(x:ℂ))
          (by norm_num) (by simpa only [Complex.ofReal_re] using (lt_of_not_ge hw).le)
        refine H.trans ?_
        apply (mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))) (by positivity)).trans
        rw [mul_one]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
        nlinarith only [hL]
    refine hcont.trans ?_
    calc
      _ = A*1 := (mul_one A).symm
      _ ≤ A*Real.exp (4-|x|) := mul_le_mul_of_nonneg_left
        (Real.one_le_exp (by linarith only [lt_of_not_ge hx])) hA
      _ = (A*Real.exp 4)*Real.exp (-|x|) := by
        rw [sub_eq_add_neg,Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hD₁ (Real.exp_pos _).le

theorem norm_witnessFourierCoefficient_le_geometric
    (hpar : ∀ t : ℝ, phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ))
    {t L T : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hL : 0 ≤ L) (hL' : L ≤ 256)
    (htL : L*t ≤ 1) (hT : 0 < T) (s : ℕ) (k : ℤ) :
    ‖witnessFourierCoefficient t L T s k‖ ≤
      (6840*Real.exp (L*(13/4))/T)*(witnessQuarterRatio T)^k.natAbs := by
  refine (norm_witnessFourierCoefficient_le hpar ht ht' hL hL' htL hT s k).trans_eq ?_
  unfold witnessQuarterRatio
  have hNat : (k.natAbs:ℝ) = |(k:ℝ)| := by
    simpa only [Int.cast_abs,Int.cast_natCast] using
      congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs k)
  rw [← Real.exp_nat_mul,hNat]
  have H : -Real.pi * |(k:ℝ)| / (2*T) = |(k:ℝ)| * (-Real.pi/(2*T)) := by ring
  rw [H]
  ring

/-- The absolutely convergent Fourier series recovers the actual
periodization at every real argument, not only the sampling grid. -/
theorem hasSum_witnessFourier_on_real
    (hpar : ∀ t : ℝ, phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ))
    {t L T : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hL : 0 ≤ L) (hL' : L ≤ 256)
    (htL : L*t ≤ 1) (hT : 0 < T) (s : ℕ) (x : ℝ) :
    HasSum (fun k : ℤ => witnessFourierCoefficient t L T s k *
        fourierWitnessPhase (-(2*Real.pi*(k:ℝ)/T)) (x:ℂ))
      (∑' n : ℤ, witnessComplexMoment t L s ((x+(n:ℝ)*T:ℝ):ℂ)) := by
  let f (x : ℝ) := witnessComplexMoment t L s (x:ℂ)
  let g (x : ℝ) := ∑' n : ℤ, f (x+(n:ℝ)*T)
  let C := 6840*Real.exp (L*(13/4))/T
  let q := witnessQuarterRatio T
  have hq : 0 ≤ q := Real.exp_nonneg _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos)
    (by positivity))
  have hs : Summable (fun k : ℤ => q^k.natAbs) :=
    summable_of_sum_le (fun k => pow_nonneg hq k.natAbs)
      (fun S => finite_geometric_tail_int S hq hq' 0 (fun _ _ => Nat.zero_le _))
  have hS : Summable (witnessFourierCoefficient t L T s) :=
    (hs.mul_left C).of_norm_bounded
      (norm_witnessFourierCoefficient_le_geometric hpar ht ht' hL hL' htL hT s)
  exact hasSum_witnessPeriodicFourierSeries g hT
    (continuous_periodizedWitnessMoment hpar ht ht' hL hL' hT s)
    (periodic_periodization f T) hS x

/-- The same identity at the exact grid uses primitive-root powers. -/
theorem hasSum_witnessFourier_exact_grid
    (hpar : ∀ t : ℝ, phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ))
    {t L T : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hL : 0 ≤ L) (hL' : L ≤ 256)
    (htL : L*t ≤ 1) (hT : 0 < T) (s : ℕ) {N : ℕ} (hN : N ≠ 0) (j : ℕ) :
    HasSum (fun k : ℤ => witnessFourierCoefficient t L T s k * (witnessDFTRoot N ^ k)^j)
      (∑' n : ℤ, witnessComplexMoment t L s (((T*(j:ℝ)/(N:ℝ))+(n:ℝ)*T:ℝ):ℂ)) := by
  have H := hasSum_witnessFourier_on_real hpar ht ht' hL hL' htL hT s
    (T*(j:ℝ)/(N:ℝ))
  have heq : (fun k : ℤ => witnessFourierCoefficient t L T s k *
      fourierWitnessPhase (-(2*Real.pi*(k:ℝ)/T)) ((T*(j:ℝ)/(N:ℝ):ℝ):ℂ)) =
      (fun k : ℤ => witnessFourierCoefficient t L T s k * (witnessDFTRoot N ^ k)^j) := by
    funext k
    rw [witnessFourierPhase_at_exact_grid hT.ne' hN]
  rw [heq] at H
  exact H

#print axioms hasSum_witnessFourier_on_real
#print axioms hasSum_witnessFourier_exact_grid

end Nuttall
