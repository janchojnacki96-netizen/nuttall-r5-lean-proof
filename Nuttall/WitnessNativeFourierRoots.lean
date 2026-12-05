import Nuttall.WitnessTrigIntervalLight
import Nuttall.WitnessGridIntervalCheck
import Nuttall.FourierExactGridPhase

namespace Nuttall

open W5

/-- Use directed Taylor intervals to check independently proposed radix-two
roots against the exact transform convention. -/
def witnessFourierRootCheck (D d : ℤ) (n : ℕ) (I : QInterval)
    (a : FourierGridPair) : Bool :=
  let B := witnessTrigIntervalLight D n I
  witnessGridIntervalCheck d a.re 1 B.1 && witnessGridIntervalCheck d a.im 1 B.2

theorem norm_witnessFourierRootCheck {D d : ℤ} (hD : 0 < D) (hd : 0 < d)
    {n l : ℕ} (hn : 1 ≤ n) (hl : 3 ≤ l) {I : QInterval}
    (hI : I.ContainsReal (2*Real.pi/(2:ℝ)^l))
    (a : FourierGridPair) (H : witnessFourierRootCheck D d n I a = true) :
    ‖a.decode d - witnessDFTRoot (2^l)‖ ≤ 2/(d:ℝ) := by
  let x : ℝ := 2*Real.pi/(2:ℝ)^l
  have hp : (8:ℝ) ≤ (2:ℝ)^l := by
    calc
      (8:ℝ) = (2:ℝ)^3 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hl
  have hx : |x| ≤ 1 := by
    rw [abs_of_nonneg (by dsimp [x]; positivity)]
    exact (div_le_one (by positivity)).mpr (by linarith [Real.pi_lt_four])
  obtain ⟨hr, hi⟩ := witnessTrigIntervalLight_containsReal hD hn hI hx
  have hroot : witnessDFTRoot (2^l) = Complex.exp ((x:ℂ)*Complex.I) := by
    unfold witnessDFTRoot x
    push_cast
    ring
  apply norm_witnessGridIntervalCheck_root hd a _ _ H
  · have hre : (witnessDFTRoot (2^l)).re = Real.cos x := by
      rw [hroot, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
        Complex.ofReal_im, neg_zero, add_zero]
    rw [hre]
    exact hr
  · have him : (witnessDFTRoot (2^l)).im = Real.sin x := by
      rw [hroot, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
        Complex.ofReal_re, zero_add]
    rw [him]
    exact hi

#print axioms norm_witnessFourierRootCheck

end Nuttall
