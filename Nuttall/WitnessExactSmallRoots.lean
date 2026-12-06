import Nuttall.FourierExactGridPhase
import Nuttall.FourierRoundedProduct

namespace Nuttall

/-- The first three stages require no approximation of pi. -/
def witnessExactSmallRoot (d : ℤ) (h : ℕ) : FourierGridPair :=
  if h=0 then ⟨d,0⟩ else if h=1 then ⟨-d,0⟩ else ⟨0,d⟩

theorem witnessExactSmallRoot_eq {d : ℤ} (hd : 0 < d) {h : ℕ} (hh : h ≤ 2) :
    (witnessExactSmallRoot d h).decode d = witnessDFTRoot (2^h) := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have H₂ : 2*(Real.pi:ℂ)*Complex.I/(2:ℂ) = Real.pi*Complex.I := by ring
  have H₄ : 2*(Real.pi:ℂ)*Complex.I/(4:ℂ) = (Real.pi:ℂ)/2*Complex.I := by ring
  have H : h=0 ∨ h=1 ∨ h=2 := by omega
  rcases H with rfl|rfl|rfl
  · rw [show (2^0:ℕ)=1 by decide,witnessDFTRoot,Nat.cast_one,div_one,Complex.exp_two_pi_mul_I]
    apply Complex.ext <;> simp [witnessExactSmallRoot,FourierGridPair.decode,hd']
  · rw [show (2^1:ℕ)=2 by decide,witnessDFTRoot,Nat.cast_ofNat,H₂,Complex.exp_pi_mul_I]
    apply Complex.ext <;> simp [witnessExactSmallRoot,FourierGridPair.decode,hd']
  · rw [show (2^2:ℕ)=4 by decide,witnessDFTRoot,Nat.cast_ofNat,H₄,Complex.exp_pi_div_two_mul_I]
    apply Complex.ext <;> simp [witnessExactSmallRoot,FourierGridPair.decode,hd']

#print axioms witnessExactSmallRoot_eq

end Nuttall
