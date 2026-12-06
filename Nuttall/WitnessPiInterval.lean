import Nuttall.WitnessMachinFixed
import W5.VerifiedIntervalRealSemantics

namespace Nuttall

open W5

/-- Rational enclosure for pi from the signed integer Machin series. -/
def witnessPiInterval (D : ℤ) (n : ℕ) : QInterval :=
  let center : ℚ := (witnessPiGrid D n:ℚ)/(D:ℚ)
  let padding : ℚ := (2:ℚ)^(3-4*(n:ℤ))+20*(n:ℚ)/(D:ℚ)
  ⟨center-padding,center+padding⟩

theorem witnessPiInterval_containsReal {D : ℤ} (hD : 0 < D) (n : ℕ) :
    (witnessPiInterval D n).ContainsReal Real.pi := by
  have H := abs_le.mp (abs_witnessPiGrid_error hD n)
  simp only [witnessPiInterval,QInterval.ContainsReal,Rat.cast_add,Rat.cast_sub,
    Rat.cast_div,Rat.cast_zpow,Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast,
    Rat.cast_ofNat]
  constructor <;> linarith only [H.1,H.2]

/-- Divide pi's endpoints by a positive integer to enclose a root angle. -/
def witnessRootAngleInterval (I : QInterval) (N : ℕ) : QInterval :=
  ⟨2*I.lo/(N:ℚ),2*I.hi/(N:ℚ)⟩

theorem witnessRootAngleInterval_containsReal {I : QInterval} (hx : I.ContainsReal Real.pi)
    {N : ℕ} (hN : 0 < N) :
    (witnessRootAngleInterval I N).ContainsReal (2*Real.pi/(N:ℝ)) := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  simp only [witnessRootAngleInterval,QInterval.ContainsReal,
    Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat]
  exact ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.1 (by norm_num)) hN'.le,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 (by norm_num)) hN'.le⟩

/-- Reverse endpoints when enclosing the reciprocal factor 2/π. -/
def witnessPiMultiplierInterval (I : QInterval) : QInterval :=
  ⟨2/I.hi,2/I.lo⟩

theorem witnessPiMultiplierInterval_containsReal {I : QInterval}
    (hlo : (0:ℚ) < I.lo) (hx : I.ContainsReal Real.pi) :
    (witnessPiMultiplierInterval I).ContainsReal (2/Real.pi) := by
  have hlo' : 0 < (I.lo:ℝ) := by exact_mod_cast hlo
  simp only [witnessPiMultiplierInterval,QInterval.ContainsReal,Rat.cast_div,Rat.cast_ofNat]
  exact ⟨div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hx.2,
    div_le_div_of_nonneg_left (by norm_num) hlo' hx.1⟩

#print axioms witnessPiInterval_containsReal
#print axioms witnessRootAngleInterval_containsReal
#print axioms witnessPiMultiplierInterval_containsReal

end Nuttall
