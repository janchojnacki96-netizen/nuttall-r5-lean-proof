import Nuttall.WitnessTranscendentalTaylor
import Nuttall.WitnessFixedHorner
import Mathlib.Tactic.IntervalCases

namespace Nuttall

open W5
open scoped BigOperators

private def witnessCosSign (k : ℕ) : ℚ := if k%4=0 then 1 else if k%4=2 then -1 else 0
private def witnessSinSign (k : ℕ) : ℚ := if k%4=1 then 1 else if k%4=3 then -1 else 0

private theorem witness_complex_I_signs (k : ℕ) :
    (Complex.I^k).re = (witnessCosSign k:ℝ) ∧ (Complex.I^k).im = (witnessSinSign k:ℝ) := by
  rw [Complex.I_pow_eq_pow_mod]
  have hk : k%4 < 4 := Nat.mod_lt _ (by decide)
  have he : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases he with h|h|h|h <;>
    norm_num [witnessCosSign,witnessSinSign,h,Complex.I_sq,Complex.I_pow_three]

private def witnessTrigCoeffs (s : ℕ → ℚ) (n : ℕ) : List ℚ :=
  List.ofFn fun k : Fin n => s k.val/(k.val.factorial:ℚ)

private theorem witnessTrig_eval (n : ℕ) (x : ℝ) :
    (witnessExpPartial ((x:ℂ)*Complex.I) n).re =
      witnessFixedRealEval (witnessTrigCoeffs witnessCosSign n) x ∧
    (witnessExpPartial ((x:ℂ)*Complex.I) n).im =
      witnessFixedRealEval (witnessTrigCoeffs witnessSinSign n) x := by
  simp only [witnessExpPartial,Complex.re_sum,Complex.im_sum,witnessTrigCoeffs,
    witnessFixedRealEval_ofFn]
  constructor
  · rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ((witnessCosSign k/(k.factorial:ℚ):ℚ):ℝ)*x^k) n]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← Complex.ofReal_natCast,Complex.div_ofReal_re,mul_pow,← Complex.ofReal_pow,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      (witness_complex_I_signs k).1]
    push_cast <;> ring
  · rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ((witnessSinSign k/(k.factorial:ℚ):ℚ):ℝ)*x^k) n]
    apply Finset.sum_congr rfl
    intro k hk
    rw [← Complex.ofReal_natCast,Complex.div_ofReal_im,mul_pow,← Complex.ofReal_pow,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      (witness_complex_I_signs k).2]
    push_cast <;> ring

private def witnessTrigPadding (n : ℕ) : QInterval :=
  let e : ℚ := 2/(n.factorial:ℚ)
  ⟨-e,e⟩

private def witnessTrigOne (D : ℤ) (n : ℕ) (I : QInterval) (s : ℕ → ℚ) : QInterval :=
  ((witnessFixedHorner D (witnessFixedRound D I) (witnessTrigCoeffs s n)).asQInterval D).add
    (witnessTrigPadding n)

/-- Directed rational enclosures for the two starting root coordinates.
Their widths can be checked against a proposed integer grid input. -/
def witnessTrigIntervalLight (D : ℤ) (n : ℕ) (I : QInterval) : QInterval × QInterval :=
  (witnessTrigOne D n I witnessCosSign,witnessTrigOne D n I witnessSinSign)

private theorem witnessTrigOne_sound {D : ℤ} (hD : 0 < D) {n : ℕ} {I : QInterval}
    {x y : ℝ} (hx : I.ContainsReal x) (s : ℕ → ℚ)
    (hy : |y-witnessFixedRealEval (witnessTrigCoeffs s n) x| ≤ 2/(n.factorial:ℝ)) :
    (witnessTrigOne D n I s).ContainsReal y := by
  have H := witnessFixedHorner_containsReal D hD (witnessFixedRound_containsReal hD hx)
    (witnessTrigCoeffs s n)
  have hpad : (witnessTrigPadding n).ContainsReal
      (y-witnessFixedRealEval (witnessTrigCoeffs s n) x) := by
    simpa only [witnessTrigPadding,QInterval.ContainsReal,Rat.cast_neg,Rat.cast_div,
      Rat.cast_ofNat,Rat.cast_natCast] using abs_le.mp hy
  have H' := QInterval.add_containsReal H hpad
  change (witnessTrigOne D n I s).ContainsReal _ at H'
  rw [show witnessFixedRealEval (witnessTrigCoeffs s n) x+
      (y-witnessFixedRealEval (witnessTrigCoeffs s n) x)=y by ring] at H'
  exact H'

theorem witnessTrigIntervalLight_containsReal {D : ℤ} (hD : 0 < D) {n : ℕ} (hn : 1 ≤ n)
    {I : QInterval} {x : ℝ} (hx : I.ContainsReal x) (hsmall : |x| ≤ 1) :
    (witnessTrigIntervalLight D n I).1.ContainsReal (Real.cos x) ∧
    (witnessTrigIntervalLight D n I).2.ContainsReal (Real.sin x) := by
  obtain ⟨hre,him⟩ := witness_trig_partial_bounds hsmall hn
  obtain ⟨He,Hi⟩ := witnessTrig_eval n x
  rw [He] at hre
  rw [Hi] at him
  exact ⟨witnessTrigOne_sound hD hx _ hre,witnessTrigOne_sound hD hx _ him⟩

#print axioms witnessTrigIntervalLight_containsReal

end Nuttall
