import Nuttall.PointWitnessNegativeJetShifted
import Nuttall.WitnessNegativePolynomialArray
import Nuttall.WitnessNegativePolynomialMap
import Nuttall.WitnessExpIntervalPrepared
import Nuttall.WitnessNativeThetaFiniteState

namespace Nuttall

open W5 Polynomial
open scoped BigOperators Polynomial

private def signedJetCoefficients (k : ℕ) : List ℚ :=
  List.ofFn (fun j : Fin (k+3) => (((witnessNegJetCoefficients k)[j.val]?.getD 0 : ℤ) : ℚ))

private theorem signedJetCoefficients_eval (k : ℕ) (u : ℝ) :
    witnessFixedRealEval (signedJetCoefficients k) u =
      ((witnessNegJetPolynomial k).map (Int.castRingHom ℝ)).eval u := by
  rw [signedJetCoefficients, witnessFixedRealEval_ofFn, eval_map,
    witnessNegJetPolynomial_eval₂]
  simp only [Rat.cast_intCast]
  exact Fin.sum_univ_eq_sum_range
    (fun j => (((witnessNegJetCoefficients k)[j]?.getD 0 : ℤ) : ℝ) * u^j) (k+3)

private noncomputable def signedJetTerm (k n : ℕ) (X : ℝ) : ℝ :=
  ((witnessNegJetPolynomial k).map (Int.castRingHom ℝ)).eval ((n:ℝ)^2*X) *
    Real.exp (-X)^(n^2)

private theorem signedJetTerm_eq (k n : ℕ) (t : ℝ) :
    (-1:ℝ)^k * auxiliaryWeightedSummand (phiJetPolynomial k) n t =
      Real.exp t * signedJetTerm k n (Real.pi*Real.exp (4*t)) := by
  let X := Real.pi*Real.exp (4*t)
  let x := (n:ℝ)^2*X
  have hx : auxiliaryCoordinate n t = x := by dsimp [auxiliaryCoordinate,x,X]; ring
  have haux : auxiliarySummand n t = Real.exp t*x*Real.exp (-x) := by
    unfold auxiliarySummand
    have hn : -(n:ℝ)^2*Real.pi*Real.exp (4*t) = -x := by
      dsimp [x,X]
      ring
    rw [hn,show (5:ℝ)*t = t+4*t by ring,Real.exp_add]
    dsimp [x,X]
    ring
  have he : Real.exp (-X)^(n^2) = Real.exp (-x) := by
    rw [← Real.exp_nat_mul, Nat.cast_pow]
    congr 1
    dsimp [x]
    ring
  have hsign : (-1:ℝ)^k * (-1:ℝ)^k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  change _ = Real.exp t * signedJetTerm k n X
  rw [auxiliaryWeightedSummand,haux,hx,signedJetTerm,show (n:ℝ)^2*X = x from rfl,he,
    map_witnessNegJetPolynomial]
  simp only [phiJetPolynomial,eval_mul,eval_C,eval_X,eval_sub]
  calc
    _ = ((-1:ℝ)^k*(-1:ℝ)^k) * (Real.exp t*(1/2*x*
        ((auxiliaryDerivativePolynomial (k+1)).eval x -
          (auxiliaryDerivativePolynomial k).eval x))*Real.exp (-x)) := by ring
    _ = _ := by rw [hsign,one_mul]; ring

/-- Fixed-point replay for a signed derivative at a general theta
coordinate. The separate common factor exp(t) is applied after summing. -/
def witnessShiftedSignedJetTerm (D : ℤ) (xI q : FixedIntInterval) (k j : ℕ) : FixedIntInterval :=
  let x := witnessScaleInt xI ((j+1)^2)
  let poly := witnessFixedHorner D x (signedJetCoefficients k)
  poly.mul D (witnessThetaPowerState D q j).1

private theorem witnessShiftedSignedJetTerm_containsReal (D : ℤ) (hD : 0 < D)
    {xI q : FixedIntInterval} {X : ℝ} (hx : (xI.asQInterval D).ContainsReal X)
    (hq : (q.asQInterval D).ContainsReal (Real.exp (-X))) (k j : ℕ) :
    ((witnessShiftedSignedJetTerm D xI q k j).asQInterval D).ContainsReal
      (signedJetTerm k (j+1) X) := by
  have hx' := witnessScaleInt_containsReal D hx ((j+1)^2)
  rw [Nat.cast_pow] at hx'
  have hp := witnessFixedHorner_containsReal D hD hx' (signedJetCoefficients k)
  rw [signedJetCoefficients_eval] at hp
  exact FixedIntInterval.mul_containsReal D hD _ _ _ _ hp
    (witnessThetaPowerState_containsReal D hD hq j).1

def witnessShiftedSignedJetPartial (D : ℤ) (xI q : FixedIntInterval) (k : ℕ) :
    ℕ → FixedIntInterval
  | 0 => ⟨0,0⟩
  | N+1 => (witnessShiftedSignedJetPartial D xI q k N).add
      (witnessShiftedSignedJetTerm D xI q k N)

private theorem witnessShiftedSignedJetPartial_containsReal (D : ℤ) (hD : 0 < D)
    {xI q : FixedIntInterval} {X : ℝ} (hx : (xI.asQInterval D).ContainsReal X)
    (hq : (q.asQInterval D).ContainsReal (Real.exp (-X))) (k N : ℕ) :
    ((witnessShiftedSignedJetPartial D xI q k N).asQInterval D).ContainsReal
      (∑ j ∈ Finset.range N, signedJetTerm k (j+1) X) := by
  induction N with
  | zero => simp [witnessShiftedSignedJetPartial, FixedIntInterval.asQInterval, QInterval.ContainsReal]
  | succ N ih =>
    rw [witnessShiftedSignedJetPartial,FixedIntInterval.asQInterval_add,Finset.sum_range_succ]
    exact QInterval.add_containsReal ih (witnessShiftedSignedJetTerm_containsReal D hD hx hq k N)

/-- Share the pre-rounded coefficients and the successive Gaussian
powers across all summands of one derivative. -/
def witnessShiftedSignedJetPrepared (D : ℤ) (x q : FixedIntInterval)
    (cs : List FixedIntInterval) : ℕ → FixedIntInterval × (FixedIntInterval × FixedIntInterval)
  | 0 => (⟨0,0⟩, witnessThetaPowerState D q 0)
  | N+1 =>
      let (S,v,w) := witnessShiftedSignedJetPrepared D x q cs N
      let u := witnessScaleInt x ((N+1)^2)
      let p := witnessFixedHornerPrepared D u cs
      (S.add (p.mul D v), v.mul D w, w.mul D (q.mul D q))

private theorem witnessShiftedSignedJetPrepared_eq (D : ℤ) (x q : FixedIntInterval)
    (k N : ℕ) :
    witnessShiftedSignedJetPrepared D x q ((signedJetCoefficients k).map
      (witnessPrepareTaylorCoefficient D)) N =
      (witnessShiftedSignedJetPartial D x q k N, witnessThetaPowerState D q N) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [witnessShiftedSignedJetPrepared,ih]
    simp only [witnessFixedHornerPrepared_eq]
    rfl

/-- The retained series scaled as a Hankel input and enclosed by directed
arithmetic. The first `N-1` positive theta indices are replayed. -/
def witnessShiftedSignedJetInterval (D : ℤ) (xI q eI : FixedIntInterval) (k N : ℕ) : QInterval :=
  let v : ℚ := 1/(256:ℚ)^(k+1)
  (⟨v,v⟩ : QInterval).mul
    ((eI.asQInterval D).mul
      ((witnessShiftedSignedJetPrepared D xI q
        ((signedJetCoefficients k).map (witnessPrepareTaylorCoefficient D)) (N-1)).1.asQInterval D))

theorem witnessShiftedSignedJetInterval_containsReal (D : ℤ) (hD : 0 < D)
    {xI q eI : FixedIntInterval} {t : ℝ}
    (hx : (xI.asQInterval D).ContainsReal (Real.pi*Real.exp (4*t)))
    (hq : (q.asQInterval D).ContainsReal (Real.exp (-(Real.pi*Real.exp (4*t)))))
    (he : (eI.asQInterval D).ContainsReal (Real.exp t)) (k N : ℕ) (hN : 1 ≤ N) :
    (witnessShiftedSignedJetInterval D xI q eI k N).ContainsReal
      ((-1:ℝ)^k * (∑ n ∈ Finset.range N,
        auxiliaryWeightedSummand (phiJetPolynomial k) n t / (256:ℝ)^(k+1))) := by
  let v : ℚ := 1/(256:ℚ)^(k+1)
  have hv : (⟨v,v⟩ : QInterval).ContainsReal (1/(256:ℝ)^(k+1)) := by
    simp [v, QInterval.ContainsReal]
  have H := QInterval.mul_containsReal hv
    (QInterval.mul_containsReal he (witnessShiftedSignedJetPartial_containsReal D hD hx hq k (N-1)))
  rw [witnessShiftedSignedJetInterval, witnessShiftedSignedJetPrepared_eq]
  convert H using 1
  have hz : auxiliaryWeightedSummand (phiJetPolynomial k) 0 t = 0 := by
    simp [auxiliaryWeightedSummand,auxiliarySummand]
  conv_lhs => rw [show N = (N-1)+1 by omega,Finset.sum_range_succ']
  simp only [hz,zero_div,add_zero,← Finset.sum_div]
  rw [← mul_div_assoc,Finset.mul_sum]
  simp_rw [signedJetTerm_eq]
  rw [← Finset.mul_sum]
  ring

#print axioms witnessShiftedSignedJetInterval_containsReal

end Nuttall
