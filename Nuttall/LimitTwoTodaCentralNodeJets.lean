import Nuttall.LimitTwoTodaCentralNodeCurvature

/-! Ordinary derivatives of the genuine gamma-integrated node density.
All formulae are polynomial/positive-part expressions, so joint
continuity and the moving lower faces do not require dividing by the density. -/
namespace Nuttall.LimitTwo
open MeasureTheory Set Filter
open scoped BigOperators

private theorem continuous_subsetGamma_zero {p : ℕ} (I : Finset (Fin p)) (n : ℕ) :
    Continuous (fun u : Fin p → ℝ => subsetGamma 0 I u n) := by
  induction I using Finset.induction_on generalizing n with
  | empty => simpa only [subsetGamma,Finset.prod_empty] using
      (continuous_const : Continuous (fun _ : Fin p → ℝ => polyGammaIntegral 0 (1 : Polynomial ℝ) n))
  | @insert i I hi ih =>
    simp only [subsetGamma_insert le_rfl I hi]
    exact (ih (n+1)).sub ((continuous_apply i).mul (ih n))

attribute [local fun_prop] continuous_subsetGamma_zero

private noncomputable def gamma0 {p : ℕ} (n : ℕ) (s : Fin p → ℝ) (t : ℝ) : ℝ :=
  normalizedGammaFactor (fun i => s i-t) n
private noncomputable def gamma1 {p : ℕ} (n : ℕ) (s : Fin p → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin p, subsetGamma 0 (Finset.univ.erase i) (fun j => s j-t) n)/((n+p).factorial:ℝ)
private noncomputable def gamma2 {p : ℕ} (n : ℕ) (s : Fin p → ℝ) (t : ℝ) : ℝ :=
  (∑ i : Fin p, ∑ j ∈ Finset.univ.erase i,
    subsetGamma 0 ((Finset.univ.erase i).erase j) (fun j => s j-t) n)/((n+p).factorial:ℝ)

private theorem gamma0_deriv {p : ℕ} (n : ℕ) (s : Fin p → ℝ) (t : ℝ) :
    HasDerivAt (gamma0 n s) (gamma1 n s t) t := by
  have H := ((subsetGamma_shift_hasDerivAt le_rfl Finset.univ s n (-t)).comp t
    ((hasDerivAt_id t).neg)).div_const ((n+p).factorial:ℝ)
  unfold gamma0 gamma1 normalizedGammaFactor
  simpa only [Function.comp_def, id_eq, sub_eq_add_neg, neg_mul_neg, mul_one] using H

private theorem gamma1_deriv {p : ℕ} (n : ℕ) (s : Fin p → ℝ) (t : ℝ) :
    HasDerivAt (gamma1 n s) (gamma2 n s t) t := by
  have H (i : Fin p) :
      HasDerivAt (fun x => subsetGamma 0 (Finset.univ.erase i) (fun j => s j-x) n)
      (∑ j ∈ Finset.univ.erase i,
        subsetGamma 0 ((Finset.univ.erase i).erase j) (fun j => s j-t) n) t := by
    simpa only [Function.comp_def,id_eq,sub_eq_add_neg,neg_mul_neg,mul_one] using
      (subsetGamma_shift_hasDerivAt le_rfl (Finset.univ.erase i) s n (-t)).comp t
        ((hasDerivAt_id t).neg)
  exact (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => H i)).div_const _

private noncomputable def power0 {p : ℕ} (I : Finset (Fin p)) (n : ℕ)
    (s : Fin p → ℝ) (t : ℝ) : ℝ := ∏ i ∈ I, todaTailPower n (s i) t
private noncomputable def power1 {p : ℕ} (I : Finset (Fin p)) (n : ℕ)
    (s : Fin p → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ I, (-(n:ℝ)*todaTailPower (n-1) (s i) t)*power0 (I.erase i) n s t
private noncomputable def power2 {p : ℕ} (I : Finset (Fin p)) (n : ℕ)
    (s : Fin p → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ I, (((n:ℝ)*((n-1:ℕ):ℝ)*todaTailPower (n-2) (s i) t)*power0 (I.erase i) n s t+
    (-(n:ℝ)*todaTailPower (n-1) (s i) t)*power1 (I.erase i) n s t)

private theorem power0_deriv {p : ℕ} (I : Finset (Fin p)) {n : ℕ}
    (hn : 2 < n) (s : Fin p → ℝ) (t : ℝ) :
    HasDerivAt (power0 I n s) (power1 I n s t) t := by
  unfold power0 power1
  have H := HasDerivAt.fun_finsetProd (u := I)
    (fun i _ => todaTailPower_hasDerivAt n (by omega) (s i) t)
  simp only [smul_eq_mul] at H
  convert H using 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem power1_deriv {p : ℕ} (I : Finset (Fin p)) {n : ℕ}
    (hn : 2 < n) (s : Fin p → ℝ) (t : ℝ) :
    HasDerivAt (power1 I n s) (power2 I n s t) t := by
  unfold power1 power2
  apply HasDerivAt.fun_sum
  intro i _
  have H := (((todaTailPower_hasDerivAt (n-1) (by omega) (s i) t).const_mul (-(n:ℝ))).mul
    (power0_deriv (I.erase i) hn s t))
  rw [show n-1-1=n-2 by omega] at H
  convert H using 1
  ring

private noncomputable def todaCentralNodeD1 {p : ℕ} (n : ℕ) (s : Fin p → ℝ) (t : ℝ) : ℝ :=
  todaCentralNodePrefactor s *
    (power1 Finset.univ n s t*gamma0 n s t+power0 Finset.univ n s t*gamma1 n s t)

private noncomputable def todaCentralNodeD2 {p : ℕ} (n : ℕ) (s : Fin p → ℝ) (t : ℝ) : ℝ :=
  todaCentralNodePrefactor s *
    (power2 Finset.univ n s t*gamma0 n s t+2*power1 Finset.univ n s t*gamma1 n s t+
      power0 Finset.univ n s t*gamma2 n s t)

private theorem todaCentralNode_hasDerivAt {p n : ℕ} (hn : 2 < n) (s : Fin p → ℝ) (t : ℝ) :
    HasDerivAt (todaCentralNodeDensity s n) (todaCentralNodeD1 n s t) t := by
  have H := ((power0_deriv Finset.univ hn s t).mul (gamma0_deriv n s t)).const_mul
    (todaCentralNodePrefactor s)
  convert H using 1
  · funext x
    unfold todaCentralNodeDensity todaShiftedGammaWeight
    change (todaCentralNodePrefactor s*(∏ i : Fin p, (max 0 ((s i-x)+0))^n)) *
      normalizedGammaFactor (fun i => s i-x+0) n =
      todaCentralNodePrefactor s*(power0 Finset.univ n s x*gamma0 n s x)
    simp only [add_zero,power0,gamma0,todaTailPower]
    ring
  · unfold todaCentralNodeD1
    ring

private theorem todaCentralNodeD1_hasDerivAt {p n : ℕ} (hn : 2 < n) (s : Fin p → ℝ) (t : ℝ) :
    HasDerivAt (todaCentralNodeD1 n s) (todaCentralNodeD2 n s t) t := by
  have H := (((power1_deriv Finset.univ hn s t).mul (gamma0_deriv n s t)).add
    ((power0_deriv Finset.univ hn s t).mul (gamma1_deriv n s t))).const_mul
      (todaCentralNodePrefactor s)
  convert H using 1
  · rfl
  · unfold todaCentralNodeD2
    ring

/-- Each of the first two ordinary derivatives exists globally,
including where s_i=t. -/
theorem todaCentralNodeDensity_hasDerivAt_twice {p n : ℕ} (hn : 2 < n) (s : Fin p → ℝ) (t : ℝ) :
    HasDerivAt (todaCentralNodeDensity s n) (deriv (todaCentralNodeDensity s n) t) t ∧
    HasDerivAt (deriv (todaCentralNodeDensity s n)) (deriv (deriv (todaCentralNodeDensity s n)) t) t := by
  have E (y : ℝ) : deriv (todaCentralNodeDensity s n) y = todaCentralNodeD1 n s y :=
    (todaCentralNode_hasDerivAt hn s y).deriv
  have e : deriv (todaCentralNodeDensity s n) = todaCentralNodeD1 n s := funext E
  exact ⟨(todaCentralNode_hasDerivAt hn s t).differentiableAt.hasDerivAt, by
    rw [e]
    exact (todaCentralNodeD1_hasDerivAt hn s t).differentiableAt.hasDerivAt⟩

/-- Joint continuity of the actual node density and its two t
derivatives, on the compact integration cube as well as outside it. -/
theorem todaCentralNodeDensity_jets_continuous (p n : ℕ) (hn : 2 < n) :
    Continuous (fun x : (Fin p → ℝ) × ℝ => todaCentralNodeDensity x.1 n x.2) ∧
    Continuous (fun x : (Fin p → ℝ) × ℝ => deriv (todaCentralNodeDensity x.1 n) x.2) ∧
    Continuous (fun x : (Fin p → ℝ) × ℝ => deriv (deriv (todaCentralNodeDensity x.1 n)) x.2) := by
  have hU : Continuous (fun x : (Fin p → ℝ) × ℝ => fun i : Fin p => x.1 i-x.2) := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_fst).sub continuous_snd
  have hG (I : Finset (Fin p)) :
      Continuous (fun x : (Fin p → ℝ) × ℝ => subsetGamma 0 I (fun i => x.1 i-x.2) n) :=
    (continuous_subsetGamma_zero I n).comp hU
  have F (s : Fin p → ℝ) : deriv (todaCentralNodeDensity s n) = todaCentralNodeD1 n s :=
    funext fun y => (todaCentralNode_hasDerivAt hn s y).deriv
  have D (s : Fin p → ℝ) : deriv (todaCentralNodeD1 n s) = todaCentralNodeD2 n s :=
    funext fun y => (todaCentralNodeD1_hasDerivAt hn s y).deriv
  simp only [F,D,todaCentralNodeD1,todaCentralNodeD2,todaCentralNodeDensity,todaShiftedGammaWeight,
    add_zero,power0,power1,power2,gamma0,gamma1,gamma2,normalizedGammaFactor,todaTailPower,
    todaCentralNodePrefactor,Matrix.det_vandermonde]
  constructor
  · fun_prop
  · constructor <;> fun_prop

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.todaCentralNodeDensity_hasDerivAt_twice
#print axioms Nuttall.LimitTwo.todaCentralNodeDensity_jets_continuous
