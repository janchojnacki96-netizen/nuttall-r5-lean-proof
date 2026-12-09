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

private theorem gamma_jets_le {p q : ℕ} (s : Fin p → ℝ) {t B : ℝ}
    (hq : 3 ≤ q) (hp : p ≤ q+1) (hB : 0 ≤ B) (h0 : ∀ i, 0 ≤ s i-t)
    (hU : ∀ i, s i-t ≤ B) (hBq : B ≤ ((q:ℝ)-1)/2)
    (hcut : B ≤ (((2*q)-2:ℕ):ℝ)/4*Real.exp (-2)) :
    let n := 2*q-p-1
    0 < gamma0 n s t ∧ 0 ≤ gamma1 n s t ∧ 0 ≤ gamma2 n s t ∧
      gamma1 n s t ≤ 12*gamma0 n s t ∧ gamma2 n s t ≤ 48*gamma0 n s t := by
  intro n
  let d := (n:ℝ)+1-B
  have hN : n+p+1=2*q := by dsimp [n]; omega
  have hNR : (n:ℝ)+p+1=2*q := by exact_mod_cast hN
  have hqR : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hpR : (p:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast hp
  have hd : 0 < d := by dsimp [d]; linarith only [hNR,hqR,hpR,hBq]
  have hdiv : (p:ℝ)/d ≤ 4 := (div_le_iff₀ hd).mpr (by dsimp [d]; linarith only [hNR,hqR,hpR,hBq])
  obtain ⟨hg,ha,hb,haL,hbL⟩ := subsetGamma_derivative_sums hB
    (Finset.univ : Finset (Fin p)) (fun i => s i-t) (fun i _ => h0 i) (fun i _ => hU i)
    n (by dsimp [d] at hd; linarith) (by
      intro U _ hU
      simp only [Finset.card_univ,Fintype.card_fin] at hU
      apply hcut.trans
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show 2*q-2 ≤ n+U.card+1 by omega))
  let c : ℝ := (n+p).factorial
  have hc : 0 < c := by unfold c; positivity
  have f1 : 3*(p:ℝ)/d ≤ 12 := by rw [mul_div_assoc]; linarith only [hdiv]
  have f2 : 3*(p:ℝ)^2/d^2 ≤ 48 := by
    rw [mul_div_assoc, ← div_pow]
    linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ (p:ℝ)/d) hdiv 2]
  simp only [Finset.card_univ,Fintype.card_fin] at haL hbL
  refine ⟨div_pos hg hc,div_nonneg ha hc.le,div_nonneg hb hc.le,?_,?_⟩
  · unfold gamma1 gamma0 normalizedGammaFactor
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (haL.trans (mul_le_mul_of_nonneg_right f1 hg.le)) hc.le
  · unfold gamma2 gamma0 normalizedGammaFactor
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (hbL.trans (mul_le_mul_of_nonneg_right f2 hg.le)) hc.le

private theorem power_drop_mul {p n k : ℕ} (hk : k ≤ n) (I : Finset (Fin p))
    {i : Fin p} (hi : i ∈ I) (s : Fin p → ℝ) (t : ℝ) (hs : ∀ i, t < s i) :
    todaTailPower (n-k) (s i) t * power0 (I.erase i) n s t =
      (s i-t)⁻¹^k*power0 I n s t := by
  have hu : 0 < s i-t := sub_pos.mpr (hs i)
  have HH : power0 I n s t = (s i-t)^n * power0 (I.erase i) n s t := by
    conv_lhs => unfold power0; rw [← Finset.insert_erase hi,Finset.prod_insert (Finset.notMem_erase _ _)]
    rw [todaTailPower,max_eq_right hu.le]
    rfl
  rw [HH,todaTailPower,max_eq_right hu.le]
  have H : (s i-t)^n = (s i-t)^k*(s i-t)^(n-k) := by
    rw [← pow_add,show k+(n-k)=n by omega]
  rw [H,inv_pow]
  field_simp

private theorem power1_positive_formula {p n : ℕ} (hn : 0 < n) (I : Finset (Fin p))
    (s : Fin p → ℝ) (t : ℝ) (hs : ∀ i, t < s i) :
    power1 I n s t = (-(n:ℝ)*(∑ i ∈ I, (s i-t)⁻¹))*power0 I n s t := by
  unfold power1
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_assoc,power_drop_mul (k := 1) (by omega) I hi s t hs,pow_one,← mul_assoc]

private theorem power2_positive_bound {p n : ℕ} (hn : 2 < n) (I : Finset (Fin p))
    (s : Fin p → ℝ) (t : ℝ) (hs : ∀ i, t < s i) :
    0 ≤ power2 I n s t ∧ power2 I n s t ≤
      (n:ℝ)^2*(∑ i ∈ I, (s i-t)⁻¹)^2*power0 I n s t := by
  let b (i : Fin p) := (s i-t)⁻¹
  let P := power0 I n s t
  let A := ∑ i ∈ I, b i
  have hb (i) : 0 ≤ b i := inv_nonneg.mpr (sub_pos.mpr (hs i)).le
  have hP : 0 ≤ P := Finset.prod_nonneg fun i _ => pow_nonneg (le_max_left 0 _) _
  have E (i : Fin p) (hi : i ∈ I) :
      (((n:ℝ)*((n-1:ℕ):ℝ)*todaTailPower (n-2) (s i) t)*power0 (I.erase i) n s t+
      (-(n:ℝ)*todaTailPower (n-1) (s i) t)*power1 (I.erase i) n s t) =
      ((n:ℝ)*((n-1:ℕ):ℝ)*(b i)^2+(n:ℝ)^2*b i*(∑ j ∈ I.erase i,b j))*P := by
    rw [power1_positive_formula (by omega : 0 < n) _ s t hs]
    have F := power_drop_mul (n := n) (k := 1) (by omega) I hi s t hs
    have G := power_drop_mul (n := n) (k := 2) (by omega) I hi s t hs
    rw [pow_one] at F
    change todaTailPower (n-1) (s i) t * power0 (I.erase i) n s t = b i*P at F
    change todaTailPower (n-2) (s i) t * power0 (I.erase i) n s t = (b i)^2*P at G
    calc
      _ = ((n:ℝ)*((n-1:ℕ):ℝ))*
          (todaTailPower (n-2) (s i) t*power0 (I.erase i) n s t) +
          (n:ℝ)^2*(∑ j ∈ I.erase i,b j)*
          (todaTailPower (n-1) (s i) t*power0 (I.erase i) n s t) := by unfold b; ring
      _ = _ := by rw [F,G]; ring
  unfold power2
  rw [Finset.sum_congr rfl E]
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg
      (add_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (sq_nonneg (n:ℝ)) (hb i))
          (Finset.sum_nonneg fun j _ => hb j))) hP
  · have E' (i : Fin p) (hi : i ∈ I) : A = b i+(∑ j ∈ I.erase i,b j) := by
      unfold A
      nth_rw 1 [← Finset.insert_erase hi]
      rw [Finset.sum_insert (Finset.notMem_erase _ _)]
    have ht (i : Fin p) (hi : i ∈ I) :
        ((n:ℝ)*((n-1:ℕ):ℝ)*(b i)^2+(n:ℝ)^2*b i*(∑ j ∈ I.erase i,b j))*P ≤
          ((n:ℝ)^2*b i*A)*P := by
      rw [E' i hi]
      apply mul_le_mul_of_nonneg_right _ hP
      have hn' : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have H := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg n : 0 ≤ (n:ℝ))) (sq_nonneg (b i))
      nlinarith only [H]
    calc
      _ ≤ ∑ i ∈ I, ((n:ℝ)^2*b i*A)*P := Finset.sum_le_sum ht
      _ = _ := by simp only [← Finset.sum_mul,← Finset.mul_sum,A,b,P]; ring

/-- Both actual positive-node derivatives are controlled by the very
same inverse-square weight used for curvature; no inverse fourth
moment and no derivative of the nonnegative prefactor is needed. -/
theorem todaCentralNodeDensity_derivatives_le {p q : ℕ} (s : Fin p → ℝ) {t B : ℝ}
    (hs : ∀ i, t < s i) (hq : 6 ≤ q) (hp : p ≤ q+1)
    (hB : 0 ≤ B) (huB : ∀ i, s i-t ≤ B) (hBq : B ≤ ((q:ℝ)-1)/2)
    (hcut : B ≤ (((2*q)-2:ℕ):ℝ)/4*Real.exp (-2)) :
    let n := 2*q-p-1
    let F := todaCentralNodeDensity s n
    let W := ∑ i : Fin p, (s i-t)^(-2:ℤ)
    let K := 100*((n:ℝ)+1)^2*((p:ℝ)+1)
    0 ≤ F t ∧ |deriv F t| ≤ K*(1+W)*F t ∧
      |deriv (deriv F) t| ≤ K*(1+W)*F t := by
  intro n F W K
  let A := ∑ i : Fin p, (s i-t)⁻¹
  let P := power0 Finset.univ n s t
  let G := gamma0 n s t
  let c := todaCentralNodePrefactor s
  have hn : 2 < n := by dsimp [n]; omega
  have hc : 0 ≤ c := todaCentralNodePrefactor_nonneg s
  have hP : 0 ≤ P := Finset.prod_nonneg fun i _ => pow_nonneg (le_max_left 0 _) _
  obtain ⟨hG,h1,h2,h12,h48⟩ := gamma_jets_le s (by omega : 3 ≤ q) hp hB
    (fun i => (sub_pos.mpr (hs i)).le) huB hBq hcut
  change 0 < G at hG
  change 0 ≤ gamma1 n s t at h1
  change 0 ≤ gamma2 n s t at h2
  change gamma1 n s t ≤ 12*G at h12
  change gamma2 n s t ≤ 48*G at h48
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (sub_pos.mpr (hs i)).le
  have E (i : Fin p) : ((s i-t)⁻¹)^2=(s i-t)^(-2:ℤ) := by rw [zpow_neg,zpow_ofNat,inv_pow]
  have hA2 : A^2 ≤ (p:ℝ)*W := by
    have J := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p))
      (fun i => (1:ℝ)) (fun i => (s i-t)⁻¹)
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,E] using J
  have hA1 : A ≤ (p:ℝ)+W := by
    unfold A W
    rw [show (p:ℝ) = ∑ _ : Fin p, (1:ℝ) by simp,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by rw [← E]; nlinarith only [sq_nonneg ((s i-t)⁻¹-1)]
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => by rw [← E]; positivity
  have F0 : F t=c*(P*G) := by
    unfold F c P G todaCentralNodeDensity todaShiftedGammaWeight gamma0 power0 todaTailPower
    simp only [add_zero]
    ring
  have F1 : deriv F t=todaCentralNodeD1 n s t := (todaCentralNode_hasDerivAt hn s t).deriv
  have F2 : deriv (deriv F) t=todaCentralNodeD2 n s t := by
    have H : deriv F = todaCentralNodeD1 n s :=
      funext fun x => (todaCentralNode_hasDerivAt hn s x).deriv
    rw [H,(todaCentralNodeD1_hasDerivAt hn s t).deriv]
  have H1 : power1 Finset.univ n s t = (-(n:ℝ)*A)*P :=
    power1_positive_formula (by omega) _ s t hs
  have hp10 : power1 Finset.univ n s t ≤ 0 := by
    rw [H1]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hA) hP
  have hp1 : |power1 Finset.univ n s t| = (n:ℝ)*A*P := by
    rw [abs_of_nonpos hp10,H1]
    ring
  obtain ⟨hp20,hp2⟩ := power2_positive_bound hn Finset.univ s t hs
  have E1 : |deriv F t| ≤ ((n:ℝ)*A+12)*F t := by
    rw [F1,todaCentralNodeD1,abs_mul,abs_of_nonneg hc,F0]
    calc
      _ ≤ c*(|power1 Finset.univ n s t| *G+P*gamma1 n s t) := by
        apply mul_le_mul_of_nonneg_left _ hc
        exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg hG.le,
          abs_of_nonneg hP,abs_of_nonneg h1])
      _ ≤ c*((n:ℝ)*A*P*G+P*(12*G)) := by
        rw [hp1]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left h12 hP)) hc
      _ = _ := by ring
  have E2 : |deriv (deriv F) t| ≤ ((n:ℝ)^2*A^2+24*(n:ℝ)*A+48)*F t := by
    rw [F2,todaCentralNodeD2,abs_mul,abs_of_nonneg hc,F0]
    calc
      _ ≤ c*(power2 Finset.univ n s t*G+2*|power1 Finset.univ n s t| *gamma1 n s t+
             P*gamma2 n s t) := by
        apply mul_le_mul_of_nonneg_left _ hc
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_of_nonneg hP,abs_of_nonneg h2]
        refine add_le_add ?_ le_rfl
        exact (abs_add_le _ _).trans_eq (by
          rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hG.le,abs_of_nonneg hp20,
            abs_of_nonneg h1,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)])
      _ ≤ c*((n:ℝ)^2*A^2*P*G+2*((n:ℝ)*A*P)*(12*G)+P*(48*G)) := by
        rw [hp1]
        apply mul_le_mul_of_nonneg_left _ hc
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hp2 hG.le)
          (mul_le_mul_of_nonneg_left h12 (by positivity))) (mul_le_mul_of_nonneg_left h48 hP)
      _ = _ := by ring
  have hF : 0 ≤ F t := by rw [F0]; exact mul_nonneg hc (mul_nonneg hP hG.le)
  have hN : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hP' : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  have hL : (n:ℝ)^2*A^2+24*(n:ℝ)*A+48 ≤ K*(1+W) := by
    have J := mul_le_mul_of_nonneg_left hA2 (sq_nonneg (n:ℝ))
    have H := mul_le_mul_of_nonneg_left hA1 (by positivity : 0 ≤ 24*(n:ℝ))
    unfold K
    calc
      _ ≤ (n:ℝ)^2*((p:ℝ)*W)+24*(n:ℝ)*((p:ℝ)+W)+48 := by linarith only [J,H]
      _ ≤ 100*((n:ℝ)+1)^2*((p:ℝ)+1)*(1+W) := by
        have he : 100*((n:ℝ)+1)^2*((p:ℝ)+1)*(1+W) -
          ((n:ℝ)^2*((p:ℝ)*W)+24*(n:ℝ)*((p:ℝ)+W)+48) =
          99*(n:ℝ)^2*(p:ℝ)*W+100*(n:ℝ)^2*((p:ℝ)+W+1)+
          (n:ℝ)*(200*(p:ℝ)*W+176*(p:ℝ)+176*W+200)+
          100*(p:ℝ)*W+100*(p:ℝ)+100*W+52 := by ring
        apply sub_nonneg.mp
        rw [he]
        positivity
  have hL1 : (n:ℝ)*A+12 ≤ (n:ℝ)^2*A^2+24*(n:ℝ)*A+48 := by
    nlinarith only [mul_nonneg hN hA,mul_nonneg (sq_nonneg (n:ℝ)) (sq_nonneg A)]
  exact ⟨hF,E1.trans (mul_le_mul_of_nonneg_right (hL1.trans hL) hF),
    E2.trans (mul_le_mul_of_nonneg_right hL hF)⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.todaCentralNodeDensity_hasDerivAt_twice
#print axioms Nuttall.LimitTwo.todaCentralNodeDensity_jets_continuous

#print axioms Nuttall.LimitTwo.todaCentralNodeDensity_derivatives_le
