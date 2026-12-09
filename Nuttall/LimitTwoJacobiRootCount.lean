import Nuttall.LimitTwoJacobiSymbol
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! Product count for (9.2), avoiding logarithmic divisors: on the
positive imaginary axis, the strip gives a lower budget for every
factor and a fixed improvement for the large roots. Multiplicities
are retained throughout. -/
namespace Nuttall.LimitTwo
open Complex Filter Set
open scoped BigOperators

/-- A finite polynomial with factorial coefficient control is bounded
by its entire exponential majorant. -/
theorem frozenThetaInverseSymbol_norm_le_exp {q : ℕ} {t E K : ℝ}
    (hE : 0 ≤ E) (hK : 0 ≤ K)
    (h : ∀ l, |thetaDifferentialCoefficient q t l| ≤ E*K^l/(l.factorial:ℝ)) (z : ℂ) :
    ‖frozenThetaInverseSymbol (Finset.range (q+1)) q t z‖ ≤ E*Real.exp (K*‖z⁻¹‖) := by
  unfold frozenThetaInverseSymbol
  apply (norm_sum_le _ _).trans
  have H (l : ℕ) : ‖(thetaDifferentialCoefficient q t l:ℂ)*(z⁻¹)^l‖ ≤
      E*((K*‖z⁻¹‖)^l/(l.factorial:ℝ)) := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_pow]
    exact (mul_le_mul_of_nonneg_right (h l) (pow_nonneg (norm_nonneg _) _)).trans_eq (by ring)
  refine (Finset.sum_le_sum (fun l _ => H l)).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hE
  have HE : HasSum (fun l : ℕ => (K*‖z⁻¹‖)^l/(l.factorial:ℝ)) (Real.exp (K*‖z⁻¹‖)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  exact sum_le_hasSum _ (fun _ _ => by positivity) HE

/-- Full physical characteristic-root product for the normalized
symbol, including zero roots with explicit factor 1. -/
theorem frozenThetaInverseSymbol_eq_product_of_RR {q r : ℕ}
    (hRR : reverseSignRegular (psi (2*q)) r) (hr : q<r) {t : ℝ}
    (ht : 0 < t) {z : ℂ} (hz : z ≠ 0) :
    frozenThetaInverseSymbol (Finset.range (q+1)) q t z =
      (((thetaJacobi q t).charpoly.roots).map (fun ρ => 1-ρ/z)).prod := by
  let P := (thetaJacobi q t).charpoly
  let s := P.roots
  have hP : P.Splits := IsAlgClosed.splits P
  have hS : s.card=q := by
    unfold s P
    rw [IsAlgClosed.card_roots_eq_natDegree,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  have hconst : (s.map (fun _ => z)).prod=z^s.card := by
    generalize s=s'
    induction s' using Multiset.induction_on with
    | empty => simp
    | cons x s ih => simp [pow_succ']
  apply (mul_right_injective₀ (pow_ne_zero q hz))
  change z^q*frozenThetaInverseSymbol (Finset.range (q+1)) q t z =
    z^q*(s.map (fun ρ => 1-ρ/z)).prod
  rw [← thetaJacobi_charpoly_eval_eq_full_mellin_symbol_of_RR hRR hr ht hz]
  change P.eval z = _
  rw [hP.eval_eq_prod_roots_of_monic (Matrix.charpoly_monic _)]
  have E (ρ : ℂ) : z-ρ=z*(1-ρ/z) := by field_simp
  simp_rw [E]
  rw [Multiset.prod_map_mul,hconst,hS]

private theorem root_factor_norm_sq (ρ : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖1-ρ/((x:ℂ)*Complex.I)‖^2 = 1+‖ρ‖^2/x^2-2*ρ.im/x := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    mul_one,zero_add,add_zero,sub_zero,zero_sub]
  field_simp
  ring

private theorem log_one_sub_lower {s : ℝ} (hs : 0 ≤ s) (h : s ≤ 1/2) :
    -2*s ≤ Real.log (1-s) := by
  have hp : 0 < 1-s := by linarith
  have H := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at H
  have E : (1-s)⁻¹-1 ≤ 2*s := by
    rw [← one_div,sub_le_iff_le_add,(div_le_iff₀ hp)]
    nlinarith only [mul_nonneg hs (show 0 ≤ 1-2*s by linarith)]
  linarith only [H,E]

private theorem root_factor_log_lower (ρ : ℂ) {x R : ℝ} (hx : 0 < x) (hR : 0 ≤ R)
    (hxR : 8*R ≤ x) (hρ : |ρ.im| ≤ 2*R) :
    let g := 1-ρ/((x:ℂ)*Complex.I)
    let δ := Real.log (3/2)/2
    0 < ‖g‖ ∧ (if x ≤ ‖ρ‖ then δ else 0)-4*R/x ≤ Real.log ‖g‖ := by
  intro g δ
  let s := 4*R/x
  have hs : 0 ≤ s := by unfold s; positivity
  have hHalf : s ≤ 1/2 := (div_le_iff₀ hx).mpr (by linarith only [hxR])
  have hρ' : 2*ρ.im/x ≤ s :=
    div_le_div_of_nonneg_right (by linarith only [(le_abs_self ρ.im).trans hρ]) hx.le
  have hsq : ‖g‖^2=1+‖ρ‖^2/x^2-2*ρ.im/x := root_factor_norm_sq ρ hx
  have hLo : 1-s ≤ ‖g‖^2 := by
    have H : 0 ≤ ‖ρ‖^2/x^2 := by positivity
    linarith only [hsq,hρ',H]
  have hp : 0 < 1-s := by linarith only [hHalf]
  have hg : 0 < ‖g‖ := by
    by_contra! hh
    have E : ‖g‖=0 := le_antisymm hh (norm_nonneg _)
    rw [E] at hLo
    norm_num at hLo
    linarith only [hLo,hp]
  refine ⟨hg,?_⟩
  by_cases h : x ≤ ‖ρ‖
  · rw [ite_eq_left h]
    have H1 : 1 ≤ ‖ρ‖^2/x^2 := (le_div_iff₀ (sq_pos_of_pos hx)).mpr (by
      simpa only [one_mul] using pow_le_pow_left₀ hx.le h 2)
    have H2 : (3/2:ℝ) ≤ ‖g‖^2 := by linarith only [H1,hρ',hsq,hHalf]
    have LL := Real.log_le_log (by norm_num) H2
    rw [Real.log_pow] at LL
    norm_num only [Nat.cast_ofNat] at LL
    unfold δ
    linarith only [LL,hs]
  · rw [ite_eq_right h,zero_sub]
    change -s ≤ _
    have LL := Real.log_le_log hp hLo
    rw [Real.log_pow] at LL
    norm_num only [Nat.cast_ofNat] at LL
    linarith only [LL,log_one_sub_lower hs hHalf]

/-- A genuine bound for the multiplicity-counting large-root count.
The exact logarithmic loss for other roots is not discarded. -/
theorem rootMultiset_count_le_of_imaginary_product (s : Multiset ℂ) {x R U : ℝ}
    (hx : 0 < x) (hR : 0 ≤ R) (hXR : 8*R ≤ x) (hS : ∀ ρ ∈ s, |ρ.im| ≤ 2*R)
    (hU : ‖(s.map fun ρ => 1-ρ/((x:ℂ)*Complex.I)).prod‖ ≤ Real.exp U) :
    (Real.log (3/2)/2)*((s.filter fun ρ => x ≤ ‖ρ‖).card:ℝ) ≤ U+(s.card:ℝ)*(4*R/x) := by
  let δ := Real.log (3/2)/2
  let g (ρ : ℂ) := 1-ρ/((x:ℂ)*Complex.I)
  have h : ∀ ρ ∈ s, 0 < ‖g ρ‖ ∧
      (if x ≤ ‖ρ‖ then δ else 0)-(4*R/x) ≤ Real.log ‖g ρ‖ :=
    fun ρ hρ => root_factor_log_lower ρ hx hR hXR (hS ρ hρ)
  have H (s : Multiset ℂ) (h : ∀ ρ ∈ s, 0 < ‖g ρ‖ ∧
      (if x ≤ ‖ρ‖ then δ else 0)-(4*R/x) ≤ Real.log ‖g ρ‖) :
      0 < ‖(s.map g).prod‖ ∧ δ*((s.filter fun ρ => x ≤ ‖ρ‖).card:ℝ) -
        (s.card:ℝ)*(4*R/x) ≤ Real.log ‖(s.map g).prod‖ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons ρ s ih =>
      obtain ⟨hP,hL⟩ := ih (fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ))
      obtain ⟨hρ,hB⟩ := h ρ (Multiset.mem_cons_self _ _)
      simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul]
      refine ⟨mul_pos hρ hP,?_⟩
      rw [Real.log_mul hρ.ne' hP.ne']
      by_cases hg : x ≤ ‖ρ‖
      · simp only [hg,ite_true] at hB
        rw [Multiset.filter_cons_of_pos (p:=fun u : ℂ => x ≤ ‖u‖) _ hg]
        simp only [Multiset.card_cons,Nat.cast_succ]
        linarith only [hL,hB]
      · simp only [hg,ite_false] at hB
        rw [Multiset.filter_cons_of_neg (p:=fun u : ℂ => x ≤ ‖u‖) _ hg]
        simp only [Multiset.card_cons,Nat.cast_succ]
        linarith only [hL,hB]
  obtain ⟨hP,hL⟩ := H s h
  have hU' := Real.log_le_log hP hU
  rw [Real.log_exp] at hU'
  change δ*((s.filter fun ρ => x ≤ ‖ρ‖).card:ℝ) ≤ _
  linarith only [hL,hU']

noncomputable def thetaJacobiRootCount (q : ℕ) (t x : ℝ) : ℕ :=
  ((thetaJacobi q t).charpoly.roots.filter fun ρ => x ≤ ‖ρ‖).card

/-- Quantitative (9.2), counting all characteristic roots with
multiplicity. The condition on x is harmless for the final
root-mass sum, since smaller x have count at most q. -/
theorem eventually_thetaJacobiRootCount_le_of_RR (T : ℝ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r > q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t ∈ Ioc (0:ℝ) T, ∀ x > (0:ℝ), 8*(C*(q:ℝ)/Real.log q) ≤ x →
          (Real.log (3/2)/2)*(thetaJacobiRootCount q t x:ℝ) ≤
            3*Real.log q+D*(q:ℝ)^2/(x*Real.log q) := by
  obtain ⟨C,hC,H⟩ := eventually_thetaJacobi_strip_resolvent_of_RR T
  have hShape : 0 < modeCofactorShapeConst := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨C,8*modeCofactorShapeConst+4*C,hC,by positivity,?_⟩
  filter_upwards [H,thetaBorderVector_7_4_eventually_compact_of_RR T,eventually_ge_atTop (2:ℕ)]
    with q Hq HB hq r hr hRR t ht x hx hXR
  let L := Real.log (q:ℝ)
  let R := C*(q:ℝ)/L
  let K := 2*thetaColumnScale q
  let E := thetaBorderAmplitude q
  let z := (x:ℂ)*Complex.I
  let s := (thetaJacobi q t).charpoly.roots
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1<q by omega))
  have hQ : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hR : 0 ≤ R := by unfold R; positivity
  have hK : 0 ≤ K := by unfold K thetaColumnScale; positivity
  have hE₀ : 0 < E := zero_lt_one.trans_le HB.1
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') Complex.I_ne_zero
  have Hρ : ∀ ρ ∈ s, |ρ.im| ≤ 2*R := by
    intro ρ hρ
    exact (Hq r hr hRR t ht).1 ρ ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hρ).eq_zero
  have hFactor := frozenThetaInverseSymbol_eq_product_of_RR hRR (by omega) ht.1 hz
  have hInv : ‖z⁻¹‖ = x⁻¹ := by
    simp only [z,norm_inv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,Complex.norm_I,mul_one]
  have HU : ‖(s.map fun ρ => 1-ρ/z).prod‖ ≤ Real.exp (Real.log E+K/x) := by
    rw [← hFactor,Real.exp_add,Real.exp_log hE₀]
    exact (frozenThetaInverseSymbol_norm_le_exp hE₀.le hK
      (thetaDifferentialCoefficient_factorial_bound_of_border HB.1 hK (HB.2.2 r hr hRR t ht)) z).trans_eq
      (by rw [hInv,← div_eq_mul_inv])
  have H := rootMultiset_count_le_of_imaginary_product s hx hR hXR Hρ HU
  have hS : s.card=q := by
    unfold s
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  have hlog : Real.log E ≤ 3*L := by
    exact (Real.log_le_log hE₀ HB.2.1).trans_eq (by rw [Real.log_pow]; rfl)
  change (Real.log (3/2)/2)*(thetaJacobiRootCount q t x:ℝ) ≤
      Real.log E+K/x+(s.card:ℝ)*(4*R/x) at H
  rw [hS] at H
  apply H.trans
  unfold K thetaColumnScale R L
  calc
    _ ≤ 3*Real.log q+2*(4*modeCofactorShapeConst*(q:ℝ)^2/Real.log q)/x+
        (q:ℝ)*(4*(C*(q:ℝ)/Real.log q)/x) := by linarith only [hlog]
    _ = _ := by ring

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.frozenThetaInverseSymbol_eq_product_of_RR
#print axioms Nuttall.LimitTwo.rootMultiset_count_le_of_imaginary_product
#print axioms Nuttall.LimitTwo.eventually_thetaJacobiRootCount_le_of_RR
