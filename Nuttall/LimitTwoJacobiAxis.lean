import Nuttall.LimitTwoJacobiLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The phase of the actual canonical logarithm on the positive
imaginary axis is controlled by the same truncated root mass. -/
namespace Nuttall.LimitTwo

open Complex Filter Set

private theorem argRootLog_eq_principal {v : ℝ} (hv : 0 < v) (b : ℂ)
    (hb : |b.im| ≤ v/2) :
    let w := (v:ℂ)*Complex.I
    Complex.log (w-b)-Complex.log w = Complex.log (1-b/w) := by
  intro w
  have hw₀ : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne') Complex.I_ne_zero
  have hwIm : w.im = v := by simp [w,Complex.mul_im]
  have hbIm : 0 < (w-b).im := by
    rw [Complex.sub_im,hwIm]
    linarith only [(le_abs_self b.im).trans hb,hv]
  have hb₀ : w-b ≠ 0 := by
    intro H
    have E : (w-b).im=0 := by simp [H]
    exact (ne_of_gt hbIm) E
  have hArgW : Complex.arg w = Real.pi/2 := by
    rw [show w=(v:ℂ)*Complex.I from rfl,Complex.arg_real_mul Complex.I hv,Complex.arg_I]
  have hArgB : 0 ≤ Complex.arg (w-b) := Complex.arg_nonneg_iff.mpr hbIm.le
  let F := Complex.log (w-b)-Complex.log w
  have Hlo : -Real.pi < F.im := by
    change -Real.pi < (Complex.log (w-b)-Complex.log w).im
    rw [Complex.sub_im,Complex.log_im,Complex.log_im,hArgW]
    linarith only [hArgB,Real.pi_pos]
  have Hhi : F.im ≤ Real.pi := by
    change (Complex.log (w-b)-Complex.log w).im ≤ Real.pi
    rw [Complex.sub_im,Complex.log_im,Complex.log_im,hArgW]
    linarith only [Complex.arg_le_pi (w-b),Real.pi_pos]
  have hE : Complex.exp F=1-b/w := by
    dsimp only [F]
    rw [Complex.exp_sub,Complex.exp_log hb₀,Complex.exp_log hw₀]
    field_simp
  change F=_
  rw [← hE,Complex.log_exp Hlo Hhi]

private theorem argRootLog_norm_le {v : ℝ} (hv : 0 < v) (b : ℂ)
    (hb : |b.im| ≤ v/2) :
    let w := (v:ℂ)*Complex.I
    |(Complex.log (w-b)-Complex.log w).im| ≤
      max (3/(2*v)) (max (2*Real.pi/v) Real.pi) * min 1 ‖b‖ := by
  intro w
  let K := max (3/(2*v)) (max (2*Real.pi/v) Real.pi)
  rw [argRootLog_eq_principal hv b hb]
  change |(Complex.log (1-b/w)).im| ≤ K * min 1 ‖b‖
  have hNormW : ‖w‖=v := by simp [w,abs_of_pos hv]
  have hArg := Complex.abs_arg_le_pi (1-b/w)
  rw [← Complex.log_im] at hArg
  by_cases hb1 : ‖b‖ ≤ 1
  · rw [min_eq_right hb1]
    by_cases hSmall : ‖b‖ ≤ v/2
    · have HS : ‖-(b/w)‖ ≤ 1/2 := by
        rw [norm_neg,norm_div,hNormW]
        exact (div_le_iff₀ hv).mpr (by linarith)
      have H := Complex.norm_log_one_add_half_le_self HS
      rw [← sub_eq_add_neg,norm_neg,norm_div,hNormW] at H
      have HE : (3/2:ℝ)*(‖b‖/v) = (3/(2*v))*‖b‖ := by ring
      refine ((Complex.abs_im_le_norm _).trans (H.trans_eq HE)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)
    · have hL : Real.pi ≤ (2*Real.pi/v)*‖b‖ := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hv).mpr
        have H := mul_le_mul_of_nonneg_left (le_of_not_ge hSmall) Real.pi_pos.le
        linarith only [H]
      exact hArg.trans (hL.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ Real.pi).trans (le_max_right ..)) (norm_nonneg _)))
  · rw [min_eq_left (le_of_not_ge hb1),mul_one]
    exact hArg.trans ((le_max_right _ _).trans (le_max_right ..))

theorem rootStripLog_im_axis_le (s : Multiset ℂ) {a v : ℝ} (ha : 0 < a) (hv : 0 < v)
    (h : ∀ ρ ∈ s, |ρ.im| ≤ a*v/2) :
    |(rootStripLog s a ((v:ℂ)*Complex.I)).im| ≤
      max (3/(2*v)) (max (2*Real.pi/v) Real.pi) * (s.map fun ρ => min 1 (‖ρ‖/a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [rootStripLog]
  | cons ρ s ih =>
    let b := ρ/(a:ℂ)
    have Hdiv : |b.im|=|ρ.im|/a := by
      unfold b
      rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_im]
      simp only [Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,abs_mul,
        abs_of_pos (inv_pos.mpr ha),div_eq_mul_inv]
    have hb : |b.im| ≤ v/2 := by
      rw [Hdiv]
      apply (div_le_iff₀ ha).mpr
      linarith only [h ρ (Multiset.mem_cons_self _ _)]
    have H := argRootLog_norm_le hv b hb
    have HB : ‖b‖=‖ρ‖/a := by simp [b,abs_of_pos ha]
    rw [HB] at H
    simp only [rootStripLog,Multiset.map_cons,Multiset.sum_cons,Complex.add_im,mul_add]
    exact (abs_add_le _ _).trans (add_le_add H (ih (fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ))))

/-- Phase of the actual symbol, expressed as the imaginary part of its
canonical half-plane logarithm rather than a principal argument. -/
theorem eventually_thetaMellinCanonicalLog_im_axis_le_of_RR (T v : ℝ) (hv : 0 < v) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r > q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t ∈ Ioc (0:ℝ) T,
          |(thetaMellinCanonicalLog q t ((v:ℂ)*Complex.I)).im| ≤ D*thetaJacobiRootMass q t := by
  let D := max (3/(2*v)) (max (2*Real.pi/v) Real.pi)
  have hD : 0 < D := Real.pi_pos.trans_le ((le_max_right _ _).trans (le_max_right ..))
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_thetaJacobiRootStrip_scaled_of_RR T v hv,eventually_criticalFloor_bounds]
    with q HQ HF r hr hRR t ht
  let a := criticalWindowRadius q
  have ha : 0 < (a:ℝ) := by exact_mod_cast (show 0<a from zero_lt_one.trans_le HF.2.2.1)
  refine rootStripLog_im_axis_le (thetaJacobi q t).charpoly.roots ha hv fun ρ hρ => ?_
  exact (HQ r hr hRR t ht ρ hρ).trans (by linarith only [mul_pos ha hv])


/-- Exact two-sided imaginary-axis modulus estimate in (9.4).
The loss on the left keeps the scale qR_q/a, not the total count q. -/
theorem eventually_thetaMellinSymbol_axis_modulus_of_RR (T v : ℝ) (hv : 0 < v) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r > q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t ∈ Ioc (0:ℝ) T,
          let a := criticalWindowRadius q
          let R := C*(q:ℝ)/Real.log q
          let x := (a:ℝ)*v
          let M := ‖frozenThetaInverseSymbol (Finset.range (q+1)) q t ((x:ℂ)*Complex.I)‖
          Real.exp (-(q:ℝ)*(4*R/x)) ≤ M ∧
            M ≤ thetaBorderAmplitude q*Real.exp ((2*thetaColumnScale q)/x) := by
  obtain ⟨C,hC,HC⟩ := eventually_thetaJacobi_strip_resolvent_of_RR T
  obtain ⟨D,hD,HD⟩ := eventually_thetaMellinCanonicalLog_of_RR T v hv 0
  refine ⟨C,hC,?_⟩
  filter_upwards [HC,HD,eventually_criticalScale_imaginary_margin C v hC hv,
    thetaBorderVector_7_4_eventually_compact_of_RR T,eventually_criticalFloor_bounds]
    with q HQ HLog Hmargin HB HF r hr hRR t ht a R x M
  let w := (v:ℂ)*Complex.I
  let z := (x:ℂ)*Complex.I
  let s := (thetaJacobi q t).charpoly.roots
  have ha : 0 < (a:ℝ) := by exact_mod_cast (show 0<a from zero_lt_one.trans_le HF.2.2.1)
  have hx : 0 < x := mul_pos ha hv
  have hR : 0 ≤ R := by
    unfold R
    exact div_nonneg (by positivity) (zero_le_one.trans HF.1)
  have hXR : 8*R ≤ x := by
    change 2*R ≤ x/4 at Hmargin
    linarith only [Hmargin]
  have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') Complex.I_ne_zero
  have hw : v ≤ |w.im| := by simp [w,abs_of_pos hv]
  have hZ : (a:ℂ)*w=z := by simp [z,x,w,mul_assoc]
  have hE := (HLog r hr hRR t ht w hw).1
  change Complex.exp (thetaMellinCanonicalLog q t w) =
    frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*w) at hE
  rw [hZ] at hE
  have hM : 0 < M := norm_pos_iff.mpr (hE ▸ Complex.exp_ne_zero _)
  have hFactor := frozenThetaInverseSymbol_eq_product_of_RR hRR (by omega) ht.1 hz
  have Hρ : ∀ ρ ∈ s, |ρ.im| ≤ 2*R := by
    intro ρ hρ
    exact (HQ r hr hRR t ht).1 ρ ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hρ).eq_zero
  have JU : ‖(s.map fun ρ => 1-ρ/z).prod‖ ≤ Real.exp (Real.log M) := by
    rw [← hFactor,Real.exp_log hM]
  have hL := rootMultiset_count_le_of_imaginary_product s hx hR hXR Hρ JU
  have hCard : s.card=q := by
    unfold s
    rw [IsAlgClosed.card_roots_eq_natDegree,Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]
  rw [hCard] at hL
  have hCount : 0 ≤ (Real.log (3/2)/2) * (((s.filter fun ρ => x ≤ ‖ρ‖).card:ℕ):ℝ) := by
    have H : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
    positivity
  have hLower : -(q:ℝ)*(4*R/x) ≤ Real.log M := by linarith only [hL,hCount]
  refine ⟨(Real.le_log_iff_exp_le hM).mp hLower,?_⟩
  have hK : 0 ≤ 2*thetaColumnScale q := by
    unfold thetaColumnScale
    have H : 0 < modeCofactorShapeConst := zero_lt_one.trans_le (le_max_left ..)
    have HH : 0 < Real.log (q:ℝ) := zero_lt_one.trans_le HF.1
    positivity
  have hInv : ‖z⁻¹‖=x⁻¹ := by simp [z,abs_of_pos hx]
  exact (frozenThetaInverseSymbol_norm_le_exp (zero_le_one.trans HB.1) hK
    (thetaDifferentialCoefficient_factorial_bound_of_border HB.1 hK (HB.2.2 r hr hRR t ht)) z).trans_eq
      (by rw [hInv,← div_eq_mul_inv])

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.rootStripLog_im_axis_le
#print axioms Nuttall.LimitTwo.eventually_thetaMellinCanonicalLog_im_axis_le_of_RR
#print axioms Nuttall.LimitTwo.eventually_thetaMellinSymbol_axis_modulus_of_RR
