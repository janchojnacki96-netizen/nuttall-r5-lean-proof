import Nuttall.LimitTwoMellinGamma
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Fixed-parameter bounds for the full Mellin density on physical
vertical strips, including the weighted §7 moment residual. -/
namespace Nuttall.DeficitI

open Complex Set
noncomputable section

/-- Any fixed polynomially growing analytic multiplier is dominated by
the actual Gamma factor on this strip. Its recurrence suffices for
the finite power needed here; there is no Stirling hypothesis. -/
theorem cauchyRayPhysicalGamma_strip_bound
    {o : ℂ} {r M α β : ℝ} {K : ℂ → ℂ} {n : ℕ}
    (hM : 0 ≤ M) (hβ : 0 < β)
    (hclear : 0 < β*(o.re-r)+α)
    (hK : AnalyticOnNhd ℂ K {z : ℂ | |z.re-o.re| ≤ r})
    (hbound : ∀ z : ℂ, |z.re-o.re| ≤ r → 1 ≤ |z.im| → ‖K z‖ ≤ M*|z.im|^n) :
    let F (z : ℂ) := K z * Complex.Gamma ((β : ℂ)*z+α)
    AnalyticOnNhd ℂ F {z : ℂ | |z.re-o.re| ≤ r} ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, |z.re-o.re| ≤ r → 1 ≤ |z.im| → ‖F z‖ ≤ A/|z.im|^2 := by
  let G (z : ℂ) : ℂ := (β : ℂ)*z+α
  let F (z : ℂ) := K z * Complex.Gamma (G z)
  let a := β*(o.re-r)+α
  let b := β*(o.re+r)+α
  let N := n+2
  have hG (z : ℂ) : (G z).re = β*z.re+α ∧ (G z).im = β*z.im := by
    constructor <;> simp [G,Complex.mul_re,Complex.mul_im]
  have hbox (z : ℂ) (hz : |z.re-o.re| ≤ r) : (G z).re ∈ Icc a b := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hz
    rw [(hG z).1]
    constructor
    · have h : o.re-r ≤ z.re := by linarith
      have hm := mul_le_mul_of_nonneg_left h hβ.le
      dsimp [a]
      linarith only [hm]
    · have h : z.re ≤ o.re+r := by linarith
      have hm := mul_le_mul_of_nonneg_left h hβ.le
      dsimp [b]
      linarith only [hm]
  have hΓ : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro z hz
    apply (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro m hm
    have H := congrArg Complex.re hm
    have : 0 < z.re := hz
    simp at H
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hF : AnalyticOnNhd ℂ F {z : ℂ | |z.re-o.re| ≤ r} := by
    intro z hz
    exact (hK z hz).mul <|
      (hΓ (G z) (hclear.trans_le (hbox z hz).1)).comp <|
        ((analyticAt_const (v := (β : ℂ))).mul analyticAt_id).add analyticAt_const
  have hc : ContinuousOn Real.Gamma (Icc (a+(N:ℝ)) (b+(N:ℝ))) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun _ hx =>
      mem_Ioi.mpr ((add_pos_of_pos_of_nonneg hclear (Nat.cast_nonneg N)).trans_le hx.1)
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hc
  let B' := max B 0
  let A := M*B'/β^N
  have hA : 0 ≤ A := by dsimp [A,B']; positivity
  have hout (z : ℂ) (hz : |z.re-o.re| ≤ r) (hy : 1 ≤ |z.im|) :
      ‖F z‖ ≤ A/|z.im|^2 := by
    have hpos : 0 < |z.im| := by linarith
    have hb' : (G z).re+(N:ℝ) ∈ Icc (a+(N:ℝ)) (b+(N:ℝ)) :=
      ⟨by linarith only [(hbox z hz).1], by linarith only [(hbox z hz).2]⟩
    have hc' : Real.Gamma ((G z).re+(N:ℝ)) ≤ B' :=
      (hB (mem_image_of_mem _ hb')).trans (le_max_left _ _)
    have hgi : (G z).im ≠ 0 := by
      rw [(hG z).2]
      exact mul_ne_zero hβ.ne' (abs_pos.mp hpos)
    have habs : |(G z).im| = β*|z.im| := by
      rw [(hG z).2,abs_mul,abs_of_pos hβ]
    have hG' := Nuttall.LimitTwo.norm_Gamma_le_vertical N (hclear.trans_le (hbox z hz).1) hgi
    rw [habs] at hG'
    have hG'' : ‖Complex.Gamma (G z)‖ ≤ B'/(β*|z.im|)^N :=
      hG'.trans (div_le_div_of_nonneg_right hc' (by positivity))
    change ‖K z * Complex.Gamma (G z)‖ ≤ A/|z.im|^2
    rw [norm_mul]
    calc
      _ ≤ (M*|z.im|^n)*(B'/(β*|z.im|)^N) :=
        mul_le_mul (hbound z hz hy) hG'' (norm_nonneg _) (by positivity [show 0 ≤ B' from le_max_right _ _])
      _ = _ := by
        dsimp only [A,N]
        rw [mul_pow, (show |z.im|^(n+2) = |z.im|^n * |z.im|^2 from pow_add _ _ _)]
        field_simp [hβ.ne', hpos.ne']
  exact ⟨hF,A,hA,hout⟩

/-- Every fixed polynomial has a polynomial growth bound on a fixed
vertical strip, with a constant depending on its coefficients. -/
theorem cauchyRay_polynomial_strip_growth (P : Polynomial ℂ) (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, |z.re-a| ≤ r → 1 ≤ |z.im| →
      ‖P.eval z‖ ≤ B*|z.im|^P.natDegree := by
  let L : ℝ := 1+|a|+r
  let N := P.natDegree
  let B : ℝ := ∑ j ∈ Finset.range (N+1), ‖P.coeff j‖*L^j
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨B,hB,?_⟩
  intro z hz hy
  have hr' : |z.re| ≤ |a|+r := by
    have H := abs_add_le a (z.re-a)
    rw [show a+(z.re-a)=z.re by ring] at H
    linarith only [H,hz]
  have hZ : ‖z‖ ≤ L*|z.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    have h := mul_le_mul_of_nonneg_left hy
      (show 0 ≤ |a|+r from add_nonneg (abs_nonneg _) hr)
    dsimp [L]
    nlinarith only [h, hr']
  rw [P.eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  rw [show B*|z.im|^P.natDegree =
    ∑ j ∈ Finset.range (N+1), (‖P.coeff j‖*L^j)*|z.im|^N by
      exact Finset.sum_mul ..]
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_mul,norm_pow]
  have hj' : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  calc
    _ ≤ ‖P.coeff j‖*(L*|z.im|)^j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hZ j) (norm_nonneg _)
    _ = (‖P.coeff j‖*L^j)*|z.im|^j := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy hj') (by positivity)

/-- The non-Gamma factor for a fixed polynomial and the actual
unshifted Mellin Dirichlet series. The normalization is any fixed k. -/
private def cauchyRay_mellinNonGamma (D : ℂ → ℂ) (Q : Polynomial ℂ) (k : ℂ) (q : ℕ) (d τ : ℝ) (w : ℂ) :=
  k*Q.eval w*((Real.pi : ℂ)^(-((d:ℂ)*w+1)/4) *
    D ((d:ℂ)*w) * (((d:ℂ)*w)⁻¹)^(2*q) * Complex.exp (-((d:ℂ)*w)*(τ:ℂ)))

/-- This is the actual Mellin density used by the moment-cancellation
residual in §7, up to multiplication by its fixed normalization k.
Both banks of each oriented vertical ray lie in the same fixed strip. -/
theorem cauchyRay_mellinShape_weighted_strip (D : ℂ → ℂ) (P : Polynomial ℂ)
    (p q : ℕ) (k : ℂ) (τ : ℝ) {o : ℂ} {d r : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hc : 1 < d*(o.re-r))
    (hDa : AnalyticOnNhd ℂ D {z : ℂ | 1 < z.re})
    (hDb : ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, d*(o.re-r) ≤ z.re → ‖D z‖ ≤ B) :
    let F (w : ℂ) := k*(w^p*P.eval w) * (((d:ℂ)*w-1)/8 *
      Complex.Gamma (((d:ℂ)*w+5)/4) * (Real.pi:ℂ)^(-((d:ℂ)*w+1)/4) *
      D ((d:ℂ)*w) * (((d:ℂ)*w)⁻¹)^(2*q)) * Complex.exp (-((d:ℂ)*w)*(τ:ℂ))
    AnalyticOnNhd ℂ F {z : ℂ | |z.re-o.re| ≤ r} ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, |z.re-o.re| ≤ r → 1 ≤ |z.im| → ‖F z‖ ≤ A/|z.im|^2 := by
  let Q : Polynomial ℂ :=
    Polynomial.X^p * P * (Polynomial.C ((d:ℂ)/8)*Polynomial.X-Polynomial.C (1/8))
  let Z (z : ℂ) := (d:ℂ)*z
  let S := {z : ℂ | |z.re-o.re| ≤ r}
  let U := {z : ℂ | 1 < (Z z).re}
  have hzre (z : ℂ) : (Z z).re = d*z.re := by simp [Z, Complex.mul_re]
  have hbox (z : ℂ) (hz : z ∈ S) : z.re ∈ Icc (o.re-r) (o.re+r) := by
    obtain ⟨hl,hu⟩ := abs_le.mp (show |z.re-o.re| ≤ r from hz)
    exact ⟨by linarith only [hl],by linarith only [hu]⟩
  have hsub : S ⊆ U := by
    intro z hz
    have H := mul_le_mul_of_nonneg_left (hbox z hz).1 hd.le
    change 1 < (Z z).re
    rw [hzre]
    exact hc.trans_le H
  have hZc : Continuous Z := by unfold Z; fun_prop
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp hZc)
  have hZdiff (z : ℂ) : DifferentiableAt ℂ Z z := by unfold Z; fun_prop
  have hpi : Differentiable ℂ (fun z : ℂ => (Real.pi : ℂ)^(-(Z z+1)/4)) := by
    simp_rw [Complex.cpow_def_of_ne_zero (show (Real.pi:ℂ) ≠ 0 from
      Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)]
    unfold Z
    fun_prop
  have hExp : Differentiable ℂ (fun z : ℂ => Complex.exp (-(Z z)*(τ:ℂ))) := by
    unfold Z
    fun_prop
  let K := cauchyRay_mellinNonGamma D Q k q d τ
  have hKa : AnalyticOnNhd ℂ K S := by
    refine (DifferentiableOn.analyticOnNhd ?_ hU).mono hsub
    intro z hz
    have hz' : 1 < (Z z).re := hz
    have hne : Z z ≠ 0 := by
      intro he
      norm_num [he] at hz'
    have hDZ := (hDa (Z z) hz').differentiableAt.comp z (hZdiff z)
    have hI := ((hZdiff z).inv hne).pow (2*q)
    have hQ : DifferentiableAt ℂ (fun z => Q.eval z) z := Q.differentiableAt
    have hk : DifferentiableAt ℂ (fun _ : ℂ => k) z := differentiableAt_const k
    exact ((hk.mul hQ).mul
      ((((hpi z).mul hDZ).mul hI).mul (hExp z))).differentiableWithinAt
  obtain ⟨BQ,hBQ,hQ⟩ := cauchyRay_polynomial_strip_growth Q o.re hr.le
  obtain ⟨BZ,hBZ,hZd⟩ := hDb
  let G (x : ℝ) := Real.exp (Real.log Real.pi*(-(d*x+1)/4)+(-d*x)*τ)
  have hGc : Continuous G := by unfold G; fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := o.re-r) (b := o.re+r)).bddAbove_image hGc.continuousOn
  let BG := max B 0
  have hBG : 0 ≤ BG := le_max_right _ _
  let M := ‖k‖*BQ*BG*BZ
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hK (z : ℂ) (hz : |z.re-o.re| ≤ r) (hy : 1 ≤ |z.im|) :
      ‖K z‖ ≤ M*|z.im|^Q.natDegree := by
    have hπE : ‖(Real.pi : ℂ)^(-(Z z+1)/4)‖ * ‖Complex.exp (-(Z z)*(τ:ℂ))‖ = G z.re := by
      have hπ : (-(Z z+1)/4 : ℂ).re = -(d*z.re+1)/4 := by
        rw [show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.neg_re,
          Complex.add_re,Complex.one_re,hzre]
      have hE : (-Z z*(τ:ℂ)).re = -d*z.re*τ := by
        simp only [Complex.mul_re,Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,
          mul_zero,sub_zero,hzre]
        ring
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, hπ, Real.rpow_def_of_pos Real.pi_pos,
        Complex.norm_exp,hE, ← Real.exp_add]
    have hGE : G z.re ≤ BG := (hB (mem_image_of_mem _ (hbox z hz))).trans (le_max_left _ _)
    have hZd' : ‖D (Z z)‖ ≤ BZ := hZd _ (by
      rw [hzre]; exact mul_le_mul_of_nonneg_left (hbox z hz).1 hd.le)
    have hZU : 1 < (Z z).re := hsub hz
    have hZn : 1 ≤ ‖Z z‖ := hZU.le.trans ((abs_re_le_norm _).trans' (le_abs_self _))
    have hI' : ‖(Z z)⁻¹ ^ (2*q)‖ ≤ 1 := by
      rw [norm_pow, norm_inv]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hZn)
    have hKeq : ‖K z‖ = ‖k‖*‖Q.eval z‖*
        (G z.re*‖D (Z z)‖*‖(Z z)⁻¹^(2*q)‖) := by
      change ‖k*Q.eval z*((Real.pi:ℂ)^(-(Z z+1)/4)*D (Z z)*
        (Z z)⁻¹^(2*q)*Complex.exp (-(Z z)*(τ:ℂ)))‖ = _
      simp only [norm_mul, ← hπE]
      ring
    rw [hKeq]
    have hGZ : G z.re*‖D (Z z)‖ ≤ BG*BZ :=
      mul_le_mul hGE hZd' (norm_nonneg _) hBG
    have hGZ' : (G z.re*‖D (Z z)‖)*‖(Z z)⁻¹^(2*q)‖ ≤ BG*BZ :=
      (mul_le_mul_of_nonneg_left hI' (by dsimp [G]; positivity)).trans_eq (mul_one _) |>.trans hGZ
    calc
      _ ≤ (‖k‖*(BQ*|z.im|^Q.natDegree))*(BG*BZ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hQ z hz hy) (norm_nonneg _))
          hGZ' (by positivity) (by positivity)
      _ = _ := by dsimp [M]; ring
  have hΓ := cauchyRayPhysicalGamma_strip_bound (o := o) (α := 5/4) (β := d/4) hM
    (by positivity) (by nlinarith only [hc]) hKa hK
  have he (z : ℂ) :
      k*(z^p*P.eval z) * (((d:ℂ)*z-1)/8 * Complex.Gamma (((d:ℂ)*z+5)/4) *
        (Real.pi:ℂ)^(-((d:ℂ)*z+1)/4) * D ((d:ℂ)*z) * (((d:ℂ)*z)⁻¹)^(2*q)) *
          Complex.exp (-((d:ℂ)*z)*(τ:ℂ)) =
        K z*Complex.Gamma (((d/4 : ℝ):ℂ)*z+(5/4:ℝ)) := by
    unfold K cauchyRay_mellinNonGamma Q
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_C,Complex.ofReal_div,Complex.ofReal_ofNat]
    rw [show (d:ℂ)/4*z+5/4 = ((d:ℂ)*z+5)/4 by ring]
    ring
  simp_rw [he]
  exact hΓ

private def cauchyRay_mellinZMajorant (c : ℝ) (n : ℕ) : ℝ :=
  ((n+1 : ℕ):ℝ)^(-(1+c)/2)

private theorem cauchyRay_mellinZMajorant_summable {c : ℝ} (hc : 1 < c) :
    Summable (cauchyRay_mellinZMajorant c) :=
  (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.mpr (by linarith))

private theorem cauchyRay_mellinZMajorant_bound {c : ℝ} {z : ℂ}
    (hz : c ≤ z.re) (n : ℕ) : ‖((n+1:ℕ):ℂ)^(-(1+z)/2)‖ ≤ cauchyRay_mellinZMajorant c n := by
  unfold cauchyRay_mellinZMajorant
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos n)
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.neg_re,Complex.add_re,Complex.one_re]
  linarith

/-- Uniform boundedness for fixed strict real clearance. Unlike a
single-line bound, the same constant works on the whole half-plane
to its right, including any fixed Cauchy disk in this half-plane. -/
theorem cauchyRay_mellinZ_rightHalfPlane_bound {c : ℝ} (hc : 1 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, c ≤ z.re → ‖∑' n : ℕ, ((n+1:ℕ):ℂ)^(-(1+z)/2)‖ ≤ B := by
  let G := cauchyRay_mellinZMajorant c
  have hG : Summable G := cauchyRay_mellinZMajorant_summable hc
  refine ⟨∑' n, G n, tsum_nonneg (fun _ => by dsimp [G,cauchyRay_mellinZMajorant]; positivity), ?_⟩
  intro z hz
  have hn : ∀ n : ℕ, ‖((n+1:ℕ):ℂ)^(-(1+z)/2)‖ ≤ G n := cauchyRay_mellinZMajorant_bound hz
  have hf : Summable (fun n => ((n+1:ℕ):ℂ)^(-(1+z)/2)) := hG.of_norm_bounded hn
  exact (norm_tsum_le_tsum_norm hf.norm).trans (hf.norm.tsum_le_tsum hn hG)

/-- The actual full theta Dirichlet series, with no replacement by its
first terms, is analytic in the open half-plane used by the Mellin ray. -/
theorem cauchyRay_mellinZ_analyticOnNhd :
    AnalyticOnNhd ℂ (fun z => ∑' n : ℕ, ((n+1:ℕ):ℂ)^(-(1+z)/2)) {z : ℂ | 1 < z.re} := by
  intro z hz
  let c : ℝ := (1+z.re)/2
  let U := {w : ℂ | c < w.re}
  have hz' : 1 < z.re := hz
  have hc : 1 < c := by dsimp [c]; linarith only [hz']
  have hzU : z ∈ U := by dsimp [U,c]; linarith only [hz']
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have ht (n : ℕ) : Differentiable ℂ (fun z : ℂ => ((n+1:ℕ):ℂ)^(-(1+z)/2)) := by
    simp_rw [Complex.cpow_def_of_ne_zero (show ((n+1:ℕ):ℂ) ≠ 0 from by exact_mod_cast Nat.succ_ne_zero n)]
    fun_prop
  have H := Complex.differentiableOn_tsum_of_summable_norm
    (cauchyRay_mellinZMajorant_summable hc) (fun n => (ht n).differentiableOn (s := U)) hU
    (fun n w hw => cauchyRay_mellinZMajorant_bound (show c < w.re from hw).le n)
  exact (H.analyticOnNhd hU) z hzU

set_option maxHeartbeats 1000000 in
/-- The full raw density: use all positive theta modes, exactly the
Gamma factor in §4 and the polynomial of the §7 residual. The fixed k
is d/K_q for the repository's `scaledMellinWeight`. -/
theorem cauchyRay_mellinRaw_weighted_strip (P : Polynomial ℂ)
    (p q : ℕ) (k : ℂ) (τ : ℝ) {o : ℂ} {d r : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hc : 1 < d*(o.re-r)) :
    let D (z : ℂ) := ∑' n : ℕ, ((n+1:ℕ):ℂ)^(-(1+z)/2)
    let F (w : ℂ) := k*(w^p*P.eval w) * (((d:ℂ)*w-1)/8 *
      Complex.Gamma (((d:ℂ)*w+5)/4) * (Real.pi:ℂ)^(-((d:ℂ)*w+1)/4) *
      D ((d:ℂ)*w) * (((d:ℂ)*w)⁻¹)^(2*q)) * Complex.exp (-((d:ℂ)*w)*(τ:ℂ))
    AnalyticOnNhd ℂ F {z : ℂ | |z.re-o.re| ≤ r} ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, |z.re-o.re| ≤ r → 1 ≤ |z.im| → ‖F z‖ ≤ A/|z.im|^2 :=
  cauchyRay_mellinShape_weighted_strip
    (fun z : ℂ => ∑' n : ℕ, ((n+1:ℕ):ℂ)^(-(1+z)/2)) P p q k τ hd hr hc
    cauchyRay_mellinZ_analyticOnNhd (cauchyRay_mellinZ_rightHalfPlane_bound hc)

end
end Nuttall.DeficitI
