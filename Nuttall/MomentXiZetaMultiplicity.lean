import Nuttall.MomentXiComplexSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

namespace Nuttall

open Complex Filter
open scoped ComplexConjugate Topology

private theorem analyticAt_riemannZeta_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    AnalyticAt ℂ riemannZeta s :=
  analyticOn_riemannZeta s (by simpa only [Set.mem_compl_iff,Set.mem_singleton_iff] using hs)

private theorem stripNeZeroOne {s : ℂ} (h₀ : 0<s.re) (h₁ : s.re<1) : s≠0 ∧ s≠1 := by
  constructor
  · intro hs
    rw [hs,zero_re] at h₀
    exact (lt_irrefl 0 h₀)
  · intro hs
    rw [hs,one_re] at h₁
    exact (lt_irrefl 1 h₁)

private noncomputable def zetaXiUnit (z : ℂ) : ℂ :=
  (Gammaℝ z)⁻¹ * (2/(z*(z-1)))

private theorem zetaXiUnit_analyticAt {s : ℂ} (h₀ : 0<s.re) (h₁ : s.re<1) :
    AnalyticAt ℂ zetaXiUnit s := by
  obtain ⟨hs₀,hs₁⟩ := stripNeZeroOne h₀ h₁
  have ha : AnalyticAt ℂ (fun z : ℂ => (Gammaℝ z)⁻¹) s :=
    differentiable_Gammaℝ_inv.analyticAt s
  have hb : AnalyticAt ℂ (fun z : ℂ => z*(z-1)) s := by fun_prop
  exact ha.mul ((analyticAt_const (v:= (2:ℂ))).div hb
    (mul_ne_zero hs₀ (sub_ne_zero.mpr hs₁)))

private theorem zetaXiUnit_ne_zero {s : ℂ} (h₀ : 0<s.re) (h₁ : s.re<1) :
    zetaXiUnit s ≠ 0 := by
  obtain ⟨hs₀,hs₁⟩ := stripNeZeroOne h₀ h₁
  exact mul_ne_zero (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos h₀))
    (div_ne_zero (by norm_num) (mul_ne_zero hs₀ (sub_ne_zero.mpr hs₁)))

private theorem riemannZeta_eq_unit_mul_xi {s : ℂ} (h₀ : 0<s.re) (h₁ : s.re<1) :
    riemannZeta s = zetaXiUnit s * riemannXiRegularized s := by
  obtain ⟨hs₀,hs₁⟩ := stripNeZeroOne h₀ h₁
  rw [zetaXiUnit,riemannXiRegularized_eq_completed _ hs₀ hs₁,riemannZeta_def_of_ne_zero hs₀]
  have hD := mul_ne_zero hs₀ (sub_ne_zero.mpr hs₁)
  have hG := Gammaℝ_ne_zero_of_re_pos h₀
  field_simp [hD,hG]
  <;> ring

/-- The nonvanishing analytic completion factor does not change order
in the open critical strip, including at a multiple zero. -/
theorem analyticOrderAt_riemannZeta_eq_xi {s : ℂ} (h₀ : 0<s.re) (h₁ : s.re<1) :
    analyticOrderAt riemannZeta s = analyticOrderAt riemannXiRegularized s := by
  have hL : ∀ᶠ z in 𝓝 s, 0<z.re := (isOpen_lt continuous_const continuous_re).mem_nhds h₀
  have hR : ∀ᶠ z in 𝓝 s, z.re<1 := (isOpen_lt continuous_re continuous_const).mem_nhds h₁
  have hE : riemannZeta =ᶠ[𝓝 s] (zetaXiUnit * riemannXiRegularized) := by
    filter_upwards [hL,hR] with z hz₀ hz₁
    exact riemannZeta_eq_unit_mul_xi hz₀ hz₁
  rw [analyticOrderAt_congr hE,analyticOrderAt_mul (zetaXiUnit_analyticAt h₀ h₁)
      (analyticAt_riemannXiRegularized s),
    (zetaXiUnit_analyticAt h₀ h₁).analyticOrderAt_eq_zero.mpr
      (zetaXiUnit_ne_zero h₀ h₁),zero_add]

private theorem iteratedDeriv_riemannZeta_conj (n : ℕ) :
    iteratedDeriv n riemannZeta = conj ∘ iteratedDeriv n riemannZeta ∘ conj := by
  induction n with
  | zero =>
      simp only [iteratedDeriv_zero]
      funext s
      simp [riemannZeta_conj]
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact (congrArg deriv ih).trans deriv_conj_conj

theorem analyticOrderAt_riemannZeta_conj {s : ℂ} (hs : s≠1) :
    analyticOrderAt riemannZeta (conj s) = analyticOrderAt riemannZeta s := by
  have hc : conj s≠1 := by
    intro he
    exact hs (by simpa using congrArg (conj : ℂ → ℂ) he)
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticAt_riemannZeta_of_ne_one hc),
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticAt_riemannZeta_of_ne_one hs)]
  apply forall_congr'
  intro k
  apply imp_congr_right
  intro _
  have he := congrFun (iteratedDeriv_riemannZeta_conj k) (conj s)
  change iteratedDeriv k riemannZeta (conj s) =
    conj (iteratedDeriv k riemannZeta (conj (conj s))) at he
  rw [he]
  simp

theorem analyticOrderAt_xi_one_sub (s : ℂ) :
    analyticOrderAt riemannXiRegularized (1-s) = analyticOrderAt riemannXiRegularized s := by
  let g : ℂ → ℂ := fun z => 1-z
  have hg : AnalyticAt ℂ g s := by dsimp [g]; fun_prop
  have hd : HasDerivAt g (-1) s := by
    exact (hasDerivAt_id s).const_sub (1:ℂ)
  have hgd : deriv g s ≠ 0 := by rw [hd.deriv]; norm_num
  have he : riemannXiRegularized ∘ g = riemannXiRegularized :=
    funext riemannXiRegularized_one_sub
  exact (analyticOrderAt_comp_of_deriv_ne_zero hg hgd).symm.trans (by rw [he])

/-- Reflection in the critical line preserves the full zeta
multiplicity, not just membership of the zero set. -/
theorem analyticOrderAt_riemannZeta_reflect {s : ℂ} (h₀ : 0<s.re) (h₁ : s.re<1) :
    analyticOrderAt riemannZeta (1-conj s) = analyticOrderAt riemannZeta s := by
  have hc₀ : 0<(conj s).re := by simpa using h₀
  have hc₁ : (conj s).re<1 := by simpa using h₁
  have hr₀ : 0<(1-conj s).re := by simp only [sub_re,one_re,conj_re]; linarith
  have hr₁ : (1-conj s).re<1 := by simp only [sub_re,one_re,conj_re]; linarith
  rw [analyticOrderAt_riemannZeta_eq_xi hr₀ hr₁,analyticOrderAt_xi_one_sub,
    ← analyticOrderAt_riemannZeta_eq_xi hc₀ hc₁,
    analyticOrderAt_riemannZeta_conj (stripNeZeroOne h₀ h₁).2]

/-- The nonzero derivative of the centered square map gives the same
multiplicity in the squared variable used by the zero product. -/
theorem analyticOrderAt_squareSeries_eq_riemannZeta {s : ℂ}
    (h₀ : 0<s.re) (h₁ : s.re<1) (hs : s≠1/2) :
    analyticOrderAt xiIntegralSquaredSeries.sum ((s-1/2)^2) =
      analyticOrderAt riemannZeta s := by
  let g : ℂ → ℂ := fun z => (z-1/2)^2
  have hg : AnalyticAt ℂ g s := by dsimp [g]; fun_prop
  have hd : HasDerivAt g (2*(s-1/2)) s := by
    convert ((hasDerivAt_id s).sub_const (1/2:ℂ)).pow 2 using 1 <;>
      first | rfl | simp [g] | (funext x; rfl)
  have hgd : deriv g s ≠ 0 := by
    rw [hd.deriv]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hs)
  have he : xiIntegralSquaredSeries.sum ∘ g = riemannXiRegularized := by
    funext z
    change xiIntegralSquaredSeries.sum ((z-1/2)^2) = riemannXiRegularized z
    rw [xiIntegralSquaredSeries_eq_centered,show (1/2:ℂ)+(z-1/2)=z by ring]
  change analyticOrderAt xiIntegralSquaredSeries.sum (g s) =
    analyticOrderAt riemannZeta s
  rw [← analyticOrderAt_comp_of_deriv_ne_zero hg hgd,he,
    analyticOrderAt_riemannZeta_eq_xi h₀ h₁]

/-- In the upper half-plane the centered square does not identify
two different zeros. Its two possible inputs have opposite heights. -/
theorem centeredSquare_injOn_upper :
    Set.InjOn (fun s : ℂ => (s-1/2)^2) {s | 0<s.im} := by
  intro s hs t ht he
  change 0<s.im at hs
  change 0<t.im at ht
  change (s-(1/2:ℂ))^2 = (t-(1/2:ℂ))^2 at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · exact sub_left_inj.mp h
  · have H := congrArg Complex.im h
    simp only [sub_im,div_ofNat_im,one_im,neg_im] at H
    linarith only [hs,ht,H]

#print axioms analyticOrderAt_riemannZeta_reflect
#print axioms analyticOrderAt_squareSeries_eq_riemannZeta

end Nuttall
