import Nuttall.DeficitIISaddleTransitionRoot
import Nuttall.DeficitIISaddlePhasePeriod
import Nuttall.DeficitIISaddleSecondDerivative
import Nuttall.DeficitIILiteralMassBudget
import Nuttall.DeficitIISaddleTransitionMass
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology Filter ComplexConjugate

noncomputable section

/-- Differentiate the literal C18 lift.
The full period is retained, and disappears
under differentiation.

No assumption about the sign of the Hessian. -/
theorem c20_literal_lift_jets
    (S Phi H : ℂ → ℂ)
    (A z c : ℂ)
    (lam : ℝ)
    (hz : z ≠ 0)
    (hH : AnalyticAt ℂ H (z^2))
    (hS : ∀ᶠ v in 𝓝 z,
      AnalyticAt ℂ S (A+I*v^2))
    (hPhi : ∀ᶠ v in 𝓝 z,
      HasDerivAt Phi
        (2*I*v^2*H (v^2)) v)
    (hLift :
      (fun v => S (A+I*v^2)) =ᶠ[𝓝 z]
        (fun v =>
          Phi v-c*(A+I*v^2)+c18Period lam)) :

    deriv S (A+I*z^2) =
      tempoSaddleMap H z-c ∧

    deriv (deriv S) (A+I*z^2) =
      (H (z^2)+2*z^2*deriv H (z^2)) /
        (2*I*z) := by

  have hN :
      ({(0 : ℂ)}ᶜ : Set ℂ) ∈ 𝓝 z :=
    isOpen_compl_singleton.mem_nhds
      (by simpa using hz)

  have hRate :
      ∀ᶠ v in 𝓝 z,
        deriv S (A+I*v^2) =
          tempoSaddleMap H v-c := by

    filter_upwards [
      hLift.eventuallyEq_nhds,
      hS,hPhi,hN]
      with v he ha hp hv

    have hv0 : v ≠ 0 := by
      simpa using hv

    have hW :
        HasDerivAt
          (fun t : ℂ => A+I*t^2)
          (2*I*v) v := by
      convert
        (((hasDerivAt_pow 2 v).const_mul I).
          const_add A)
        using 1 <;> ring

    have hd₁ :=
      ha.differentiableAt.hasDerivAt.comp v hW

    have hd₂ :=
      ((hp.sub (hW.const_mul c)).
        add_const (c18Period lam)).
          congr_of_eventuallyEq he

    have H :=
      hd₁.unique hd₂

    have hn : 2*I*v ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero
          (by norm_num) Complex.I_ne_zero)
        hv0

    apply mul_right_cancel₀ hn
    rw [H]
    unfold tempoSaddleMap
    ring

  have ha :
      AnalyticAt ℂ S (A+I*z^2) :=
    hS.self_of_nhds

  exact ⟨hRate.self_of_nhds,
    tempoSaddle_second_derivative
      H (deriv S) A z c
      (deriv (deriv S) (A+I*z^2))
      hz hH
      ha.deriv.differentiableAt.hasDerivAt
      hRate⟩

/-- Uniform real Hessian bound on the actual
fourth-quadrant lift, not only at the saddle. -/
theorem c20_hessian_lower
    (H : ℂ → ℂ)
    (z κ : ℂ)
    (e K M C D : ℝ)
    (he : 0 < e)
    (hK : 0 < K)
    (hM : 0 ≤ M)
    (hx : 0 < z.re)
    (hy : z.im ≤ 0)
    (hxy : |z.im| ≤ z.re)
    (hz : ‖z‖ ≤ K*e)

    (hlocal :
      ‖H (z^2)-H 0‖ ≤ M*‖z^2‖)
    (hder :
      ‖deriv H (z^2)‖ ≤ M)

    (hcenter :
      ‖H 0-1‖ ≤ C*e)
    (him :
      |(H 0).im-e| ≤ D*e^2)

    (hsmallRe :
      C*e+3*M*K^2*e^2 ≤ 1)
    (hsmallIm :
      (D+3*M*K^2)*e ≤ 1/2)

    (hκ :
      κ =
        (H (z^2)+2*z^2*deriv H (z^2)) /
          (2*I*z)) :

    1/(8*K) ≤ κ.re := by

  let J := H (z^2)+2*z^2*deriv H (z^2)

  have hterm :
      ‖2*z^2*deriv H (z^2)‖ ≤
        2*M*‖z^2‖ := by

    simp only [norm_mul]
    norm_num

    calc
      _ ≤ 2*‖z^2‖*M :=
        mul_le_mul_of_nonneg_left
          hder (by positivity)
      _ = _ := by ring

  have hJ :
      ‖J-H 0‖ ≤ 3*M*K^2*e^2 := by

    have heq :
        J-H 0 =
          (H (z^2)-H 0)+
            2*z^2*deriv H (z^2) := by
      unfold J
      ring

    rw [heq]

    calc
      _ ≤ ‖H (z^2)-H 0‖+
            ‖2*z^2*deriv H (z^2)‖ :=
        norm_add_le _ _
      _ ≤ M*‖z^2‖+2*M*‖z^2‖ :=
        add_le_add hlocal hterm
      _ = 3*M*‖z‖^2 := by
        rw [norm_pow]
        ring
      _ ≤ 3*M*(K*e)^2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀
            (norm_nonneg z) hz 2)
          (by positivity)
      _ = _ := by ring

  have hRe :=
    (Complex.abs_re_le_norm
      (J-H 0)).trans hJ

  have hIm :=
    (Complex.abs_im_le_norm
      (J-H 0)).trans hJ

  have hC :=
    (Complex.abs_re_le_norm
      (H 0-1)).trans hcenter

  simp only [Complex.sub_re,
    Complex.one_re] at hRe hC

  rw [Complex.sub_im] at hIm

  have hJre : 0 ≤ J.re := by
    linarith only [
      (abs_le.mp hRe).1,
      (abs_le.mp hC).1,
      hsmallRe]

  have hJim : e/2 ≤ J.im := by

    have hs :=
      mul_le_mul_of_nonneg_right
        hsmallIm he.le

    nlinarith only [
      (abs_le.mp hIm).1,
      (abs_le.mp him).1,hs]

  have hz0 : z ≠ 0 := by
    intro H
    simp [H] at hx

  have hn : 2*I*z ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (by norm_num) Complex.I_ne_zero)
      hz0

  have hEq :
      κ*(2*I*z) = J :=
    (eq_div_iff hn).mp hκ

  have hraw :=
    congrArg
      (fun w : ℂ => (w*conj z).im)
      hEq

  have hre :
      κ.re*(2*(z.re^2+z.im^2)) =
        J.im*z.re-J.re*z.im := by

    simp [Complex.mul_re,
      Complex.mul_im] at hraw

    nlinarith only [hraw]

  have hX : z.re ≤ K*e :=
    (Complex.re_le_norm z).trans hz

  have hY2 :
      z.im^2 ≤ z.re^2 := by

    simpa only [sq_abs] using
      pow_le_pow_left₀
        (abs_nonneg z.im) hxy 2

  have hSize :
      z.re^2+z.im^2 ≤ 2*K*e*z.re := by

    have H :=
      mul_le_mul_of_nonneg_right hX hx.le

    nlinarith only [H,hY2]

  have hNum :
      e*z.re/2 ≤
        J.im*z.re-J.re*z.im := by

    have H :=
      mul_le_mul_of_nonneg_right hJim hx.le

    have H' :=
      mul_nonpos_of_nonneg_of_nonpos hJre hy

    linarith only [H,H']

  have hRatio :
      (1/(8*K))*
        (2*(z.re^2+z.im^2)) ≤
          e*z.re/2 := by

    calc
      _ ≤ (1/(8*K))*(2*(2*K*e*z.re)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            hSize (by norm_num))
          (by positivity)
      _ = _ := by
        field_simp [hK.ne'] <;> ring

  have hpos :
      0 < 2*(z.re^2+z.im^2) := by
    exact mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg
        (pow_pos hx 2) (sq_nonneg _))

  apply le_of_mul_le_mul_right _ hpos
  rw [hre]
  exact hRatio.trans hNum

/-- Integrate uniform negative curvature
on both sides of the actual stationary point. -/
theorem c20_quadratic_drop
    (f f₁ f₂ : ℝ → ℝ)
    (l r a c : ℝ)
    (ha : a ∈ Icc l r)
    (hc : 0 < c)
    (hstat : f₁ a = 0)
    (hd₁ : ∀ y ∈ Icc l r,
      HasDerivAt f (f₁ y) y)
    (hd₂ : ∀ y ∈ Icc l r,
      HasDerivAt f₁ (f₂ y) y)
    (hcurv : ∀ y ∈ Icc l r,
      f₂ y ≤ -c) :

    ∀ y ∈ Icc l r,
      f y ≤ f a-c/2*(y-a)^2 := by

  let g (y : ℝ) := f₁ y+c*(y-a)
  let Q (y : ℝ) := f y+c/2*(y-a)^2

  have hg (y : ℝ) (hy : y ∈ Icc l r) :
      HasDerivAt g (f₂ y+c) y := by
    simpa [g] using
      (hd₂ y hy).add
        (((hasDerivAt_id' y).sub_const a).
          const_mul c)

  have hanti : AntitoneOn g (Icc l r) := by

    apply antitoneOn_of_deriv_nonpos
      (convex_Icc l r)
      (fun y hy =>
        (hg y hy).continuousAt.continuousWithinAt)
      (fun y hy =>
        (hg y (interior_subset hy)).
          differentiableAt.differentiableWithinAt)

    intro y hy
    rw [(hg y (interior_subset hy)).deriv]
    linarith only [
      hcurv y (interior_subset hy)]

  have hga : g a = 0 := by
    simp [g,hstat]

  have hQ (y : ℝ) (hy : y ∈ Icc l r) :
      HasDerivAt Q (g y) y := by

    convert
      (hd₁ y hy).add
        ((((hasDerivAt_id' y).sub_const a).
          pow 2).const_mul (c/2))
      using 1 <;> simp [Q,g] <;> ring

  have hL : Icc l a ⊆ Icc l r :=
    fun y hy => ⟨hy.1,hy.2.trans ha.2⟩

  have hR : Icc a r ⊆ Icc l r :=
    fun y hy => ⟨ha.1.trans hy.1,hy.2⟩

  have hmL : MonotoneOn Q (Icc l a) := by

    apply monotoneOn_of_deriv_nonneg
      (convex_Icc l a)
      (fun y hy =>
        (hQ y (hL hy)).
          continuousAt.continuousWithinAt)
      (fun y hy =>
        (hQ y (hL (interior_subset hy))).
          differentiableAt.differentiableWithinAt)

    intro y hy
    have hy' := interior_subset hy
    rw [(hQ y (hL hy')).deriv]
    simpa [hga] using
      hanti (hL hy') ha hy'.2

  have hmR : AntitoneOn Q (Icc a r) := by

    apply antitoneOn_of_deriv_nonpos
      (convex_Icc a r)
      (fun y hy =>
        (hQ y (hR hy)).
          continuousAt.continuousWithinAt)
      (fun y hy =>
        (hQ y (hR (interior_subset hy))).
          differentiableAt.differentiableWithinAt)

    intro y hy
    have hy' := interior_subset hy
    rw [(hQ y (hR hy')).deriv]
    simpa [hga] using
      hanti ha (hR hy') hy'.1

  intro y hy

  have HH : Q y ≤ Q a := by
    by_cases h : y ≤ a
    · exact hmL ⟨hy.1,h⟩
        ⟨ha.1,le_rfl⟩ h
    · have h' : a ≤ y :=
        le_of_not_ge h
      exact hmR ⟨le_rfl,ha.2⟩
        ⟨h',hy.2⟩ h'

  simp only [Q,sub_self,pow_zero,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    mul_zero,add_zero] at HH

  linarith only [HH]

/-- Apply the preceding result to the real part
of the literal complex action on a vertical. -/
theorem c20_vertical_drop
    (S : ℂ → ℂ)
    (x l r a K : ℝ)
    (hK : 0 < K)
    (ha : a ∈ Icc l r)

    (hstat :
      deriv S (cartPoint x a) = 0)

    (hS : ∀ y ∈ Icc l r,
      AnalyticAt ℂ S (cartPoint x y))

    (hcurv : ∀ y ∈ Icc l r,
      1/(8*K) ≤
        (deriv (deriv S)
          (cartPoint x y)).re) :

    ∀ y ∈ Icc l r,
      (S (cartPoint x y)).re ≤
        (S (cartPoint x a)).re -
          (y-a)^2/(16*K) := by

  let W (z : ℂ) := (x : ℂ)+I*z
  let f (y : ℝ) := (S (cartPoint x y)).re
  let f₁ (y : ℝ) :=
    (deriv S (cartPoint x y)*I).re
  let f₂ (y : ℝ) :=
    -(deriv (deriv S) (cartPoint x y)).re

  have hw (y : ℝ) :
      HasDerivAt W I (y : ℂ) := by
    convert
      (((hasDerivAt_id' (y : ℂ)).
        const_mul I).const_add (x : ℂ))
      using 1 <;> simp [W] <;> ring

  have hd₁ (y : ℝ) (hy : y ∈ Icc l r) :
      HasDerivAt f (f₁ y) y := by

    have hh :=
      ((hS y hy).differentiableAt.hasDerivAt.
        comp (y : ℂ) (hw y)).real_of_complex

    simpa [f,f₁,W,cartPoint] using hh

  have hd₂ (y : ℝ) (hy : y ∈ Icc l r) :
      HasDerivAt f₁ (f₂ y) y := by

    have hh :=
      (((hS y hy).deriv.
        differentiableAt.hasDerivAt.
          comp (y : ℂ) (hw y)).
            mul_const I).real_of_complex

    simpa [f₁,f₂,W,cartPoint,
      Complex.mul_re,Complex.mul_im] using hh

  have H :=
    c20_quadratic_drop
      f f₁ f₂ l r a (1/(8*K))
      ha (by positivity)
      (by simp [f₁,hstat])
      hd₁ hd₂
      (fun y hy => neg_le_neg (hcurv y hy))

  intro y hy

  convert H y hy using 1 <;>
    dsimp [f] <;> ring

/-- Both signs of the actual exterior vertical.
This is the zero-coordinate density identity
from C19; no Gaussian integral is evaluated. -/
theorem c20_signed_density_norm
    (q : ℕ)
    (e b x y : ℝ)
    (χ : ℝ → ℝ)
    (G : ℂ → ℂ)
    (ell : ℂ)
    (hb : 0 ≤ b)
    (hlo : χ (-b)+e^6 ≤ x)
    (hhi : χ b+e^6 ≤ x)
    (hy : b < |y|) :

    let w := cartPoint x y
    let φ := c14Phase e G ell

    ‖c14GlobalDensity q e b x χ G ell y‖ =
      (‖c12Normalizer‖ *
        ‖c13Amplitude q e w 0‖) *
      Real.exp ((q : ℝ)*
        (c13Action e φ w).re) := by

  intro w φ

  have hpt :=
    correctionPoint_eq_vertical_outside
      hb hlo hhi hy

  have ht :=
    c14_exterior_deriv_zero hb hlo hhi hy

  have he :
      c14GlobalDensity q e b x χ G ell y =
        c13Density q e φ w 0 := by

    simp only [
      c14GlobalDensity,tempoContourDensity,
      ht,Complex.ofReal_zero,zero_add,
      hpt,c14_weight_eq,c13Density,
      c13Vertical,mul_zero,add_zero,w,φ]

  have hF :
      c13Density q e φ w 0 =
        (c12Normalizer *
          Complex.exp
            ((q : ℂ)*c13Action e φ w)) *
          c13Amplitude q e w 0 := by

    simpa [c13Remainder,c13Vertical,c12Gaussian]
      using c13_density_factor q e φ w 0 0

  rw [he,hF,norm_mul,norm_mul,Complex.norm_exp]
  simp [Complex.mul_re] <;> ring

/-- The actual ring around either signed saddle,
with both C14 windows excluded. -/
def c20Ring
    (q : ℕ) (l r a : ℝ) : Set ℝ :=
  Ioc l r ∩
    (c14Window q a ∪
      c14Window q (-a))ᶜ

/-- Literal remote mass on a bounded ring.

Works with either signed saddle a. The phase
drop is supplied by c20_vertical_drop, or by
reflection of that result on the lower half. -/
theorem c20_literal_ring_mass
    (q : ℕ)
    (e b x l r a K A M : ℝ)
    (χ : ℝ → ℝ)
    (G : ℂ → ℂ)
    (ell : ℂ)

    (hq : 0 < q)
    (hb : 0 ≤ b)
    (hK : 0 < K)
    (hA : 0 ≤ A)
    (hM : 0 ≤ M)
    (ha : a ∈ Icc l r)

    (hlo : χ (-b)+e^6 ≤ x)
    (hhi : χ b+e^6 ≤ x)

    (hExterior : ∀ y ∈ Ioc l r,
      b < |y|) :

    let S := c13Action e (c14Phase e G ell)
    let ν := c14GlobalDensity q e b x χ G ell
    let U := c20Ring q l r a
    let s := c13Scale (q : ℝ)

    AEStronglyMeasurable ν
      (volume.restrict U) →

    (∀ y ∈ Icc l r,
      (S (cartPoint x y)).re ≤
        (S (cartPoint x a)).re -
          (y-a)^2/(16*K)) →

    (Real.exp ((q : ℝ)*
      (S (cartPoint x a)).re) ≤
        A*Real.sqrt (q : ℝ)) →

    (∀ y ∈ Ioc l r,
      ‖c12Normalizer‖ *
        ‖c13Amplitude q e
          (cartPoint x y) 0‖ ≤ M) →

    IntegrableOn ν U volume ∧

    c8AbsMass volume ν U ≤
      M*A*(r-l)*Real.sqrt (q : ℝ) *
        Real.exp (-(1/(16*K))/s) := by

  intro S ν U s hMeas hDrop h14 hAmp

  let k := 1/(16*K)

  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast hq

  have hs : 0 < s :=
    c13_scale_pos hqR

  have hk : 0 < k := by
    unfold k
    positivity

  have hU : MeasurableSet U :=
    measurableSet_Ioc.inter
      (measurableSet_Icc.union
        measurableSet_Icc).compl

  have hsub : U ⊆ Ioc l r :=
    fun y hy => hy.1

  have hpoint (y : ℝ) (hy : y ∈ U) :
      ‖ν y‖ ≤ M*(A*Real.sqrt (q : ℝ))*
        Real.exp (-k/s) := by

    have hyI := hsub hy

    have hyC : y ∈ Icc l r :=
      ⟨hyI.1.le,hyI.2⟩

    have hdist :
        s^2 ≤ |y-a| := by

      by_contra! H

      have hAwin : y ∈ c14Window q a := by

        have hh := abs_le.mp H.le

        change
          a-s^2 ≤ y ∧ y ≤ a+s^2

        exact ⟨by linarith only [hh.1],
          by linarith only [hh.2]⟩

      exact hy.2 (Or.inl hAwin)

    have hsq :
        s^4 ≤ (y-a)^2 := by

      have H :=
        pow_le_pow_left₀
          (sq_nonneg s) hdist 2

      rw [sq_abs] at H
      nlinarith only [H]

    have hscale :
        1/s ≤ (q : ℝ)*(y-a)^2 := by

      calc
        _ = (q : ℝ)*s^4 :=
          (c15_scale_four hq).symm
        _ ≤ _ :=
          mul_le_mul_of_nonneg_left
            hsq hqR.le

    have hphase :
        (q : ℝ)*(S (cartPoint x y)).re ≤
          (q : ℝ)*(S (cartPoint x a)).re -
            k/s := by

      have H :=
        mul_le_mul_of_nonneg_left
          (hDrop y hyC) hqR.le

      have H' :=
        mul_le_mul_of_nonneg_left
          hscale hk.le

      dsimp [k] at H' ⊢

      nlinarith only [H,H']

    have hexp :
        Real.exp ((q : ℝ)*
          (S (cartPoint x y)).re) ≤
          (A*Real.sqrt (q : ℝ)) *
            Real.exp (-k/s) := by

      calc
        _ ≤ Real.exp
            ((q : ℝ)*
              (S (cartPoint x a)).re-k/s) :=
          Real.exp_le_exp.mpr hphase
        _ = Real.exp
            ((q : ℝ)*(S (cartPoint x a)).re) *
              Real.exp (-k/s) := by
          rw [sub_eq_add_neg,Real.exp_add]
        _ ≤ _ :=
          mul_le_mul_of_nonneg_right
            h14 (Real.exp_pos _).le

    change
      ‖c14GlobalDensity q e b x χ G ell y‖ ≤ _

    rw [c20_signed_density_norm
      q e b x y χ G ell
      hb hlo hhi (hExterior y hyI)]

    calc
      _ ≤ M*((A*Real.sqrt (q : ℝ))*
          Real.exp (-k/s)) :=
        mul_le_mul
          (hAmp y hyI) hexp
          (Real.exp_pos _).le hM
      _ = _ := by ring

  obtain ⟨hI,hMass⟩ :=
    c19_bounded_piece_integral
      ν U l r
      (M*(A*Real.sqrt (q : ℝ))*
        Real.exp (-k/s))
      (ha.1.trans ha.2)
      (by positivity)
      hU hsub hMeas hpoint

  refine ⟨hI,hMass.trans_eq ?_⟩

  unfold k
  ring

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.c20_literal_lift_jets
#print axioms Nuttall.DeficitII.c20_hessian_lower
#print axioms Nuttall.DeficitII.c20_quadratic_drop
#print axioms Nuttall.DeficitII.c20_vertical_drop
#print axioms Nuttall.DeficitII.c20_signed_density_norm
#print axioms Nuttall.DeficitII.c20_literal_ring_mass
