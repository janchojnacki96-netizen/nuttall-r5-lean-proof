import Nuttall.DeficitIILiteralGaussianApplication
import Nuttall.DeficitIILiteralFullFredholm
import Nuttall.DeficitIISaddleCurvature
import Nuttall.DeficitIIFirstModeRawTails
import Nuttall.DeficitIIVerticalPhaseDecay
import Nuttall.DeficitIIRemainderAsymptotics
import Nuttall.DeficitIITwoSaddleReduction
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic

namespace Nuttall.DeficitII

open MeasureTheory Set Filter
open Nuttall.DeficitI
open scoped Topology

noncomputable section

/-- D14 curvature and the literal cubic remainder
give genuine phase decay beyond the C14 window. -/
theorem c16_local_phase_drop
    (S : ℂ → ℂ)
    (z κ : ℂ)
    (u B T : ℝ)
    (hB : 0 < B)
    (hκ : 1/(2*B) ≤ κ.re)
    (hsmall : T*|u| ≤ 1/(8*B))
    (hTaylor :
      ‖S (c13Vertical z u) - S z +
        κ/2*(u : ℂ)^2‖ ≤ T*|u|^3) :
    (S (c13Vertical z u)).re ≤
      (S z).re - u^2/(8*B) := by

  let R :=
    S (c13Vertical z u) - S z +
      κ/2*(u : ℂ)^2

  have hre : R.re ≤ T*|u|^3 :=
    (Complex.re_le_norm R).trans hTaylor

  have he :
      R.re =
        (S (c13Vertical z u)).re -
          (S z).re + κ.re/2*u^2 := by

    dsimp [R]

    rw [show
      κ/2*(u : ℂ)^2 =
        κ*((u^2/2 : ℝ) : ℂ)
      by push_cast; ring]

    simp [Complex.mul_re] <;> ring

  rw [he] at hre

  have hT :
      T*|u|^3 ≤ (1/(8*B))*u^2 := by
    calc
      _ = (T*|u|)*|u|^2 := by ring
      _ ≤ (1/(8*B))*|u|^2 :=
        mul_le_mul_of_nonneg_right
          hsmall (sq_nonneg _)
      _ = _ := by rw [sq_abs]

  have hc :=
    mul_le_mul_of_nonneg_right
      hκ (sq_nonneg u)

  have H :
      (1/(2*B))*u^2 =
        4*(1/(8*B))*u^2 := by
    ring

  rw [H] at hc

  linarith only [hre, hT, hc]

/-- Absorb horizontal movement from the signed B5
exterior ray into the actual correction vertical.

hshift is the concrete remaining physical estimate,
not a hypothesis of phase decay at xstar. -/
theorem c16_far_vertical_absorb
    (φbase φshift : ℂ)
    (b t ε D B xstar : ℝ)
    (hb : 0 ≤ b)
    (hb3 : b ≤ 3)
    (ht : 1 ≤ t)
    (he : 0 ≤ ε)
    (he1 : ε ≤ 1)
    (hD : 0 ≤ D)
    (hB : 0 ≤ B)
    (hx : 0 ≤ xstar)
    (hsmall : 6*D*ε^2 ≤ 1/960)
    (hB5 :
      φbase.re ≤
        -(ε/480)*min (t^(3/2 : ℝ)) t)
    (hshift :
      ‖φshift-φbase‖ ≤
        D*ε^3*(1+ε*Real.log (2+b+t))) :
    φshift.re-B*ε*xstar ≤
      -(ε/960)*t := by

  have ht0 : 0 ≤ t :=
    zero_le_one.trans ht

  have hpow : t ≤ t^(3/2 : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le
        ht (by norm_num :
          (1 : ℝ) ≤ 3/2))

  rw [min_eq_right hpow] at hB5

  have hlog :
      Real.log (2+b+t) ≤ 5*t := by
    have H :=
      Real.log_le_sub_one_of_pos
        (show 0 < 2+b+t by linarith)
    linarith only [H, hb3, ht]

  have hlog0 :
      0 ≤ Real.log (2+b+t) :=
    Real.log_nonneg (by linarith)

  have hfac :
      1+ε*Real.log (2+b+t) ≤ 6*t := by
    have H :=
      mul_le_of_le_one_left hlog0 he1
    linarith only [H, hlog, ht]

  have hcost :
      D*ε^3*(1+ε*Real.log (2+b+t)) ≤
        (ε/960)*t := by
    calc
      _ ≤ D*ε^3*(6*t) :=
        mul_le_mul_of_nonneg_left
          hfac (by positivity)
      _ = (6*D*ε^2)*(ε*t) := by ring
      _ ≤ (1/960)*(ε*t) :=
        mul_le_mul_of_nonneg_right
          hsmall (mul_nonneg he ht0)
      _ = _ := by ring

  have hre :=
    (Complex.re_le_norm
      (φshift-φbase)).trans
        (hshift.trans hcost)

  rw [Complex.sub_re] at hre

  linarith only [
    hre, hB5, mul_nonneg
      (mul_nonneg hB he) hx]

/-! Uniform majorants. -/

def c16V (y : ℝ) : ℝ :=
  max 1 |y|

def c16InvSq (y : ℝ) : ℝ :=
  1/(c16V y)^2

def c16Gauss (q k a y : ℝ) : ℝ :=
  Real.sqrt q *
    Real.exp (-(k*q)*(y-a)^2)

def c16Decay (k s : ℝ) : ℝ :=
  Real.exp (-(k/2)/s)

def c16FarConst (K Y k : ℝ) : ℝ :=
  K*(Y^4+((4 : ℕ).factorial : ℝ)/(k/2)^4)

/-- Exact q^(-1/5) scaling for all global regions. -/
theorem c16_scale_receipt
    (q : ℕ) (ε : ℝ)
    (hq : 0 < q)
    (he : c13Scale (q : ℝ) ≤ ε)
    (he1 : ε ≤ 1) :
    let s := c13Scale (q : ℝ)
    0 < s ∧
    s ≤ 1 ∧
    (q : ℝ)*s^4 = 1/s ∧
    1/s ≤ (q : ℝ)*ε^4 ∧
    1/s ≤ (q : ℝ)*ε := by

  intro s

  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast hq

  have hs : 0 < s :=
    c13_scale_pos hqR

  have hs1 : s ≤ 1 :=
    he.trans he1

  have hscale :
      (q : ℝ)*s^5 = 1 :=
    c13_scale_identity hqR

  have hfour :
      (q : ℝ)*s^4 = 1/s := by
    apply (eq_div_iff hs.ne').mpr
    calc
      _ = (q : ℝ)*s^5 := by ring
      _ = 1 := hscale

  have hε4 :
      1/s ≤ (q : ℝ)*ε^4 := by
    rw [← hfour]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hs.le he 4)
      hqR.le

  have he4 : ε^4 ≤ ε := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one
        (hs.le.trans he) he1
        (by norm_num : 1 ≤ (4 : ℕ))

  exact ⟨hs, hs1, hfour, hε4,
    hε4.trans
      (mul_le_mul_of_nonneg_left
        he4 hqR.le)⟩

/-- Every exponential suppression exp(-k/s)
dominates any prescribed fixed power of s. -/
theorem c16_exp_power
    (k s : ℝ)
    (hk : 0 < k)
    (hs : 0 < s)
    (n : ℕ) :
    Real.exp (-(k/s)) ≤
      ((n.factorial : ℝ)/k^n)*s^n := by

  have hf : 0 < (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos n

  have H :=
    Real.pow_div_factorial_le_exp
      (k/s) (by positivity) n

  rw [Real.exp_neg, ← one_div]

  apply (div_le_iff₀
    (Real.exp_pos _)).mpr

  calc
    (1 : ℝ) =
        (((n.factorial : ℝ)/k^n)*s^n) *
          ((k/s)^n/(n.factorial : ℝ)) := by
      rw [div_pow]
      field_simp [hk.ne', hs.ne', hf.ne']
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left H
        (by positivity)

/-- A Gaussian centred at either saddle loses
another exp(-k/s) outside the C14 window. -/
theorem c16_gauss_window_decay
    (q k s a y : ℝ)
    (hq : 0 < q)
    (hk : 0 < k)
    (hs : 0 < s)
    (hscale : q*s^4 = 1/s)
    (hout : s^2 ≤ |y-a|) :
    Real.exp (-(k*q)*(y-a)^2) ≤
      c16Decay k s := by

  have H :=
    pow_le_pow_left₀
      (sq_nonneg s) hout 2

  rw [sq_abs] at H

  have hqH :=
    mul_le_mul_of_nonneg_left H hq.le

  have hsq :
      1/s ≤ q*(y-a)^2 := by
    calc
      _ = q*s^4 := hscale.symm
      _ = q*(s^2)^2 := by ring
      _ ≤ _ := hqH

  have hhalf :
      (k/2)/s ≤ k*q*(y-a)^2 := by
    have H' :=
      mul_le_mul_of_nonneg_left hsq hk.le
    have H'' :
        0 ≤ k/(2*s) := by positivity
    nlinarith only [H', H'']

  unfold c16Decay
  apply Real.exp_le_exp.mpr
  linarith only [hhalf]

/-- Compact non-saddle region:
the epsilon^4 phase gap provides an integrable
global inverse-square majorant. -/
theorem c16_compact_majorant
    (ν : ℝ → ℂ) (f : ℝ → ℝ)
    (q ε k K Y s y : ℝ)
    (hq : 0 < q)
    (hk : 0 < k)
    (hK : 0 ≤ K)
    (hY : 1 ≤ Y)
    (hs : 0 < s)
    (hscale : 1/s ≤ q*ε^4)
    (hy : |y| ≤ Y)
    (hν :
      ‖ν y‖ ≤ K*(c16V y)^2 *
        Real.exp (q*f y))
    (hphase : f y ≤ -k*ε^4) :
    ‖ν y‖ ≤
      c16Decay k s *
        (c16FarConst K Y k*c16InvSq y) := by

  let v := c16V y

  have hv : 0 < v := by
    exact zero_lt_one.trans_le
      (le_max_left _ _)

  have hvY : v ≤ Y :=
    max_le hY hy

  have hExp :
      Real.exp (q*f y) ≤
        c16Decay k s := by

    unfold c16Decay

    apply Real.exp_le_exp.mpr

    have H :=
      mul_le_mul_of_nonneg_left
        hphase hq.le

    have H' :=
      mul_le_mul_of_nonneg_left
        hscale hk.le

    have H'' :
        0 ≤ k/(2*s) := by positivity

    nlinarith only [H, H', H'']

  have hvpow :
      v^2 ≤ Y^4*c16InvSq y := by

    have hp :=
      pow_le_pow_left₀ hv.le hvY 4

    change v^2 ≤ Y^4*(1/v^2)

    calc
      _ = v^4*(1/v^2) := by
        field_simp [hv.ne'] <;> ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          hp (by positivity)

  calc
    _ ≤ K*v^2*c16Decay k s :=
      hν.trans
        (mul_le_mul_of_nonneg_left
          hExp (by positivity))
    _ ≤ K*(Y^4*c16InvSq y)*
        c16Decay k s := by
      gcongr
    _ ≤ _ := by
      unfold c16FarConst
      have H :
          0 ≤
            c16Decay k s *
            (K*(((4 : ℕ).factorial : ℝ) /
              (k/2)^4)*c16InvSq y) := by
        unfold c16Decay c16InvSq
        positivity
      nlinarith only [H]

/-- Infinite vertical tails:
one half of the decay absorbs the entire
polynomial prefactor; the other half supplies
the common exponential suppression. -/
theorem c16_infinite_majorant
    (ν : ℝ → ℂ) (f : ℝ → ℝ)
    (q ε k K Y s y : ℝ)
    (hq : 0 < q)
    (hk : 0 < k)
    (hK : 0 ≤ K)
    (hY : 1 ≤ Y)
    (hs : 0 < s)
    (hs1 : s ≤ 1)
    (hscale : 1/s ≤ q*ε)
    (hy : 1 ≤ |y|)
    (hν :
      ‖ν y‖ ≤ K*(c16V y)^2 *
        Real.exp (q*f y))
    (hphase : f y ≤ -k*ε*|y|) :
    ‖ν y‖ ≤
      c16Decay k s *
        (c16FarConst K Y k*c16InvSq y) := by

  let t := |y|

  have ht : 0 < t :=
    zero_lt_one.trans_le hy

  have hqe : 1 ≤ q*ε := by
    have H : 1 ≤ 1/s :=
      (le_div_iff₀ hs).mpr
        (by linarith)
    exact H.trans hscale

  have h₁ : 1/s ≤ q*ε*t := by
    calc
      _ ≤ q*ε := hscale
      _ ≤ _ :=
        le_mul_of_one_le_right
          (zero_le_one.trans hqe) hy

  have h₂ : t ≤ q*ε*t := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hqe ht.le

  have hExp :
      Real.exp (q*f y) ≤
        c16Decay k s *
          Real.exp (-(k/2)*t) := by

    unfold c16Decay
    rw [← Real.exp_add]

    apply Real.exp_le_exp.mpr

    have H :=
      mul_le_mul_of_nonneg_left
        hphase hq.le

    have H' :=
      mul_le_mul_of_nonneg_left
        (add_le_add h₁ h₂)
        (show 0 ≤ k/2 by positivity)

    nlinarith only [H, H']

  have hpoly :=
    polynomial_exp_invSq
      (k := k/2) (y := t)
      (by positivity) ht 2

  have hv : c16V y = t :=
    max_eq_right hy

  rw [hv] at hν

  have hg :
      c16InvSq y = 1/t^2 := by
    unfold c16InvSq
    rw [hv]

  calc
    _ ≤ K*t^2*
        (c16Decay k s *
          Real.exp (-(k/2)*t)) :=
      hν.trans
        (mul_le_mul_of_nonneg_left
          hExp (by positivity))
    _ = c16Decay k s*K*
        (t^2*Real.exp (-(k/2)*t)) := by
      ring
    _ ≤ c16Decay k s*K*
        (((4 : ℕ).factorial : ℝ) /
          (k/2)^4/t^2) :=
      mul_le_mul_of_nonneg_left
        hpoly (by unfold c16Decay; positivity)
    _ ≤ _ := by
      rw [hg]
      unfold c16FarConst
      have H :
          0 ≤ c16Decay k s*K*Y^4/t^2 := by
        unfold c16Decay
        positivity
      nlinarith only [H]

end
end Nuttall.DeficitII


namespace Nuttall.DeficitII

open MeasureTheory Set
open Nuttall.DeficitI

noncomputable section

def c16Phase
    (ε : ℝ) (G : ℂ → ℂ)
    (ell : ℂ) (w : ℂ) : ℂ :=
  2*G w-physicalMellinPotential ε w-ell

/-- Exact absolute density identity on the same
A11 contour and with the same d = 4*q*epsilon. -/
theorem c16_literal_density_norm
    (q : ℕ) (ε : ℝ)
    (G : ℂ → ℂ) (ell : ℂ)
    (γ τ : ℝ → ℂ) (y : ℝ) :

    let w := γ y
    let d := 4*(q : ℝ)*ε
    let φ := c16Phase ε G ell

    ‖tempoContourDensity γ τ
      (tempoFredholmWeight q d ε G ell) y‖ =

      ‖τ y *
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        firstModePrefactor d w *
        (1+c13RelativeTail d w) /
          tempoContourDen‖ *

      Real.exp ((q : ℝ)*
        (c13Action ε φ w).re) := by

  intro w d φ

  have he :
      Complex.exp ((q : ℂ)*φ w) *
        Complex.exp
          (-((q : ℂ)*
            ((2*Real.log 2*ε : ℝ) : ℂ)*w)) =
      Complex.exp
        ((q : ℂ)*c13Action ε φ w) := by

    rw [← Complex.exp_add]
    congr 1
    unfold c13Action
    ring

  have hfactor :
      tempoContourDensity γ τ
        (tempoFredholmWeight q d ε G ell) y =

      (τ y *
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        firstModePrefactor d w *
        (1+c13RelativeTail d w) /
          tempoContourDen) *

        Complex.exp
          ((q : ℂ)*c13Action ε φ w) := by

    unfold tempoContourDensity tempoFredholmWeight

    dsimp [d]

    rw [c13_second_factor, ← he]

    dsimp [w, d, φ, c16Phase]

    ring

  rw [hfactor, norm_mul, Complex.norm_exp]

  simp [Complex.mul_re]

/-- Polynomial cap from C13b for the actual
first-mode prefactor, without replacing F
by the full Mellin weight. -/
theorem c16_prefactor_cap
    {d : ℝ} {w : ℂ}
    (hd : 0 < d)
    (hw : 0 ≤ w.re)
    (hlarge : 32 ≤ d*‖w‖) :
    ‖firstModePrefactor d w‖ ≤
      6*‖w^(7/4 : ℂ)‖ := by

  have hpos : 0 < d*‖w‖ := by
    linarith only [hlarge]

  have hratio : 129/(d*‖w‖) ≤ 5 :=
    (div_le_iff₀ hpos).mpr
      (by linarith only [hlarge])

  have H :=
    c13_first_prefactor_error
      hd hw hlarge

  calc
    _ =
        ‖(firstModePrefactor d w -
          w^(7/4 : ℂ))+w^(7/4 : ℂ)‖ := by
      congr 1
      ring
    _ ≤
        ‖firstModePrefactor d w -
          w^(7/4 : ℂ)‖ +
          ‖w^(7/4 : ℂ)‖ :=
      norm_add_le _ _
    _ ≤ ‖w^(7/4 : ℂ)‖*5 +
          ‖w^(7/4 : ℂ)‖ :=
      add_le_add
        (H.trans
          (mul_le_mul_of_nonneg_left
            hratio (norm_nonneg _)))
        le_rfl
    _ = _ := by ring

theorem c16_tail_cap
    {d : ℝ} {w : ℂ}
    (hlarge : 3 ≤ d*w.re) :
    ‖1+c13RelativeTail d w‖ ≤ 6 := by

  have H :
      ‖c13RelativeTail d w‖ ≤
        5*Real.exp
          (-(d*w.re/2)*Real.log (3/2)) := by
    exact dirichlet_relative_tail_exp hlarge

  have he :
      Real.exp
        (-(d*w.re/2)*Real.log (3/2)) ≤ 1 := by

    apply Real.exp_le_one_iff.mpr

    have hlog :
        0 ≤ Real.log (3/2) :=
      Real.log_nonneg (by norm_num)

    have hd :
        0 ≤ d*w.re/2 := by
      linarith only [hlarge]

    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hd) hlog

  calc
    _ ≤ ‖(1 : ℂ)‖ +
          ‖c13RelativeTail d w‖ :=
      norm_add_le _ _
    _ ≤ 1+5*1 := by
      rw [norm_one]
      gcongr
      exact H
    _ = _ := by norm_num

end
end Nuttall.DeficitII


namespace Nuttall.DeficitII

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

def c16Window
    (q : ℕ) (a : ℝ) : Set ℝ :=
  Icc
    (a-c13Width (q : ℝ))
    (a+c13Width (q : ℝ))

def c16Variation
    (ν : ℝ → ℂ) : ℝ :=
  ∫ y : ℝ, ‖ν y‖

def c16Remote
    (q : ℕ) (a : ℝ)
    (ν : ℝ → ℂ) : ℝ :=
  c8AbsMass volume ν
    (c16Window q a ∪
      c16Window q (-a))ᶜ

/-- Fixed, integrable majorant for the compact
remainder and both infinite tails. -/
theorem c16_invSq_integrable :
    Integrable c16InvSq := by

  have hc : Continuous c16InvSq := by
    unfold c16InvSq c16V

    exact continuous_const.div
      ((continuous_const.max
        continuous_abs).pow 2)
      (fun y => by positivity)

  let F : ℝ → ℂ :=
    fun y => (c16InvSq y : ℂ)

  have hF : Integrable F := by

    apply integrable_of_continuous_invSq_B10
      (A := 1)

    · exact Complex.continuous_ofReal.comp hc

    · norm_num

    · intro y hy

      have he :
          c16V y = |y| :=
        max_eq_right hy

      have hn :
          0 ≤ c16InvSq y := by
        unfold c16InvSq
        positivity

      simp [F, Complex.norm_of_nonneg hn,
        c16InvSq, he]

  have he :
      (fun y => ‖F y‖) =
        c16InvSq := by
    funext y
    change ‖(c16InvSq y : ℂ)‖ = _
    exact Complex.norm_of_nonneg
      (by unfold c16InvSq; positivity)

  rw [← he]
  exact hF.norm

/-- Normalized real Gaussian has uniform L1
mass, independently of q and its centre. -/
theorem c16_gauss_receipt
    (q k a : ℝ)
    (hq : 0 < q)
    (hk : 0 < k) :
    Integrable (c16Gauss q k a) ∧
      (∫ y : ℝ, c16Gauss q k a y) =
        Real.sqrt (Real.pi/k) := by

  let g : ℝ → ℝ :=
    fun y => Real.exp (-(k*q)*y^2)

  have hg : Integrable g :=
    integrable_exp_neg_mul_sq
      (mul_pos hk hq)

  have hp :=
    measurePreserving_add_left
      (volume : Measure ℝ) (-a)

  have hemb :
      MeasurableEmbedding
        (fun y : ℝ => -a+y) :=
    (MeasurableEquiv.addLeft (-a)).measurableEmbedding

  have hshift :
      Integrable (fun y => g (-a+y)) :=
    (hp.integrable_comp_emb hemb).mpr hg

  have hEq :
      c16Gauss q k a =
        fun y =>
          Real.sqrt q*g (-a+y) := by

    funext y
    unfold c16Gauss g
    congr 2
    ring

  constructor

  · rw [hEq]
    exact hshift.const_mul _

  · rw [hEq, integral_const_mul,
        hp.integral_comp hemb g]

    change
      Real.sqrt q *
        (∫ y : ℝ,
          Real.exp (-(k*q)*y^2)) = _

    rw [integral_gaussian,
      ← Real.sqrt_mul hq.le]

    congr 1
    field_simp [hq.ne', hk.ne']
    <;> ring

def c16Majorant
    (q k a M F : ℝ)
    (y : ℝ) : ℝ :=
  M*(c16Gauss q k a y +
      c16Gauss q k (-a) y) +
    F*c16InvSq y

def c16TotalCap
    (k M F : ℝ) : ℝ :=
  2*M*Real.sqrt (Real.pi/k) +
    F*(∫ y : ℝ, c16InvSq y)

/-- Global integrability and exact W/R receipts.

The input consists only of pointwise domination
of the actual normalized density. No W or R
bound is assumed. -/
theorem c16_integrate_majorants
    (q : ℕ)
    (k a M F : ℝ)
    (ν : ℝ → ℂ)
    (hq : 0 < q)
    (hk : 0 < k)
    (hM : 0 ≤ M)
    (hF : 0 ≤ F)
    (hν : AEStronglyMeasurable ν volume)

    (hglobal : ∀ y : ℝ,
      ‖ν y‖ ≤
        c16Majorant (q : ℝ) k a M F y)

    (hremote :
      ∀ y ∈
        (c16Window q a ∪
          c16Window q (-a))ᶜ,

      ‖ν y‖ ≤
        c16Decay k (c13Scale (q : ℝ)) *
          c16Majorant (q : ℝ) k a M F y) :

    Integrable ν ∧

    c16Variation ν ≤ c16TotalCap k M F ∧

    0 ≤ c16Remote q a ν ∧

    c16Remote q a ν ≤
      c16Decay k (c13Scale (q : ℝ)) *
        c16TotalCap k M F := by

  let H :=
    c16Majorant (q : ℝ) k a M F

  let e :=
    c16Decay k (c13Scale (q : ℝ))

  let U :=
    (c16Window q a ∪
      c16Window q (-a))ᶜ

  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast hq

  obtain ⟨hIp,hGp⟩ :=
    c16_gauss_receipt (q : ℝ) k a hqR hk

  obtain ⟨hIm,hGm⟩ :=
    c16_gauss_receipt
      (q : ℝ) k (-a) hqR hk

  have hInv :=
    c16_invSq_integrable

  have hH : Integrable H :=
    ((hIp.add hIm).const_mul M).add
      (hInv.const_mul F)

  have hH0 (y : ℝ) : 0 ≤ H y := by
    dsimp [H, c16Majorant,
      c16Gauss, c16InvSq]
    positivity

  have hHint :
      (∫ y : ℝ, H y) =
        c16TotalCap k M F := by

    unfold H c16Majorant c16TotalCap

    rw [integral_add
      ((hIp.add hIm).const_mul M)
      (hInv.const_mul F),
      integral_const_mul,
      integral_const_mul,
      integral_add hIp hIm,
      hGp, hGm]

    ring

  have hI : Integrable ν :=
    hH.mono' hν
      (Filter.Eventually.of_forall hglobal)

  have hW :
      c16Variation ν ≤ c16TotalCap k M F := by

    unfold c16Variation
    rw [← hHint]

    exact integral_mono_ae
      hI.norm hH
      (Filter.Eventually.of_forall hglobal)

  have hU : MeasurableSet U :=
    (measurableSet_Icc.union
      measurableSet_Icc).compl

  have he0 : 0 ≤ e := by
    unfold e c16Decay
    positivity

  have hR :
      c16Remote q a ν ≤
        e*c16TotalCap k M F := by

    change
      (∫ y in U, ‖ν y‖) ≤ _

    calc
      _ ≤ ∫ y in U, e*H y :=
        setIntegral_mono_on
          hI.norm.integrableOn
          (hH.const_mul e).integrableOn
          hU hremote

      _ ≤ ∫ y : ℝ, e*H y :=
        setIntegral_le_integral
          (hH.const_mul e)
          (Filter.Eventually.of_forall
            (fun y => mul_nonneg he0 (hH0 y)))

      _ = _ := by
        rw [integral_const_mul,hHint]

  exact ⟨hI,hW,
    integral_nonneg
      (fun y => norm_nonneg _),
    hR⟩

end
end Nuttall.DeficitII


namespace Nuttall.DeficitII

open MeasureTheory Set

noncomputable section

/-- Recover a lower bound for variation from
one already established C15 mass estimate.

No local Gaussian calculation is repeated. -/
theorem c16_variation_lower_of_mass
    (ν : ℝ → ℂ)
    (U : Set ℝ)
    (m : ℂ)
    (ε w₀ : ℝ)
    (hν : Integrable ν)
    (hm :
      2*w₀*ε^2 ≤ ‖m‖)
    (herr :
      ‖c8Mass volume ν U-m‖ ≤
        w₀*ε^2) :
    w₀*ε^2 ≤ c16Variation ν := by

  let A := c8Mass volume ν U

  have hA :
      ‖A‖ ≤ c16Variation ν :=
    c9_mass_norm_le volume ν hν U

  have htriangle :
      ‖m‖ ≤ ‖A‖+‖A-m‖ := by

    calc
      ‖m‖ = ‖A-(A-m)‖ := by
        congr 1
        ring
      _ ≤ _ := norm_sub_le _ _

  linarith only [hm, herr, hA, htriangle]

/-- Convert the absolute exponential tail into
the relative C9/C11c requirement R <= delta*W. -/
theorem c16_relative_remote
    (k s ε W R J w₀ : ℝ)
    (hk : 0 < k)
    (hs : 0 < s)
    (hε : s ≤ ε)
    (hJ : 0 ≤ J)
    (hw₀ : 0 < w₀)
    (hW : w₀*ε^2 ≤ W)
    (hR : R ≤ c16Decay k s*J)
    (hsmall :
      J*(((6 : ℕ).factorial : ℝ) /
        (k/2)^6)*s^2 ≤ w₀) :
    R ≤ s^2*W := by

  have hWlow :
      w₀*s^2 ≤ W :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hs.le hε 2)
      hw₀.le).trans hW

  have he :=
    c16_exp_power (k/2) s
      (by positivity) hs 6

  change
    c16Decay k s ≤
      (((6 : ℕ).factorial : ℝ) /
        (k/2)^6)*s^6 at he

  calc
    R ≤ c16Decay k s*J := hR

    _ ≤
        ((((6 : ℕ).factorial : ℝ) /
          (k/2)^6)*s^6)*J :=
      mul_le_mul_of_nonneg_right he hJ

    _ =
        (J*(((6 : ℕ).factorial : ℝ) /
          (k/2)^6)*s^2)*s^4 := by
      ring

    _ ≤ w₀*s^4 :=
      mul_le_mul_of_nonneg_right
        hsmall (by positivity)

    _ = s^2*(w₀*s^2) := by ring

    _ ≤ s^2*W :=
      mul_le_mul_of_nonneg_left
        hWlow (sq_nonneg _)

/-- Exactly the missing W/R part of hphysical,
together with the two mass bounds of hmass. -/
theorem c16_c11_physical_WR
    (q : ℕ)
    (ν : ℝ → ℂ)
    (a k ε J w₀ A₀ C L : ℝ)
    (N : ℕ)

    (hq : 0 < q)
    (hk : 0 < k)
    (hJ : 0 ≤ J)
    (hw₀ : 0 < w₀)
    (hν : Integrable ν)

    (he : c13Scale (q : ℝ) ≤ ε)

    (hWcap : c16Variation ν ≤ J)

    (hWlow :
      w₀*ε^2 ≤ c16Variation ν)

    (hR :
      c16Remote q a ν ≤
        c16Decay k (c13Scale (q : ℝ))*J)

    (hsmall :
      J*(((6 : ℕ).factorial : ℝ) /
        (k/2)^6)*
          (c13Scale (q : ℝ))^2 ≤ w₀)

    (hP : 1 ≤ c11Envelope A₀ N (q : ℝ))
    (hL : 0 ≤ L)
    (hCP : C ≤ c11Envelope A₀ N (q : ℝ))
    (hLP : L ≤ c11Envelope A₀ N (q : ℝ))
    (hJP : J ≤ c11Envelope A₀ N (q : ℝ)) :

    let W := c16Variation ν
    let R := c16Remote q a ν
    let δ := (c13Scale (q : ℝ))^2
    let Ap := c8Mass volume ν
      (c16Window q a)
    let Am := c8Mass volume ν
      (c16Window q (-a))

    (1 ≤ c11Envelope A₀ N (q : ℝ) ∧
      0 ≤ L ∧
      C ≤ c11Envelope A₀ N (q : ℝ) ∧
      L ≤ c11Envelope A₀ N (q : ℝ) ∧
      W ≤ c11Envelope A₀ N (q : ℝ) ∧
      0 ≤ R ∧
      δ = (c11Scale (q : ℝ))^2 ∧
      R ≤ δ*W) ∧

    (‖Ap‖ ≤ W ∧ ‖Am‖ ≤ W) := by

  intro W R δ Ap Am

  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast hq

  have hs :=
    c13_scale_pos hqR

  have hRel :=
    c16_relative_remote
      k (c13Scale (q : ℝ))
      ε W R J w₀
      hk hs he hJ hw₀ hWlow hR hsmall

  have hR0 : 0 ≤ R :=
    integral_nonneg
      (fun y => norm_nonneg _)

  refine ⟨?_, ?_⟩

  · exact ⟨hP,hL,hCP,hLP,
      hWcap.trans hJP,
      hR0,rfl,hRel⟩

  · exact
      ⟨c9_mass_norm_le volume ν hν
          (c16Window q a),
       c9_mass_norm_le volume ν hν
          (c16Window q (-a))⟩

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.c16_local_phase_drop
#print axioms Nuttall.DeficitII.c16_far_vertical_absorb
#print axioms Nuttall.DeficitII.c16_scale_receipt
#print axioms Nuttall.DeficitII.c16_exp_power
#print axioms Nuttall.DeficitII.c16_gauss_window_decay
#print axioms Nuttall.DeficitII.c16_compact_majorant
#print axioms Nuttall.DeficitII.c16_infinite_majorant
#print axioms Nuttall.DeficitII.c16_literal_density_norm
#print axioms Nuttall.DeficitII.c16_prefactor_cap
#print axioms Nuttall.DeficitII.c16_tail_cap
#print axioms Nuttall.DeficitII.c16_invSq_integrable
#print axioms Nuttall.DeficitII.c16_gauss_receipt
#print axioms Nuttall.DeficitII.c16_integrate_majorants
#print axioms Nuttall.DeficitII.c16_variation_lower_of_mass
#print axioms Nuttall.DeficitII.c16_relative_remote
#print axioms Nuttall.DeficitII.c16_c11_physical_WR
