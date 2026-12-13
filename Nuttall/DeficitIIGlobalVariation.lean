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
