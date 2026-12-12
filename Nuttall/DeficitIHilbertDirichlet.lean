module

public import Nuttall.DeficitIHilbertAbelValue
public import Nuttall.DeficitIHilbertJointLimit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
noncomputable section

namespace Nuttall.DeficitI

open MeasureTheory Set Filter
open scoped Topology

/-- The signed tail remains small uniformly in the
Abel damping parameter. -/
theorem hilbertAbel_tail_bound {a R B : ℝ}
    (ha : 0 ≤ a) (hR : 0 < R) (hRB : R ≤ B) :
    |∫ x in R..B, Real.exp (-a * x) * Real.sinc x| ≤
      (2 / R) * Real.exp (-a * R) := by
  let w : ℝ → ℝ :=
    fun x => Real.exp (-a * x)
  let V : ℝ → ℝ :=
    fun x => ∫ t in R..x, Real.sinc t

  have hw (x : ℝ) :
      HasDerivAt w (-a * w x) x := by
    simpa [w, mul_comm] using
      ((hasDerivAt_id' x).const_mul (-a)).exp

  have hV (x : ℝ) :
      HasDerivAt V (Real.sinc x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (Real.continuous_sinc.intervalIntegrable R x)
      Real.continuous_sinc.aestronglyMeasurable.stronglyMeasurableAtFilter
      Real.continuous_sinc.continuousAt

  have hwc : Continuous w :=
    continuous_iff_continuousAt.2
      (fun x => (hw x).continuousAt)

  have hVc : Continuous V :=
    continuous_iff_continuousAt.2
      (fun x => (hV x).continuousAt)

  have hwp (x : ℝ) : 0 < w x :=
    Real.exp_pos _

  have hV0 : V R = 0 := by
    simp [V]

  -- Reuse the already verified signed tail.
  have hVb (x : ℝ) (hx : R ≤ x) :
      |V x| ≤ 2 / R := by
    dsimp [V]
    rw [hilbertSinc_integral_eq_sine hR.le hx]
    exact hilbertSine_tail_bound hR hx

  have hparts :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := w) (v := V)
      (u' := fun x => -a * w x)
      (v' := Real.sinc)
      (a := R) (b := B)
      (fun x _ => hw x)
      (fun x _ => hV x)
      ((continuous_const.mul hwc).intervalIntegrable R B)
      (Real.continuous_sinc.intervalIntegrable R B)

  have hn :
      (∫ x in R..B, (-a * w x) * V x) =
        -(∫ x in R..B, (a * w x) * V x) := by
    simp only [neg_mul, intervalIntegral.integral_neg]

  rw [hV0, mul_zero, sub_zero, hn,
    sub_neg_eq_add] at hparts

  -- Exact total variation of the damping weight.
  have hwint :
      (∫ x in R..B, a * w x) = w R - w B := by
    have hd (x : ℝ) :
        HasDerivAt (fun y => -w y) (a * w x) x := by
      change HasDerivAt (-w) (a * w x) x
      simpa only [neg_mul, neg_neg] using (hw x).neg

    have hh :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := R) (b := B)
        (fun x _ => hd x)
        ((continuous_const.mul hwc).intervalIntegrable R B)

    change
      (∫ x in R..B, a * w x) =
        -w B - (-w R) at hh

    linarith only [hh]

  have hI :
      |∫ x in R..B, (a * w x) * V x| ≤
        (2 / R) * (w R - w B) := by
    have hh :=
      intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
        (f := fun x => (a * w x) * V x)
        (g := fun x => (2 / R) * (a * w x))
        hRB
        (Filter.Eventually.of_forall (fun x hx => by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (mul_nonneg ha (hwp x).le)]
          calc
            a * w x * |V x| ≤ a * w x * (2 / R) :=
              mul_le_mul_of_nonneg_left
                (hVb x hx.1.le)
                (mul_nonneg ha (hwp x).le)
            _ = _ := mul_comm _ _))
        ((continuous_const.mul
          (continuous_const.mul hwc)).intervalIntegrable R B)

    rw [Real.norm_eq_abs,
      intervalIntegral.integral_const_mul, hwint] at hh
    exact hh

  change
    |∫ x in R..B, w x * Real.sinc x| ≤
      (2 / R) * w R

  rw [hparts]

  calc
    _ ≤ |w B * V B| +
          |∫ x in R..B, (a * w x) * V x| :=
      abs_add_le _ _
    _ ≤ w B * (2 / R) +
          (2 / R) * (w R - w B) := by
      rw [abs_mul, abs_of_pos (hwp B)]
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (hVb B hRB) (hwp B).le) hI
    _ = _ := by ring

/-- Uniform local removal of damping, including
the continuous value at zero. -/
theorem hilbertAbel_head_error {a R : ℝ}
    (ha : 0 ≤ a) (hR : 0 ≤ R) :
    |(∫ x in (0 : ℝ)..R,
        Real.exp (-a * x) * Real.sinc x) -
      ∫ x in (0 : ℝ)..R, Real.sinc x| ≤
        a * R * R := by
  have hw : Continuous
      (fun x : ℝ => Real.exp (-a * x) * Real.sinc x) := by
    fun_prop

  rw [← intervalIntegral.integral_sub
    (hw.intervalIntegrable 0 R)
    (Real.continuous_sinc.intervalIntegrable 0 R)]

  have hh :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x : ℝ =>
        Real.exp (-a * x) * Real.sinc x - Real.sinc x)
      (a := 0) (b := R) (C := a * R) (by
        intro x hx
        rw [uIoc_of_le hR] at hx

        have he : Real.exp (-a * x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            rw [neg_mul]
            exact neg_nonpos.mpr
              (mul_nonneg ha hx.1.le))

        have he' := Real.add_one_le_exp (-a * x)

        rw [Real.norm_eq_abs, ← sub_one_mul, abs_mul,
          abs_of_nonpos (sub_nonpos.mpr he)]

        calc
          -(Real.exp (-a * x) - 1) * |Real.sinc x| ≤
              -(Real.exp (-a * x) - 1) * 1 :=
            mul_le_mul_of_nonneg_left
              (Real.abs_sinc_le_one x) (by linarith)
          _ ≤ a * x := by linarith only [he']
          _ ≤ a * R :=
            mul_le_mul_of_nonneg_left hx.2 ha)

  simpa only [Real.norm_eq_abs, sub_zero,
    abs_of_nonneg hR] using hh

/-- Any constant satisfying the already verified
two-cutoff error is π/2. -/
theorem hilbertDirichlet_eq_pi_div_two {D : ℝ}
    (herr : ∀ ε R : ℝ, 0 < ε → ε ≤ R →
      |(∫ x in ε..R, Real.sin x / x) - D| ≤
        ε + 2 / R) :
    D = Real.pi / 2 := by
  let l : Filter ℝ := 𝓝[>] (0 : ℝ)

  letI : NeBot l :=
    nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩

  have hpos : ∀ᶠ a in l, 0 < a :=
    self_mem_nhdsWithin

  have hid :
      Tendsto (fun a : ℝ => a) l (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds

  let F : ℝ → ℝ :=
    fun R => ∫ x in (0 : ℝ)..R, Real.sinc x

  -- Remove the lower cutoff using the existing origin bound.
  have hF (R : ℝ) (hR : 0 < R) :
      |F R - D| ≤ 2 / R := by
    have hlim :
        Tendsto (fun e : ℝ => 2 * e + 2 / R)
          l (𝓝 (2 / R)) := by
      simpa using
        (hid.const_mul 2).add_const (2 / R)

    apply le_of_tendsto_of_tendsto
      tendsto_const_nhds hlim

    have hsmall : ∀ᶠ e in l, e < R :=
      nhdsWithin_le_nhds (Iio_mem_nhds hR)

    filter_upwards [hpos, hsmall] with e he heR

    have hs :=
      intervalIntegral.integral_add_adjacent_intervals
        (Real.continuous_sinc.intervalIntegrable
          (μ := volume) 0 e)
        (Real.continuous_sinc.intervalIntegrable
          (μ := volume) e R)

    rw [hilbertSinc_integral_eq_sine he.le heR.le] at hs

    change
      |(∫ x in (0 : ℝ)..R, Real.sinc x) - D| ≤ _

    rw [← hs, add_sub_assoc]

    exact (abs_add_le _ _).trans (by
      linarith only [
        hilbertSinc_origin_bound he.le,
        herr e R he heR.le])

  -- Compare the Abel integral with the same scalar constant D.
  have hA (a R : ℝ) (ha : 0 < a) (hR : 0 < R) :
      |hilbertAbelIntegral a - D| ≤
        a * R * R + 4 / R := by
    let f : ℝ → ℝ :=
      fun x => Real.exp (-a * x) * Real.sinc x

    have hf : Continuous f := by
      dsimp [f]
      fun_prop

    have hlim :
        Tendsto
          (fun B : ℝ => ∫ x in (0 : ℝ)..B, f x)
          atTop (𝓝 (hilbertAbelIntegral a)) := by
      rw [hilbertAbelIntegral_def]
      exact intervalIntegral_tendsto_integral_Ioi 0
        (hilbertAbel_integrable ha) tendsto_id

    have hlim' :
        Tendsto
          (fun B : ℝ =>
            |(∫ x in (0 : ℝ)..B, f x) - D|)
          atTop (𝓝 |hilbertAbelIntegral a - D|) :=
      (continuous_abs.tendsto _).comp
        (hlim.sub_const D)

    apply le_of_tendsto hlim'

    filter_upwards [eventually_ge_atTop R]
      with B hRB

    have hs :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := volume) 0 R)
        (hf.intervalIntegrable (μ := volume) R B)

    have heq :
        (∫ x in (0 : ℝ)..B, f x) - D =
          ((∫ x in (0 : ℝ)..R, f x) - F R) +
          (F R - D) + ∫ x in R..B, f x := by
      linarith only [hs]

    rw [heq]

    have ht :
        |∫ x in R..B, f x| ≤ 2 / R := by
      refine
        (hilbertAbel_tail_bound ha.le hR hRB).trans ?_

      have hw : Real.exp (-a * R) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          rw [neg_mul]
          exact neg_nonpos.mpr
            (mul_nonneg ha.le hR.le))

      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hw
          (by positivity : 0 ≤ 2 / R)

    calc
      _ ≤ |(∫ x in (0 : ℝ)..R, f x) - F R| +
            |F R - D| + |∫ x in R..B, f x| :=
        (abs_add_le _ _).trans
          (add_le_add_left (abs_add_le _ _) _)

      _ ≤ a * R * R + 4 / R := by
        have hh :
            |(∫ x in (0 : ℝ)..R, f x) - F R| ≤
              a * R * R :=
          hilbertAbel_head_error ha.le hR.le

        rw [show (4 : ℝ) / R = 2 / R + 2 / R by ring]
        linarith only [hh, hF R hR, ht]

  -- Reuse the exact Abel value.
  -- No new Laplace or arctangent integral calculation.
  have hA_lim :
      Tendsto hilbertAbelIntegral l (𝓝 (Real.pi / 2)) := by
    have hh :
        Tendsto
          (fun a : ℝ => Real.pi / 2 - Real.arctan a)
          l (𝓝 (Real.pi / 2)) := by
      simpa only [Real.arctan_zero, sub_zero] using
        (tendsto_const_nhds.sub
          ((Real.continuous_arctan.tendsto 0).comp hid) :
          Tendsto
            (fun a : ℝ => Real.pi / 2 - Real.arctan a)
            l (𝓝 (Real.pi / 2 - Real.arctan 0)))

    exact Filter.Tendsto.congr'
      (hpos.mono (fun a ha =>
        (hilbertAbel_integral_eq ha).symm)) hh

  -- First let a tend to zero with R fixed.
  have hgap (R : ℝ) (hR : 0 < R) :
      |Real.pi / 2 - D| ≤ 4 / R := by
    have hl :
        Tendsto
          (fun a => |hilbertAbelIntegral a - D|)
          l (𝓝 |Real.pi / 2 - D|) :=
      (continuous_abs.tendsto _).comp
        (hA_lim.sub_const D)

    have hr :
        Tendsto
          (fun a : ℝ => a * R * R + 4 / R)
          l (𝓝 (4 / R)) := by
      simpa using
        ((hid.mul_const R).mul_const R).add_const (4 / R)

    exact le_of_tendsto_of_tendsto hl hr
      (hpos.mono (fun a ha => hA a R ha hR))

  -- The remaining error vanishes as R tends to infinity.
  -- Use an explicit contradictory radius.
  by_contra hn

  let d : ℝ := |Real.pi / 2 - D|

  have hd : 0 < d :=
    abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hn))

  have hR : 0 < 4 / d + 1 := by positivity

  have hc : d ≤ 4 / (4 / d + 1) :=
    hgap _ hR

  have hc' := (le_div_iff₀ hR).mp hc

  have he : d * (4 / d + 1) = 4 + d := by
    field_simp [hd.ne'] <;> ring

  rw [he] at hc'
  linarith only [hc', hd]

/-- The previous quantitative two-cutoff estimate,
now with the exact Dirichlet constant. -/
theorem hilbertSine_joint_limit_pi_div_two :
    ∀ ε R : ℝ, 0 < ε → ε ≤ R →
      |(∫ x in ε..R, Real.sin x / x) -
        Real.pi / 2| ≤ ε + 2 / R := by
  obtain ⟨D, _, herr⟩ := hilbertSine_joint_limit
  have hD := hilbertDirichlet_eq_pi_div_two herr
  rw [hD] at herr
  exact herr

/-- Identification of the same joint cutoff limit,
not a particular path. -/
theorem hilbertSine_joint_limit_filter_pi_div_two :
    Tendsto
      (fun p : ℝ × ℝ =>
        ∫ x in p.1..p.2, Real.sin x / x)
      ((𝓝[>] (0 : ℝ)) ×ˢ (atTop : Filter ℝ))
      (𝓝 (Real.pi / 2)) := by
  obtain ⟨D, _, herr, hlim⟩ :=
    hilbertSine_joint_limit_filter

  have hD : D = Real.pi / 2 :=
    hilbertDirichlet_eq_pi_div_two herr

  rw [hD] at hlim
  exact hlim

end Nuttall.DeficitI
