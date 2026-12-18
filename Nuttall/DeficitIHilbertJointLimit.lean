module

public import Nuttall.DeficitIHilbertOrigin
public import Nuttall.DeficitIHilbertTail
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Order.Filter.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

public section

namespace Nuttall.DeficitI

open MeasureTheory Set Filter
open scoped Topology

theorem hilbertSinc_integral_eq_sine {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, Real.sinc x) =
      ∫ x in a..b, Real.sin x / x := by
  apply intervalIntegral.integral_congr_Ioo_of_le hab
  intro x hx
  exact Real.sinc_of_ne_zero
    (ne_of_gt (ha.trans_lt hx.1))

/-- The constant is constructed by completeness,
without evaluating it. -/
theorem hilbertSine_joint_limit :
    ∃ D : ℝ, |D| ≤ 3 ∧
      ∀ ε R : ℝ, 0 < ε → ε ≤ R →
        |(∫ x in ε..R, Real.sin x / x) - D| ≤
          ε + 2 / R := by
  let F : ℝ → ℝ :=
    fun b => ∫ x in (0 : ℝ)..b, Real.sinc x
  have hsub (a b : ℝ) :
      F b - F a = ∫ x in a..b, Real.sinc x := by
    have h :=
      intervalIntegral.integral_add_adjacent_intervals
        (Real.continuous_sinc.intervalIntegrable
          (μ := volume) 0 a)
        (Real.continuous_sinc.intervalIntegrable
          (μ := volume) a b)
    dsimp [F]
    linarith only [h]
  have htail {a b : ℝ}
      (ha : 0 < a) (hab : a ≤ b) :
      |F b - F a| ≤ 2 / a := by
    rw [hsub, hilbertSinc_integral_eq_sine ha.le hab]
    exact hilbertSine_tail_bound ha hab
  have hC : CauchySeq F := by
    apply Metric.cauchySeq_iff'.2
    intro δ hδ
    have hN : 0 < 2 / δ + 1 := by positivity
    refine ⟨2 / δ + 1, ?_⟩
    intro b hb
    rw [Real.dist_eq]
    refine (htail hN hb).trans_lt ?_
    apply (div_lt_iff₀ hN).2
    have h : (2 / δ + 1) * δ = 2 + δ := by
      field_simp [hδ.ne'] <;> ring
    rw [mul_comm δ, h]
    linarith only [hδ]
  obtain ⟨D, hD⟩ :=
    cauchySeq_tendsto_of_complete hC
  refine ⟨D, ?_, ?_⟩
  · have hlim :
        Tendsto (fun b => |F b|) atTop (𝓝 |D|) :=
      (continuous_abs.tendsto D).comp hD
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)]
      with b hb
    have h1 : |F 1| ≤ 1 :=
      hilbertSinc_origin_bound zero_le_one
    calc
      |F b| = |F 1 + (F b - F 1)| := by
        congr 1 <;> ring
      _ ≤ |F 1| + |F b - F 1| :=
        abs_add_le _ _
      _ ≤ 1 + 2 / 1 :=
        add_le_add h1 (htail zero_lt_one hb)
      _ = 3 := by norm_num
  · intro ε R hε hεR
    let J : ℝ :=
      ∫ x in ε..R, Real.sin x / x
    change |J - D| ≤ ε + 2 / R
    have hJ : F R - F ε = J := by
      rw [hsub,
        hilbertSinc_integral_eq_sine hε.le hεR]
    have hlim :
        Tendsto (fun b => |J - F b|)
          atTop (𝓝 |J - D|) :=
      (continuous_abs.tendsto (J - D)).comp
        (tendsto_const_nhds.sub hD)
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop R]
      with b hb
    have heq :
        J - F b = -(F ε + (F b - F R)) := by
      linarith only [hJ]
    rw [heq, abs_neg]
    have h0 : |F ε| ≤ ε :=
      hilbertSinc_origin_bound hε.le
    exact (abs_add_le _ _).trans
      (add_le_add h0
        (htail (hε.trans_le hεR) hb))

/-- The joint cutoff filter is not trivial. -/
theorem hilbertSine_cutoff_filter_neBot :
    NeBot ((𝓝[>] (0 : ℝ)) ×ˢ
      (atTop : Filter ℝ)) := by
  exact Filter.prod_neBot.2
    ⟨nhdsGT_neBot_of_exists_gt
      ⟨1, zero_lt_one⟩, inferInstance⟩

/-- The same constant and bound, now with
the independent joint filter. -/
theorem hilbertSine_joint_limit_filter :
    ∃ D : ℝ, |D| ≤ 3 ∧
      (∀ ε R : ℝ, 0 < ε → ε ≤ R →
        |(∫ x in ε..R, Real.sin x / x) - D| ≤
          ε + 2 / R) ∧
      Tendsto
        (fun p : ℝ × ℝ =>
          ∫ x in p.1..p.2, Real.sin x / x)
        ((𝓝[>] (0 : ℝ)) ×ˢ
          (atTop : Filter ℝ)) (𝓝 D) := by
  obtain ⟨D, hD, herr⟩ := hilbertSine_joint_limit
  refine ⟨D, hD, herr, ?_⟩
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have he0 : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      0 < e :=
    self_mem_nhdsWithin
  have he1 : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ),
      e < min 1 (δ / 2) :=
    nhdsWithin_le_nhds
      (Iio_mem_nhds
        (lt_min zero_lt_one (by linarith)))
  have hR : ∀ᶠ r : ℝ in atTop,
      max 1 (4 / δ) < r :=
    eventually_gt_atTop _
  filter_upwards [(he0.and he1).prod_mk hR]
    with p hp
  rcases hp with ⟨⟨he, hemin⟩, hrmax⟩
  have hehalf :=
    hemin.trans_le (min_le_right 1 (δ / 2))
  have heone :=
    hemin.trans_le (min_le_left 1 (δ / 2))
  have hrone :=
    (le_max_left 1 (4 / δ)).trans_lt hrmax
  have hrpos : 0 < p.2 :=
    zero_lt_one.trans hrone
  have h4 : 4 < p.2 * δ :=
    (div_lt_iff₀ hδ).1
      ((le_max_right 1 (4 / δ)).trans_lt hrmax)
  have hrhalf : 2 / p.2 < δ / 2 := by
    apply (div_lt_iff₀ hrpos).2
    nlinarith only [h4]
  rw [Real.dist_eq]
  exact
    (herr p.1 p.2 he (heone.trans hrone).le).trans_lt
      (by linarith only [hehalf, hrhalf])

end Nuttall.DeficitI
