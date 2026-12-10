import Nuttall.DeficitIAiryPhysical
import Nuttall.DeficitIAiryContourFTC
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

namespace Nuttall.DeficitI.Airy.VerticalShift

open MeasureTheory Filter Set
open scoped Topology Interval

noncomputable section

def integrand (z : ℂ) (k : ℕ) (w : ℂ) : ℂ :=
  w^k * Complex.exp
    (((1 / 3 : ℝ) : ℂ) * w^3 - z*w)

def onLine (z : ℂ) (k : ℕ) (u t : ℝ) : ℂ :=
  integrand z k (Majorant.line u t)

def bound (m M L t : ℝ) : ℝ :=
  (1 + M^2 + t^2) * Majorant.gaussian m M L t

/-- Uniform domination on a positive vertical strip. -/
theorem onLine_bound
    (z : ℂ) (k : ℕ) (hk : k ≤ 1)
    (m M L u t : ℝ)
    (hm : 0 < m)
    (hmu : m ≤ u)
    (huM : u ≤ M)
    (hz : ‖z‖ ≤ L) :
    ‖onLine z k u t‖ ≤ bound m M L t := by

  have hu : 0 ≤ u := hm.le.trans hmu
  have hu2 : u^2 ≤ M^2 :=
    pow_le_pow_left₀ hu huM 2

  have hn : ‖Majorant.line u t‖^2 = u^2+t^2 := by
    simpa only [Majorant.line, Connector.point] using
      Connector.point_norm_sq u t

  have hp : ‖Majorant.line u t‖^k ≤
      1+M^2+t^2 := by
    interval_cases k
    · simp only [pow_zero]
      nlinarith only [sq_nonneg M, sq_nonneg t]
    · simp only [pow_one]
      nlinarith only [
        hn, hu2,
        sq_nonneg (‖Majorant.line u t‖ - 1/2)]

  change
    ‖(Majorant.line u t)^k *
      Majorant.kernel z u t‖ ≤ bound m M L t

  rw [norm_mul, norm_pow, bound]

  exact mul_le_mul hp
    (Majorant.kernel_bound
      z m M L u t hm hmu huM hz)
    (norm_nonneg _) (by positivity)

private theorem bound_split (m M L : ℝ) :
    bound m M L =
      fun t : ℝ =>
        Real.exp (Majorant.C m M L) *
          ((1+M^2)*Real.exp (-(m/2)*t^2) +
            t^2*Real.exp (-(m/2)*t^2)) := by
  funext t
  unfold bound Majorant.gaussian
  ring

theorem bound_integrable
    (m M L : ℝ) (hm : 0 < m) :
    Integrable (bound m M L) := by

  have hb : 0 < m/2 := by positivity
  have h0 := integrable_exp_neg_mul_sq hb

  have h2 :
      Integrable (fun t : ℝ =>
        t^2*Real.exp (-(m/2)*t^2)) := by
    simpa only [Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq
        hb (s := (2 : ℝ)) (by norm_num)

  rw [bound_split]
  exact ((h0.const_mul (1+M^2)).add h2).const_mul _

theorem bound_tendsto_zero
    (m M L : ℝ) (hm : 0 < m) :
    Tendsto (bound m M L) atTop (𝓝 0) := by

  have hb : 0 < m/2 := by positivity

  have hsq :
      Tendsto (fun R : ℝ => R^2) atTop atTop :=
    tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)

  have h0 :
      Tendsto (fun R : ℝ =>
        Real.exp (-(m/2)*R^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,
      Real.rpow_zero, one_mul] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        0 (m/2) hb).comp hsq

  have h2 :
      Tendsto (fun R : ℝ =>
        R^2*Real.exp (-(m/2)*R^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,
      Real.rpow_one] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
        1 (m/2) hb).comp hsq

  rw [bound_split]

  simpa only [mul_zero, add_zero] using
    ((h0.const_mul (1+M^2)).add h2).const_mul
      (Real.exp (Majorant.C m M L))

theorem bound_even (m M L t : ℝ) :
    bound m M L (-t) = bound m M L t := by
  simp only [bound, Majorant.gaussian, neg_sq]

theorem onLine_integrable
    (z : ℂ) (k : ℕ) (hk : k ≤ 1)
    (m M L u : ℝ)
    (hm : 0 < m)
    (hmu : m ≤ u)
    (huM : u ≤ M)
    (hz : ‖z‖ ≤ L) :
    Integrable (onLine z k u) := by

  have hc : Continuous (onLine z k u) := by
    unfold onLine integrand Majorant.line
    fun_prop

  refine (bound_integrable m M L hm).mono'
    hc.aestronglyMeasurable ?_

  exact Eventually.of_forall fun t =>
    onLine_bound z k hk m M L u t
      hm hmu huM hz

def cut (z : ℂ) (k : ℕ) (u R : ℝ) : ℂ :=
  ∫ t : ℝ in -R..R, onLine z k u t

def edge (z : ℂ) (k : ℕ) (a b h : ℝ) : ℂ :=
  ∫ u : ℝ in a..b, onLine z k u h

/-- Exact uniform bound for either horizontal edge.
The interval may have either orientation. -/
theorem edge_bound
    (z : ℂ) (k : ℕ) (hk : k ≤ 1)
    (m M L a b h : ℝ)
    (hm : 0 < m)
    (hma : m ≤ a) (haM : a ≤ M)
    (hmb : m ≤ b) (hbM : b ≤ M)
    (hz : ‖z‖ ≤ L) :
    ‖edge z k a b h‖ ≤
      bound m M L h * abs (b-a) := by

  unfold edge

  apply intervalIntegral.norm_integral_le_of_norm_le_const

  intro u hu

  have hu' : u ∈ uIcc a b :=
    Set.uIoc_subset_uIcc hu

  rcases Set.mem_uIcc.mp hu' with H | H

  · exact onLine_bound z k hk m M L u h hm
      (hma.trans H.1) (H.2.trans hbM) hz

  · exact onLine_bound z k hk m M L u h hm
      (hmb.trans H.1) (H.2.trans haM) hz

/-- Exact rectangle identity from the existing
complex affine FTC, with no decay assumptions. -/
theorem finite_shift_identity
    (z : ℂ) (k : ℕ) (a b R : ℝ) :
    Complex.I * cut z k a R =
      Complex.I * cut z k b R +
        edge z k a b (-R) -
        edge z k a b R := by

  let F : ℂ → ℂ := integrand z k

  have hd : Differentiable ℂ F := by
    unfold F integrand
    fun_prop

  obtain ⟨P, hP₀⟩ := hd.isExactOn_univ

  have hP (w : ℂ) : HasDerivAt P (F w) w :=
    hP₀ w (Set.mem_univ w)

  have hV (u : ℝ) :
      Complex.I * cut z k u R =
        P (Majorant.line u R) -
          P (Majorant.line u (-R)) := by

    simpa only [cut, onLine, F, Majorant.line] using
      Contour.airy_affine_integral_eq_primitive_sub
        F P hd.continuous hP
        (u : ℂ) Complex.I (-R) R

  have hE (h : ℝ) :
      edge z k a b h =
        P (Majorant.line b h) -
          P (Majorant.line a h) := by

    simpa only [edge, onLine, F, Majorant.line,
      mul_one, one_mul, add_comm] using
      Contour.airy_affine_integral_eq_primitive_sub
        F P hd.continuous hP
        ((h : ℂ)*Complex.I) 1 a b

  rw [hV a, hV b, hE (-R), hE R]
  ring

/-- Independence of every positive vertical line
in the fixed strip, for both required moments. -/
theorem vertical_integral_eq_on_strip
    (z : ℂ) (k : ℕ) (hk : k ≤ 1)
    (m M L a b : ℝ)
    (hm : 0 < m)
    (hma : m ≤ a) (haM : a ≤ M)
    (hmb : m ≤ b) (hbM : b ≤ M)
    (hz : ‖z‖ ≤ L) :
    (∫ t : ℝ, onLine z k a t) =
      ∫ t : ℝ, onLine z k b t := by

  have hV (u : ℝ) (hmu : m ≤ u) (huM : u ≤ M) :
      Tendsto (fun R : ℝ =>
        Complex.I * cut z k u R) atTop
        (𝓝 (Complex.I *
          (∫ t : ℝ, onLine z k u t))) := by

    unfold cut

    exact
      (intervalIntegral_tendsto_integral
        (onLine_integrable z k hk m M L u
          hm hmu huM hz)
        tendsto_neg_atTop_atBot
        tendsto_id).const_mul Complex.I

  have hB :
      Tendsto (fun R : ℝ =>
        bound m M L R * abs (b-a))
        atTop (𝓝 0) := by

    simpa only [zero_mul] using
      (bound_tendsto_zero m M L hm).mul_const
        (abs (b-a))

  have hp : Tendsto (edge z k a b) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hB

    exact Eventually.of_forall fun R =>
      edge_bound z k hk m M L a b R
        hm hma haM hmb hbM hz

  have hn :
      Tendsto (fun R : ℝ =>
        edge z k a b (-R)) atTop (𝓝 0) := by

    refine squeeze_zero_norm' ?_ hB

    exact Eventually.of_forall fun R => by
      rw [← bound_even m M L R]
      exact edge_bound z k hk m M L a b (-R)
        hm hma haM hmb hbM hz

  have hRight :
      Tendsto
        (fun R : ℝ =>
          Complex.I * cut z k b R +
            edge z k a b (-R) -
            edge z k a b R)
        atTop
        (𝓝 (Complex.I *
          (∫ t : ℝ, onLine z k b t))) := by

    simpa only [add_zero, sub_zero] using
      ((hV b hmb hbM).add hn).sub hp

  have heq :
      (fun R : ℝ => Complex.I * cut z k a R) =
        (fun R : ℝ => Complex.I * cut z k b R +
          edge z k a b (-R) -
          edge z k a b R) :=
    funext (finite_shift_identity z k a b)

  rw [← heq] at hRight

  exact mul_left_cancel₀ Complex.I_ne_zero
    (tendsto_nhds_unique
      (hV a hma haM) hRight)

/-- Any two positive vertical lines, without
an ordering assumption on a and b. -/
theorem vertical_integral_independent
    (z : ℂ) (k : ℕ) (hk : k ≤ 1)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ t : ℝ, onLine z k a t) =
      ∫ t : ℝ, onLine z k b t :=

  vertical_integral_eq_on_strip
    z k hk (min a b) (max a b) ‖z‖ a b
    (lt_min ha hb)
    (min_le_left a b) (le_max_left a b)
    (min_le_right a b) (le_max_right a b)
    le_rfl

end

end Nuttall.DeficitI.Airy.VerticalShift

#print axioms Nuttall.DeficitI.Airy.VerticalShift.edge_bound
#print axioms Nuttall.DeficitI.Airy.VerticalShift.bound_tendsto_zero
#print axioms Nuttall.DeficitI.Airy.VerticalShift.finite_shift_identity
#print axioms Nuttall.DeficitI.Airy.VerticalShift.vertical_integral_eq_on_strip
#print axioms Nuttall.DeficitI.Airy.VerticalShift.vertical_integral_independent
