import Nuttall.DeficitISlitDeformation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Nuttall.DeficitI.VerticalRoot

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.VerticalSlit
open Nuttall.DeficitI.SlitDeformation
open scoped Topology Interval

noncomputable section

def radicand (a b : ℝ) (w : ℂ) : ℂ :=
  (w - (a : ℂ))^2 + (b : ℂ)^2

def rootSpec (a b : ℝ) (w T : ℂ) : Prop :=
  T^2 = radicand a b w ∧
    ‖w - (a : ℂ) - T‖ < b

theorem rootSpec_unique
    {a b : ℝ} {w T U : ℂ}
    (hb : 0 < b)
    (hT : rootSpec a b w T)
    (hU : rootSpec a b w U) :
    T = U := by
  have hTs := hT.1
  have hUs := hU.1
  have hfac : (T-U)*(T+U) = 0 := by
    linear_combination hTs - hUs

  rcases mul_eq_zero.mp hfac with h | h
  · exact sub_eq_zero.mp h
  · have he : U = -T := by
      linear_combination h

    have hp :
        (w-(a : ℂ)-T)*(w-(a : ℂ)-U) =
          -(b : ℂ)^2 := by
      calc
        _ = (w-(a : ℂ))^2-T^2 := by
          rw [he]
          ring
        _ = _ := by
          rw [hTs]
          unfold radicand
          ring

    have hn := congrArg (fun z : ℂ => ‖z‖) hp
    rw [norm_mul, norm_neg, norm_pow,
      Complex.norm_of_nonneg hb.le] at hn

    have H :
        ‖w-(a : ℂ)-T‖ *
          ‖w-(a : ℂ)-U‖ < b*b := calc
      _ ≤ ‖w-(a : ℂ)-T‖ * b :=
        mul_le_mul_of_nonneg_left hU.2.le
          (norm_nonneg _)
      _ < _ := mul_lt_mul_of_pos_right hT.2 hb

    exfalso
    nlinarith only [H, hn]

/-- The selected root. The fallback value is
irrelevant wherever rootSpec has a witness. -/
def verticalRoot (a b : ℝ) (w : ℂ) : ℂ := by
  classical
  exact if h : ∃ T : ℂ, rootSpec a b w T
    then Classical.choose h
    else 0

theorem verticalRoot_spec_of_exists
    {a b : ℝ} {w : ℂ}
    (h : ∃ T : ℂ, rootSpec a b w T) :
    rootSpec a b w (verticalRoot a b w) := by
  classical
  rw [verticalRoot, dif_pos h]
  exact Classical.choose_spec h

theorem verticalRoot_spec
    {a b : ℝ} {w : ℂ}
    (hb : 0 < b)
    (hoff : ∀ x ∈ Icc (-1 : ℝ) 1,
      w ≠ verticalPoint a b x) :
    rootSpec a b w (verticalRoot a b w) := by
  obtain ⟨T, hsq, hgap, _, _⟩ :=
    vertical_cauchy_off_slit hb hoff
  exact verticalRoot_spec_of_exists
    ⟨T, hsq, hgap⟩

private theorem radicand_ne_zero
    {a b : ℝ} {w : ℂ}
    (hoff : ∀ x ∈ Icc (-1 : ℝ) 1,
      w ≠ verticalPoint a b x) :
    radicand a b w ≠ 0 := by
  have h₁ := hoff 1 (by norm_num)
  have h₂ := hoff (-1) (by norm_num)

  have hf : radicand a b w =
      (w-verticalPoint a b 1) *
        (w-verticalPoint a b (-1)) := by
    symm
    unfold verticalPoint verticalScale radicand
    calc
      _ = (w-(a : ℂ))^2 -
          ((b : ℂ)*Complex.I)^2 := by
        push_cast
        ring
      _ = _ := by
        rw [mul_pow, Complex.I_sq]
        ring

  rw [hf]
  exact mul_ne_zero
    (sub_ne_zero.mpr h₁)
    (sub_ne_zero.mpr h₂)

def localRatio (a b : ℝ) (w z : ℂ) : ℂ :=
  radicand a b z / radicand a b w

def localRoot (a b : ℝ) (w z : ℂ) : ℂ :=
  verticalRoot a b w *
    Complex.exp (Complex.log
      (localRatio a b w z) / 2)

/-- The selected root agrees locally with a
holomorphic root whose log argument stays
inside the disk of radius 1/2 around 1. -/
theorem vertical_root_local
    {a b : ℝ} {w : ℂ}
    (hb : 0 < b)
    (hoff : ∀ x ∈ Icc (-1 : ℝ) 1,
      w ≠ verticalPoint a b x) :
    DifferentiableAt ℂ (verticalRoot a b) w ∧
    ∃ R > 0, ∀ z ∈ Metric.ball w R,
      ‖localRatio a b w z-1‖ < 1/2 ∧
      verticalRoot a b z = localRoot a b w z := by

  have hP := radicand_ne_zero hoff
  have hT := verticalRoot_spec hb hoff

  let F : ℂ → ℂ := localRatio a b w
  let G : ℂ → ℂ := localRoot a b w

  have hF : Differentiable ℂ F := by
    have hdiff : Differentiable ℂ (radicand a b) := by
      unfold radicand
      fun_prop
    exact hdiff.div_const _

  have hF0 : F w = 1 := by
    exact div_self hP

  have hslit : F w ∈ Complex.slitPlane := by
    rw [hF0]
    exact Complex.one_mem_slitPlane

  have hlog : DifferentiableAt ℂ
      (fun z => Complex.log (F z)) w :=
    (Complex.differentiableAt_log hslit).comp
      w (hF w)

  have hG : DifferentiableAt ℂ G w := by
    change DifferentiableAt ℂ
      (fun z => verticalRoot a b w *
        Complex.exp (Complex.log (F z)/2)) w
    exact (hlog.div_const (2:ℂ)).cexp.const_mul _

  have hG0 : G w = verticalRoot a b w := by
    change verticalRoot a b w *
      Complex.exp (Complex.log (F w)/2) =
      verticalRoot a b w
    rw [hF0, Complex.log_one, zero_div,
      Complex.exp_zero, mul_one]

  have hFc : ContinuousAt
      (fun z => ‖F z-1‖) w :=
    ((hF w).continuousAt.sub
      continuousAt_const).norm

  have hsmall : ∀ᶠ z in 𝓝 w,
      ‖F z-1‖ < (1/2 : ℝ) :=
    hFc.eventually_lt continuousAt_const
      (by rw [hF0]; norm_num)

  have hGc : ContinuousAt
      (fun z : ℂ => ‖z-(a : ℂ)-G z‖) w :=
    ((continuousAt_id.sub continuousAt_const).sub
      hG.continuousAt).norm

  have hgap : ∀ᶠ z in 𝓝 w,
      ‖z-(a : ℂ)-G z‖ < b :=
    hGc.eventually_lt continuousAt_const
      (by rw [hG0]; exact hT.2)

  have hmatch :
      verticalRoot a b =ᶠ[𝓝 w] G := by
    filter_upwards [hsmall, hgap] with z hz hg

    have hz0 : F z ≠ 0 := by
      intro e
      rw [e, zero_sub, norm_neg, norm_one] at hz
      norm_num at hz

    have hExp :
        (Complex.exp
          (Complex.log (F z)/2))^2 = F z := by
      rw [pow_two, ← Complex.exp_add,
        show Complex.log (F z)/2 +
          Complex.log (F z)/2 =
          Complex.log (F z) by ring,
        Complex.exp_log hz0]

    have hGsq : G z ^ 2 = radicand a b z := by
      change (verticalRoot a b w *
        Complex.exp (Complex.log (F z)/2))^2 =
        radicand a b z
      rw [mul_pow, hExp, hT.1]
      change radicand a b w *
        (radicand a b z / radicand a b w) =
        radicand a b z
      field_simp [hP] <;> ring

    have hspec : rootSpec a b z (G z) :=
      ⟨hGsq, hg⟩

    exact rootSpec_unique hb
      (verticalRoot_spec_of_exists ⟨G z, hspec⟩)
      hspec

  refine ⟨hG.congr_of_eventuallyEq hmatch, ?_⟩
  exact Metric.eventually_nhds_iff_ball.mp
    (hsmall.and hmatch)

theorem vertical_root_holomorphic
    {a b : ℝ} {w : ℂ}
    (hb : 0 < b)
    (hoff : ∀ x ∈ Icc (-1 : ℝ) 1,
      w ≠ verticalPoint a b x) :
    DifferentiableAt ℂ (verticalRoot a b) w :=
  (vertical_root_local hb hoff).1

theorem vertical_root_holomorphicOn
    {a b : ℝ} (hb : 0 < b) :
    DifferentiableOn ℂ (verticalRoot a b)
      {w | ∀ x ∈ Icc (-1 : ℝ) 1,
        w ≠ verticalPoint a b x} := by
  intro w hw
  exact (vertical_root_holomorphic hb hw).differentiableWithinAt

#print axioms rootSpec_unique
#print axioms verticalRoot_spec
#print axioms vertical_root_local
#print axioms vertical_root_holomorphic
#print axioms vertical_root_holomorphicOn

end

end Nuttall.DeficitI.VerticalRoot
