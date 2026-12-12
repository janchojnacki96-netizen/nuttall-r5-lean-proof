import Nuttall.DeficitICurvedQuarterRoot
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded

namespace Nuttall.DeficitI.CurvedRoot

open Complex Set Filter Metric Bornology
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedQuarterRoot
open scoped Topology

noncomputable section

def curvedCut (b : ℝ) (χ : ℝ → ℝ) : Set ℂ :=
  {w | w.im ∈ Icc (-b) b ∧ w.re = χ w.im}

def closedBand (a b : ℝ)
    (χ : ℝ → ℝ) : Set ℂ :=
  {w | w.im ∈ Icc (-b) b ∧
    a ≤ w.re ∧ w.re ≤ χ w.im}

def curvedRoot (a b : ℝ)
    (χ : ℝ → ℝ) (w : ℂ) : ℂ :=
  (w-cartPoint a (-b)) *
    curvedGamma a b χ w ^ 2

/-! Closed and compact geometric patches. -/

theorem curvedCut_closed
    {b : ℝ} {χ : ℝ → ℝ}
    (hc : ContinuousOn χ (Icc (-b) b)) :
    IsClosed (curvedCut b χ) := by
  let S := Complex.im ⁻¹' Icc (-b) b

  have hs : IsClosed S :=
    isClosed_Icc.preimage Complex.continuous_im

  have hχc : ContinuousOn
      (fun z : ℂ => χ z.im) S :=
    hc.comp' Complex.continuous_im.continuousOn
      (fun _ hz => hz)

  exact hs.isClosed_eq
    Complex.continuous_re.continuousOn hχc

theorem closedBand_closed
    {a b : ℝ} {χ : ℝ → ℝ}
    (hc : ContinuousOn χ (Icc (-b) b)) :
    IsClosed (closedBand a b χ) := by
  let S := Complex.im ⁻¹' Icc (-b) b

  have hs : IsClosed S :=
    isClosed_Icc.preimage Complex.continuous_im

  have hχc : ContinuousOn
      (fun z : ℂ => χ z.im) S :=
    hc.comp' Complex.continuous_im.continuousOn
      (fun _ hz => hz)

  have H := hs.isClosed_le
    Complex.continuous_re.continuousOn hχc

  have H' : IsClosed {z : ℂ | a ≤ z.re} :=
    isClosed_le continuous_const Complex.continuous_re

  convert H.inter H' using 1
  ext z
  simp [closedBand, S, and_assoc,
    and_left_comm, and_comm]

theorem closedBand_compact
    {a b : ℝ} {χ : ℝ → ℝ}
    (hc : ContinuousOn χ (Icc (-b) b)) :
    IsCompact (closedBand a b χ) := by

  obtain ⟨C,hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hc

  refine Metric.isCompact_iff_isClosed_bounded.mpr
    ⟨closedBand_closed hc,?_⟩

  apply isBounded_iff_forall_norm_le.mpr

  refine ⟨|a|+C+b,?_⟩
  intro z hz

  have hχ := hC z.im hz.1
  rw [Real.norm_eq_abs] at hχ

  have hC0 := (abs_nonneg _).trans hχ

  have hR : |z.re| ≤ |a|+C := by
    apply abs_le.mpr
    constructor
    · linarith [hz.2.1, neg_abs_le a]
    · linarith [hz.2.2, le_abs_self (χ z.im),
        abs_nonneg a]

  have hI : |z.im| ≤ b :=
    abs_le.mpr hz.1

  calc
    ‖z‖ = ‖(z.re:ℂ)+(z.im:ℂ)*Complex.I‖ := by
      rw [Complex.re_add_im]
    _ ≤ _ := norm_add_le _ _
    _ = |z.re|+|z.im| := by
      simp [norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
    _ ≤ _ := by linarith

private theorem endpoints_mem_cut
    {a b : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b)
    (hL : χ (-b) = a)
    (hR : χ b = a) :
    cartPoint a b ∈ curvedCut b χ ∧
      cartPoint a (-b) ∈ curvedCut b χ := by
  constructor <;>
    simp [curvedCut,hL,hR,
      show -b ≤ b by linarith]

private theorem oldSlit_subset_band
    {a b : ℝ} {χ : ℝ → ℝ}
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y) :
    oldSlit a b ⊆ closedBand a b χ := by
  intro z hz
  refine ⟨⟨hz.2.1.le,hz.2.2.le⟩,
    hz.1.ge,?_⟩
  rw [hz.1]
  exact (hχ z.im hz.2).le

private theorem between_subset_band
    (a b : ℝ) (χ : ℝ → ℝ) :
    betweenCuts a b χ ⊆ closedBand a b χ := by
  intro z hz
  exact ⟨⟨hz.1.1.le,hz.1.2.le⟩,
    hz.2.1.le,hz.2.2.le⟩

/-! Algebraic square and endpoint behavior. -/

theorem curvedRoot_square
    {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hA : w ≠ cartPoint a b)
    (hB : w ≠ cartPoint a (-b)) :
    curvedRoot a b χ w ^ 2 =
      (w-cartPoint a b)*(w-cartPoint a (-b)) := by

  have H := curvedGamma_fourth
    (χ := χ) hA hB

  unfold curvedRoot

  rw [mul_pow, ← pow_mul, H]

  unfold cutRatio
  field_simp [sub_ne_zero.mpr hB] <;> ring

theorem curvedRoot_ne_zero
    {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hB : w ≠ cartPoint a (-b)) :
    curvedRoot a b χ w ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr hB)
    (pow_ne_zero 2 (curvedGamma_ne_zero a b χ w))

theorem curvedRoot_norm_sq
    {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hA : w ≠ cartPoint a b)
    (hB : w ≠ cartPoint a (-b)) :
    ‖curvedRoot a b χ w‖^2 =
      ‖w-cartPoint a b‖ *
        ‖w-cartPoint a (-b)‖ := by

  have H := congrArg (fun z : ℂ => ‖z‖)
    (curvedRoot_square (χ := χ) hA hB)

  simpa only [norm_pow,norm_mul] using H

theorem endpoints_distance (a b : ℝ)
    (hb : 0 < b) :
    ‖cartPoint a b-cartPoint a (-b)‖ = 2*b := by

  have H :
      cartPoint a b-cartPoint a (-b) =
        Complex.I*((2*b:ℝ):ℂ) := by
    unfold cartPoint
    push_cast
    ring

  rw [H,norm_mul,Complex.norm_I,
    Complex.norm_of_nonneg (by positivity),
    one_mul]

private theorem other_endpoint_bounds
    {A B w : ℂ} {b : ℝ}
    (hAB : ‖A-B‖ = 2*b)
    (hw : ‖w-A‖ ≤ b) :
    b ≤ ‖w-B‖ ∧ ‖w-B‖ ≤ 3*b := by

  have H₁ := norm_sub_le (w-B) (w-A)
  rw [show (w-B)-(w-A)=A-B by ring,
    hAB] at H₁

  have H₂ := norm_add_le (w-A) (A-B)
  rw [show (w-A)+(A-B)=w-B by ring,
    hAB] at H₂

  constructor <;> linarith

theorem curvedRoot_endpoint_bounds
    {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b)
    (hA : w ≠ cartPoint a b)
    (hB : w ≠ cartPoint a (-b)) :

    let A := cartPoint a b
    let B := cartPoint a (-b)
    let T := curvedRoot a b χ w

    (‖w-A‖ ≤ b →
      b*‖w-A‖ ≤ ‖T‖^2 ∧
      ‖T‖^2 ≤ 3*b*‖w-A‖) ∧

    (‖w-B‖ ≤ b →
      b*‖w-B‖ ≤ ‖T‖^2 ∧
      ‖T‖^2 ≤ 3*b*‖w-B‖) := by

  intro A B T

  have hN := curvedRoot_norm_sq
    (χ := χ) hA hB

  have hAB : ‖A-B‖ = 2*b :=
    endpoints_distance a b hb

  have hBA : ‖B-A‖ = 2*b := by
    rw [norm_sub_rev,hAB]

  constructor
  · intro hw
    obtain ⟨hl,hh⟩ :=
      other_endpoint_bounds hAB hw
    change b*‖w-A‖ ≤ ‖T‖^2 ∧
      ‖T‖^2 ≤ 3*b*‖w-A‖
    rw [show ‖T‖^2 = ‖w-A‖*‖w-B‖ from hN]
    constructor
    · simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left hl
          (norm_nonneg (w-A))
    · simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left hh
          (norm_nonneg (w-A))
  · intro hw
    obtain ⟨hl,hh⟩ :=
      other_endpoint_bounds hBA hw
    rw [show ‖T‖^2 = ‖w-A‖*‖w-B‖ from hN]
    exact ⟨
      mul_le_mul_of_nonneg_right hl (norm_nonneg _),
      mul_le_mul_of_nonneg_right hh (norm_nonneg _)⟩

/-! Global holomorphic wrapper. -/

private theorem ratio_slit_off_J
    {a b : ℝ} {w : ℂ}
    (hb : 0 < b)
    (hA : w ≠ cartPoint a b)
    (hB : w ≠ cartPoint a (-b))
    (hJ : w ∉ oldSlit a b) :
    cutRatio a b w ∈ Complex.slitPlane := by

  have hN := Complex.normSq_pos.mpr
    (sub_ne_zero.mpr hB)

  apply Complex.mem_slitPlane_iff.mpr

  by_cases hx : w.re = a
  · left
    rw [cutRatio_re_on_vertical hx]

    have hiy : w.im ≠ -b := by
      intro E
      apply hB
      exact Complex.ext (by simpa using hx)
        (by simpa using E)

    have hia : w.im ≠ b := by
      intro E
      apply hA
      exact Complex.ext (by simpa using hx)
        (by simpa using E)

    apply div_pos _ hN

    by_cases H : w.im < -b
    · exact mul_pos_of_neg_of_neg
        (by linarith) (by linarith)
    · have hlow : -b < w.im := by
        rcases lt_or_gt_of_ne hiy with H' | H'
        · exact (H H').elim
        · exact H'

      have hhigh : b < w.im := by
        rcases lt_or_gt_of_ne hia with H' | H'
        · exact (hJ ⟨hx,hlow,H'⟩).elim
        · exact H'

      exact mul_pos (sub_pos.mpr hhigh)
        (by linarith)

  · right
    rw [cutRatio_im]
    exact div_ne_zero
      (mul_ne_zero (by positivity)
        (sub_ne_zero.mpr (Ne.symm hx)))
      hN.ne'

private theorem principalRatio_diff
    {a b : ℝ} {w : ℂ}
    (hB : w ≠ cartPoint a (-b))
    (hs : cutRatio a b w ∈ Complex.slitPlane) :
    DifferentiableAt ℂ
      (fun z => principalQuarter
        (cutRatio a b z)) w := by

  have hB' := sub_ne_zero.mpr hB

  have hr : DifferentiableAt ℂ
      (cutRatio a b) w := by
    unfold cutRatio
    fun_prop (disch := assumption)

  have H :=
    (Complex.differentiableAt_log hs).comp w hr

  exact Complex.differentiableAt_exp.comp w
    (H.div_const (4:ℂ))

theorem curvedGamma_global_diff
    {a b : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b)
    (hc : ContinuousOn χ (Icc (-b) b))
    (hL : χ (-b) = a)
    (hR : χ b = a)
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hw : w ∉ curvedCut b χ) :
    DifferentiableAt ℂ (curvedGamma a b χ) w := by

  have hends := endpoints_mem_cut hb hL hR

  have hA : w ≠ cartPoint a b := by
    intro E
    exact hw (E.symm ▸ hends.1)

  have hB : w ≠ cartPoint a (-b) := by
    intro E
    exact hw (E.symm ▸ hends.2)

  by_cases hS : w ∈ closedBand a b χ

  · have hy : w.im ∈ Ioo (-b) b := by
      constructor
      · by_contra! H
        have E : w.im = -b :=
          le_antisymm H hS.1.1
        apply hw
        refine ⟨hS.1,
          le_antisymm hS.2.2 ?_⟩
        rw [E,hL]
        exact hS.2.1
      · by_contra! H
        have E : w.im = b :=
          le_antisymm hS.1.2 H
        apply hw
        refine ⟨hS.1,
          le_antisymm hS.2.2 ?_⟩
        rw [E,hR]
        exact hS.2.1

    have hc' : ContinuousAt χ w.im :=
      (hc w.im hS.1).continuousAt
        (Icc_mem_nhds hy.1 hy.2)

    rcases eq_or_lt_of_le hS.2.1 with hx | hx

    · exact (curvedGamma_glue_J
        ⟨hx.symm,hy⟩ (hχ w.im hy) hc').2

    · have hgap : w.re < χ w.im := by
        rcases eq_or_lt_of_le hS.2.2 with E | E
        · exact (hw ⟨hS.1,E⟩).elim
        · exact E

      have hY :
          ∀ᶠ z in 𝓝 w,
            z.im ∈ Ioo (-b) b :=
        Complex.continuous_im.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hy)

      have hX :
          ∀ᶠ z in 𝓝 w, a < z.re :=
        continuousAt_const.eventually_lt
          Complex.continuous_re.continuousAt hx

      have hG :
          ∀ᶠ z in 𝓝 w, z.re < χ z.im :=
        Complex.continuous_re.continuousAt.eventually_lt
          (hc'.comp
            Complex.continuous_im.continuousAt)
          hgap

      have he :
          curvedGamma a b χ =ᶠ[𝓝 w]
            (fun z => Complex.I*
              principalQuarter (cutRatio a b z)) := by
        filter_upwards [hY,hX,hG]
          with z hzY hzX hzG
        exact gamma_between_cuts hb
          ⟨hzY,hzX,hzG⟩

      have hs : cutRatio a b w ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr
          (Or.inr (cutRatio_im_right hb hy.1 hx).ne)

      exact ((principalRatio_diff hB hs).const_mul Complex.I).congr_of_eventuallyEq he

  · have hJ : w ∉ oldSlit a b :=
      fun H => hS (oldSlit_subset_band hχ H)

    have hs := ratio_slit_off_J hb hA hB hJ

    have hneigh :
        ∀ᶠ z in 𝓝 w,
          z ∉ closedBand a b χ :=
      (closedBand_closed hc).isOpen_compl.mem_nhds hS

    have he :
        curvedGamma a b χ =ᶠ[𝓝 w]
          (fun z => principalQuarter
            (cutRatio a b z)) := by
      filter_upwards [hneigh] with z hz
      exact gamma_outside_cuts hb
        (fun H => hz (oldSlit_subset_band hχ H))
        (fun H => hz (between_subset_band a b χ H))

    exact (principalRatio_diff hB hs).congr_of_eventuallyEq he

theorem curvedRoot_holomorphic
    {a b : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b)
    (hc : ContinuousOn χ (Icc (-b) b))
    (hL : χ (-b) = a)
    (hR : χ b = a)
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y) :
    AnalyticOnNhd ℂ (curvedRoot a b χ)
      (curvedCut b χ)ᶜ := by

  apply DifferentiableOn.analyticOnNhd _
    (curvedCut_closed hc).isOpen_compl

  intro w hw

  have hg := curvedGamma_global_diff
    hb hc hL hR hχ hw

  have hl : DifferentiableAt ℂ
      (fun z : ℂ => z-cartPoint a (-b)) w := by
    fun_prop

  exact (hl.mul (hg.pow 2)).differentiableWithinAt

/-! The two actual traces. -/

theorem curvedRoot_traces
    {a b y : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b)
    (hy : y ∈ Ioo (-b) b)
    (hχ : a < χ y) :

    let k := cartPoint (χ y) y
    let Tm := (k-cartPoint a (-b)) *
      principalQuarter (cutRatio a b k)^2
    let Tp := -Tm

    Tm ≠ 0 ∧ Tm = -Tp ∧

    Tendsto (curvedRoot a b χ)
      (𝓝[betweenCuts a b χ] k) (𝓝 Tp) ∧

    Tendsto (curvedRoot a b χ)
      (𝓝[rightPatch a b χ] k) (𝓝 Tm) := by

  intro k Tm Tp

  obtain ⟨hm,hjump,hplus,hminus⟩ :=
    curvedGamma_traces (χ := χ) hb hy hχ

  have hB : k-cartPoint a (-b) ≠ 0 := by
    intro H
    have H' := congrArg Complex.im H
    simp [k,Complex.sub_im] at H'
    linarith [hy.1]

  have hc : ContinuousAt
      (fun z : ℂ => z-cartPoint a (-b)) k :=
    continuousAt_id.sub continuousAt_const

  refine ⟨mul_ne_zero hB (pow_ne_zero 2 hm),
    by simp [Tp],?_,?_⟩

  · have H :=
      (hc.tendsto.mono_left
        (nhdsWithin_le_nhds :
          𝓝[betweenCuts a b χ] k ≤ 𝓝 k)).mul
          (hplus.pow 2)

    change Tendsto (curvedRoot a b χ)
      (𝓝[betweenCuts a b χ] k)
      (𝓝 ((k-cartPoint a (-b)) *
        (Complex.I*
          principalQuarter (cutRatio a b k))^2))
      at H

    simpa [Tp,Tm,mul_pow,Complex.I_sq] using H

  · exact
      (hc.tendsto.mono_left
        (nhdsWithin_le_nhds :
          𝓝[rightPatch a b χ] k ≤ 𝓝 k)).mul
          (hminus.pow 2)

/-! Normalization at infinity. -/

private theorem one_sub_inv_tendsto
    (C : ℂ) :
    Tendsto (fun w : ℂ => 1-C*w⁻¹)
      (cocompact ℂ) (𝓝 1) := by

  have hi : Tendsto (fun w : ℂ => w⁻¹)
      (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded

  simpa using
    (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul hi) :
      Tendsto (fun w : ℂ => 1-C*w⁻¹)
        (cocompact ℂ) (𝓝 (1-C*0)))

theorem cutRatio_at_infinity (a b : ℝ) :
    Tendsto (cutRatio a b)
      (cocompact ℂ) (𝓝 1) := by

  let A := cartPoint a b
  let B := cartPoint a (-b)

  have H :=
    (one_sub_inv_tendsto A).div
      (one_sub_inv_tendsto B)
      (one_ne_zero : (1:ℂ) ≠ 0)

  have H' : Tendsto
      (fun w : ℂ =>
        (1-A*w⁻¹)/(1-B*w⁻¹))
      (cocompact ℂ) (𝓝 1) := by
    simpa only [div_one, Pi.div_def] using H

  apply H'.congr'

  filter_upwards [
    (isCompact_singleton
      (x := (0:ℂ))).compl_mem_cocompact,
    (isCompact_singleton
      (x := B)).compl_mem_cocompact]
    with w hw hwB

  have hw0 : w ≠ 0 := hw
  have hwB' : w-B ≠ 0 :=
    sub_ne_zero.mpr hwB

  have he (C : ℂ) :
      1-C*w⁻¹ = (w-C)*w⁻¹ := by
    rw [sub_mul,mul_inv_cancel₀ hw0]

  change (1-A*w⁻¹)/(1-B*w⁻¹) =
    (w-A)/(w-B)

  rw [he A,he B]
  field_simp [hw0,hwB'] <;> ring

theorem curvedGamma_at_infinity
    {a b : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b)
    (hc : ContinuousOn χ (Icc (-b) b))
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y) :
    Tendsto (curvedGamma a b χ)
      (cocompact ℂ) (𝓝 1) := by

  have hp : ContinuousAt principalQuarter 1 := by
    unfold principalQuarter
    exact Complex.continuous_exp.continuousAt.comp
      ((Complex.differentiableAt_log
        (by simp : (1:ℂ) ∈ Complex.slitPlane)).continuousAt.div_const (4:ℂ))

  have H : Tendsto
      (fun w => principalQuarter (cutRatio a b w))
      (cocompact ℂ) (𝓝 1) := by
    simpa [principalQuarter, Function.comp_def] using
      hp.tendsto.comp (cutRatio_at_infinity a b)

  apply H.congr'

  filter_upwards [
    (closedBand_compact
      (a := a) hc).compl_mem_cocompact]
    with w hw

  exact (gamma_outside_cuts hb
    (fun H' => hw (oldSlit_subset_band hχ H'))
    (fun H' =>
      hw (between_subset_band a b χ H'))).symm

/-- The selected root is the normalized one:
T(w)/w tends to 1 at infinity. -/
theorem curvedRoot_at_infinity
    {a b : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b)
    (hc : ContinuousOn χ (Icc (-b) b))
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y) :
    Tendsto
      (fun w : ℂ => curvedRoot a b χ w/w)
      (cocompact ℂ) (𝓝 1) := by

  let B := cartPoint a (-b)

  have H :=
    (one_sub_inv_tendsto B).mul
      ((curvedGamma_at_infinity
        hb hc hχ).pow 2)

  have H' : Tendsto
      (fun w : ℂ => (1-B*w⁻¹)*
        curvedGamma a b χ w^2)
      (cocompact ℂ) (𝓝 1) := by
    simpa using H

  apply H'.congr'

  filter_upwards [
    (isCompact_singleton
      (x := (0:ℂ))).compl_mem_cocompact]
    with w hw

  have hw0 : w ≠ 0 := hw

  have he : 1-B*w⁻¹ = (w-B)*w⁻¹ := by
    rw [sub_mul,mul_inv_cancel₀ hw0]

  rw [he]

  unfold curvedRoot
  change _ = (w-B)*curvedGamma a b χ w^2/w
  rw [div_eq_mul_inv]
  ring

#print axioms curvedRoot_square
#print axioms curvedRoot_norm_sq
#print axioms curvedRoot_endpoint_bounds
#print axioms curvedRoot_holomorphic
#print axioms curvedRoot_traces
#print axioms curvedRoot_at_infinity

end

end Nuttall.DeficitI.CurvedRoot

