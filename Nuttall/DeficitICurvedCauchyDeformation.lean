import Nuttall.DeficitICurvedRoot
import Nuttall.DeficitIDeformationDensity
import Nuttall.DeficitIStraightSlit

namespace Nuttall.DeficitI.CurvedCauchyDeformation

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.DeformationLimit
open Nuttall.DeficitI.DeformationDensity
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.StraightSlit
open scoped Interval Topology

noncomputable section

/-! Identification of the actual boundary branches. -/

def principalTrace (a b : ℝ) (z : ℂ) : ℂ :=
  (z-cartPoint a (-b)) *
    principalQuarter (cutRatio a b z)^2

theorem principalTrace_eq_stripRoot
    {a b : ℝ} {z : ℂ}
    (hb : 0 < b)
    (hx : a < z.re)
    (hy : z.im ∈ Ioo (-b) b) :
    principalTrace a b z =
      stripRoot a b z := by

  have hA : z-cartPoint a b ≠ 0 := by
    intro E
    have H := congrArg Complex.im E
    simp only [Complex.sub_im,
      cartPoint_im, Complex.zero_im] at H
    linarith [hy.2]

  have hB : z-cartPoint a (-b) ≠ 0 := by
    intro E
    have H := congrArg Complex.im E
    simp only [Complex.sub_im,
      cartPoint_im, Complex.zero_im] at H
    linarith [hy.1]

  have hR0 : cutRatio a b z ≠ 0 :=
    div_ne_zero hA hB

  have hRi :=
    cutRatio_im_right hb hy.1 hx

  let E := Complex.exp
    (Complex.log (cutRatio a b z)/2)

  have hE :
      principalQuarter (cutRatio a b z)^2 =
        E := by
    unfold principalQuarter E
    rw [← Complex.exp_nat_mul _ 2]
    congr 1
    push_cast
    ring

  have harg :
      (cutRatio a b z).arg < 0 :=
    Complex.arg_neg_iff.mpr hRi

  have harglo :=
    Complex.neg_pi_lt_arg (cutRatio a b z)

  have him :
      (Complex.log (cutRatio a b z)/2).im =
        (cutRatio a b z).arg/2 := by
    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,
      Complex.div_ofReal_im,Complex.log_im]

  have hEr : 0 < E.re := by
    dsimp [E]
    rw [Complex.exp_re,him]
    exact mul_pos (Real.exp_pos _)
      (Real.cos_pos_of_mem_Ioo
        ⟨by linarith,by linarith [Real.pi_pos]⟩)

  have hEi : E.im < 0 := by
    dsimp [E]
    rw [Complex.exp_im,him]
    exact mul_neg_of_pos_of_neg
      (Real.exp_pos _)
      (Real.sin_neg_of_neg_of_neg_pi_lt
        (by linarith)
        (by linarith [Real.pi_pos]))

  have hzr : 0 < (z-cartPoint a (-b)).re := by
    simpa [Complex.sub_re] using sub_pos.mpr hx

  have hzi : 0 < (z-cartPoint a (-b)).im := by
    simp only [Complex.sub_im,cartPoint_im]
    linarith [hy.1]

  have hpos : 0 < (principalTrace a b z).re := by
    rw [principalTrace,hE,Complex.mul_re]
    exact sub_pos.mpr
      ((mul_neg_of_pos_of_neg hzi hEi).trans
        (mul_pos hzr hEr))

  have hsq :
      principalTrace a b z ^ 2 =
        radicand a b z := by
    calc
      _ = (z-cartPoint a (-b))^2 *
          cutRatio a b z := by
        unfold principalTrace
        rw [mul_pow,← pow_mul,
          principalQuarter_fourth hR0]
      _ = (z-cartPoint a b)*
          (z-cartPoint a (-b)) := by
        unfold cutRatio
        field_simp [hB] <;> ring
      _ = (z-(a:ℂ))^2 -
          (b:ℂ)^2*Complex.I^2 := by
        unfold cartPoint
        push_cast
        ring
      _ = _ := by
        rw [Complex.I_sq]
        unfold radicand
        ring

  obtain ⟨hTsq,hTpos⟩ :=
    stripRoot_data (a := a) hy

  have H :
      (principalTrace a b z-stripRoot a b z)*
      (principalTrace a b z+stripRoot a b z)
        = 0 := by
    linear_combination hsq-hTsq

  rcases mul_eq_zero.mp H with H | H

  · exact sub_eq_zero.mp H

  · have H' := congrArg Complex.re H
    rw [Complex.add_re,Complex.zero_re] at H'
    linarith

theorem curvedRoot_between_eq
    {a b : ℝ} {χ : ℝ → ℝ} {z : ℂ}
    (hb : 0 < b)
    (hz : z ∈ betweenCuts a b χ) :
    curvedRoot a b χ z =
      -stripRoot a b z := by

  have H :=
    principalTrace_eq_stripRoot
      hb hz.2.1 hz.1

  unfold curvedRoot
  rw [gamma_between_cuts hb hz,
    mul_pow,Complex.I_sq]

  change
    (z-cartPoint a (-b))*
      (-1*principalQuarter (cutRatio a b z)^2)
      = _

  calc
    _ = -principalTrace a b z := by
      unfold principalTrace
      ring
    _ = _ := by rw [H]

theorem curvedRoot_right_eq
    {a b : ℝ} {χ : ℝ → ℝ} {z : ℂ}
    (hb : 0 < b)
    (hz : z ∈ rightPatch a b χ) :
    curvedRoot a b χ z =
      stripRoot a b z := by

  have hJ : z ∉ oldSlit a b := by
    intro H
    exact (ne_of_gt hz.2.1) H.1

  have hU : z ∉ betweenCuts a b χ := by
    intro H
    exact (not_lt_of_ge hz.2.2.le) H.2.2

  unfold curvedRoot
  rw [gamma_outside_cuts hb hJ hU]

  exact principalTrace_eq_stripRoot
    hb hz.2.1 hz.1

/-- Actual plus trace, for the upward graph. -/
def plusTrace (a b : ℝ) (χ : ℝ → ℝ)
    (y : ℝ) : ℂ :=
  -principalTrace a b (cartPoint (χ y) y)

theorem plusTrace_eq
    {a b y : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b)
    (hy : y ∈ Ioo (-b) b)
    (hχ : a < χ y) :
    plusTrace a b χ y =
      -stripRoot a b (cartPoint (χ y) y) := by

  unfold plusTrace

  rw [principalTrace_eq_stripRoot hb
    (by simpa using hχ)
    (by simpa using hy)]

theorem curvedRoot_strip_traces
    {a b y : ℝ} {χ : ℝ → ℝ}
    (hb : 0 < b)
    (hy : y ∈ Ioo (-b) b)
    (hχ : a < χ y) :

    let k := cartPoint (χ y) y

    Tendsto (curvedRoot a b χ)
      (𝓝[betweenCuts a b χ] k)
      (𝓝 (-stripRoot a b k)) ∧

    Tendsto (curvedRoot a b χ)
      (𝓝[rightPatch a b χ] k)
      (𝓝 (stripRoot a b k)) := by

  intro k

  obtain ⟨_,_,hp,hm⟩ :=
    curvedRoot_traces (χ := χ) hb hy hχ

  have H :
      principalTrace a b k =
        stripRoot a b k :=
    principalTrace_eq_stripRoot hb
      (by simpa [k] using hχ)
      (by simpa [k] using hy)

  change Tendsto (curvedRoot a b χ)
    (𝓝[betweenCuts a b χ] k)
    (𝓝 (-principalTrace a b k)) at hp

  change Tendsto (curvedRoot a b χ)
    (𝓝[rightPatch a b χ] k)
    (𝓝 (principalTrace a b k)) at hm

  rw [H] at hp hm
  exact ⟨hp,hm⟩

/-! The exact integrable arcsine majorant. -/

def arcsineWeight (b y : ℝ) : ℝ :=
  (Real.sqrt (b^2-y^2))⁻¹

theorem arcsineWeight_integrable
    {b : ℝ} (hb : 0 < b) :
    IntervalIntegrable (arcsineWeight b)
      volume (-b) b := by

  have H :=
    cos_weighted_substitution
      (F := fun _ : ℝ => (1:ℂ))
      (a := 0) (b := Real.pi)
      le_rfl Real.pi_pos.le le_rfl
      (continuous_const.intervalIntegrable
        0 Real.pi)

  have h₁ :
      IntervalIntegrable (arcsineWeight 1)
        volume (-1) 1 := by

    have H' := H.1.norm
    change IntervalIntegrable (fun y : ℝ => (Real.sqrt ((1:ℝ)^2-y^2))⁻¹) volume (-1) 1
    simpa [weightedDensity,arcsineWeight,
      norm_div,Complex.norm_real,
      Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),
      one_div,Real.cos_zero,Real.cos_pi]
      using H'

  have h₂ :=
    (h₁.comp_mul_left (c := b⁻¹)).const_mul b⁻¹

  have h₃ :
      IntervalIntegrable
        (fun y =>
          b⁻¹*arcsineWeight 1 (b⁻¹*y))
        volume (-b) b := by
    simpa [hb.ne',div_eq_mul_inv] using h₂

  have he :
      arcsineWeight b =
        fun y =>
          b⁻¹*arcsineWeight 1 (b⁻¹*y) := by

    funext y

    have H' :
        b^2-y^2 =
          b^2*(1-(b⁻¹*y)^2) := by
      field_simp [hb.ne'] <;> ring

    unfold arcsineWeight

    rw [H',Real.sqrt_mul (sq_nonneg b),
      Real.sqrt_sq hb.le,one_pow]

    simp [mul_inv_rev,mul_comm]

  rw [he]
  exact h₃

theorem kernel_arcsine_bound
    {a b M σ x y : ℝ} {w : ℂ}
    (hσ : 0 < σ)
    (hM : M+σ ≤ w.re)
    (hx : x ≤ M)
    (hy : y ∈ Ioo (-b) b) :
    ‖deformationKernel a b w
        (cartPoint x y)‖ ≤
      σ⁻¹*arcsineWeight b y := by

  have hp : 0 < b^2-y^2 := by
    nlinarith [
      mul_pos (sub_pos.mpr hy.2)
        (show 0 < b+y by linarith [hy.1])]

  have H :=
    kernel_bound
      (a := a) hσ hM hx hy hp le_rfl

  simpa [arcsineWeight,div_eq_mul_inv,
    mul_inv_rev,mul_comm] using H

theorem graph_arcsine_bound
    {a b M σ L : ℝ} {w : ℂ}
    {χ χ' : ℝ → ℝ} {y : ℝ}
    (hσ : 0 < σ)
    (hM : M+σ ≤ w.re)
    (hχ : χ y ≤ M)
    (hy : y ∈ Ioo (-b) b)
    (hL : |χ' y| ≤ L) :
    ‖graphDensity a b w χ χ' y‖ ≤
      ((L+1)/σ)*arcsineWeight b y := by

  have hG :=
    kernel_arcsine_bound
      (a := a) hσ hM hχ hy

  have hJ :
      ‖(χ' y:ℂ)+Complex.I‖ ≤ L+1 := by
    calc
      _ ≤ ‖(χ' y:ℂ)‖+‖Complex.I‖ :=
        norm_add_le _ _
      _ = |χ' y|+1 := by
        simp [Complex.norm_real,
          Real.norm_eq_abs]
      _ ≤ _ := by linarith

  unfold graphDensity
  rw [norm_mul]

  calc
    _ ≤ (σ⁻¹*arcsineWeight b y)*(L+1) :=
      mul_le_mul hG hJ (norm_nonneg _)
        ((norm_nonneg _).trans hG)
    _ = _ := by
      rw [div_eq_mul_inv]
      ring

/-! Horizontal bridges: use the already
compiled width and connector estimates. -/

def upperBridge
    (a b : ℝ) (χ : ℝ → ℝ)
    (w : ℂ) (δ : ℝ) : ℂ :=
  ∫ x in χ (b-δ)..a,
    deformationKernel a b w
      (cartPoint x (b-δ))

def lowerBridge
    (a b : ℝ) (χ : ℝ → ℝ)
    (w : ℂ) (δ : ℝ) : ℂ :=
  ∫ x in a..χ (-b+δ),
    deformationKernel a b w
      (cartPoint x (-b+δ))

theorem graph_bridge_limits
    {a b M σ L : ℝ} {w : ℂ}
    {χ χ' : ℝ → ℝ}
    (hb : 0 < b)
    (hσ : 0 < σ)
    (hM : M+σ ≤ w.re)
    (hχ : ∀ y ∈ Ioo (-b) b,
      a ≤ χ y ∧ χ y ≤ M)
    (hd : ∀ y ∈ Ioo (-b) b,
      HasDerivAt χ (χ' y) y)
    (hc : ContinuousOn χ (Icc (-b) b))
    (hL : ∀ y ∈ Ioo (-b) b, |χ' y| ≤ L)
    (hleft : χ (-b) = a)
    (hright : χ b = a) :

    Tendsto (upperBridge a b χ w)
      (𝓝[>] (0:ℝ)) (𝓝 0) ∧

    Tendsto (lowerBridge a b χ w)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by

  constructor

  · apply connector_tendsto_zero hb
      (C := L/(σ*Real.sqrt b))

    intro δ hδ

    have hy : b-δ ∈ Ioo (-b) b :=
      ⟨by linarith [hδ.2],
        by linarith [hδ.1]⟩

    obtain ⟨ha,hm⟩ := hχ (b-δ) hy

    have hwidth :=
      (graph_endpoint_width
        hδ hc hd hL hleft hright).2

    apply horizontal_connector_bound
      hδ.1 hδ.2 hσ hM
      (by rwa [max_eq_left ha]) hy rfl

    rw [abs_of_nonpos (sub_nonpos.mpr ha)]
    linarith

  · apply connector_tendsto_zero hb
      (C := L/(σ*Real.sqrt b))

    intro δ hδ

    have hy : -b+δ ∈ Ioo (-b) b :=
      ⟨by linarith [hδ.1],
        by linarith [hδ.2]⟩

    obtain ⟨ha,hm⟩ := hχ (-b+δ) hy

    have hwidth :=
      (graph_endpoint_width
        hδ hc hd hL hleft hright).1

    apply horizontal_connector_bound
      hδ.1 hδ.2 hσ hM
      (by rwa [max_eq_right ha]) hy (by ring)

    rw [abs_of_nonneg (sub_nonneg.mpr ha)]
    exact hwidth

/-! Actual plus-trace densities. -/

def curvedPlusDensity
    (a b : ℝ) (χ χ' : ℝ → ℝ)
    (w : ℂ) (y : ℝ) : ℂ :=
  (plusTrace a b χ y *
    (cartPoint (χ y) y-w))⁻¹ *
      ((χ' y:ℂ)+Complex.I)

def verticalPlusDensity
    (a b : ℝ) (w : ℂ) (y : ℝ) : ℂ :=
  ((-stripRoot a b (cartPoint a y)) *
    (cartPoint a y-w))⁻¹ *
      Complex.I

theorem curvedPlusDensity_eq
    {a b y : ℝ} {χ χ' : ℝ → ℝ}
    {w : ℂ}
    (hb : 0 < b)
    (hy : y ∈ Ioo (-b) b)
    (hχ : a < χ y) :
    curvedPlusDensity a b χ χ' w y =
      -graphDensity a b w χ χ' y := by

  unfold curvedPlusDensity graphDensity
  rw [plusTrace_eq hb hy hχ]
  simp [deformationKernel,neg_mul]

theorem verticalPlusDensity_eq
    (a b : ℝ) (w : ℂ) (y : ℝ) :
    verticalPlusDensity a b w y =
      -verticalDensity a b w y := by
  simp [verticalPlusDensity,verticalDensity,
    deformationKernel,neg_mul]

/-- The actual curved Cauchy integral equals
the actual vertical Cauchy integral.

All endpoint integrability and four-path
limit hypotheses are discharged by the
previously compiled deformation module. -/
theorem curved_cauchy_eq_vertical
    {a b M σ L : ℝ} {w : ℂ}
    {χ χ' : ℝ → ℝ}
    (hb : 0 < b)
    (hσ : 0 < σ)
    (hM : M+σ ≤ w.re)
    (hχ : ∀ y ∈ Ioo (-b) b,
      a < χ y ∧ χ y ≤ M)
    (hd : ∀ y ∈ Ioo (-b) b,
      HasDerivAt χ (χ' y) y)
    (hc : ContinuousOn χ' (Ioo (-b) b))
    (hcont : ContinuousOn χ (Icc (-b) b))
    (hL : ∀ y ∈ Ioo (-b) b, |χ' y| ≤ L)
    (hleft : χ (-b) = a)
    (hright : χ b = a) :

    IntervalIntegrable
      (curvedPlusDensity a b χ χ' w)
      volume (-b) b ∧

    IntervalIntegrable
      (verticalPlusDensity a b w)
      volume (-b) b ∧

    (∫ y in (-b)..b,
      curvedPlusDensity a b χ χ' w y) =
    ∫ y in (-b)..b,
      verticalPlusDensity a b w y := by

  have haM : a ≤ M := by
    have H := hχ 0 ⟨by linarith,hb⟩
    exact H.1.le.trans H.2

  have hK :=
    graphDensity_integrable
      (a := a) hb hσ hM
      (fun y hy => (hχ y hy).2)
      hd hc hL

  have hV :=
    verticalDensity_integrable
      (a := a) hb hσ hM haM

  have hEqK : EqOn
      (fun y => -graphDensity a b w χ χ' y)
      (curvedPlusDensity a b χ χ' w)
      (uIoo (-b) b) := by

    intro y hy

    rw [uIoo_of_le
      (show -b ≤ b by linarith)] at hy

    exact (curvedPlusDensity_eq
      hb hy (hχ y hy).1).symm

  have hEqV : EqOn
      (fun y => -verticalDensity a b w y)
      (verticalPlusDensity a b w)
      (uIoo (-b) b) :=
    fun y _ => (verticalPlusDensity_eq
      a b w y).symm

  have hD :=
    deformation_limit_of_graph_bounds
      hb hσ hM
      (fun y hy =>
        ⟨(hχ y hy).1.le,(hχ y hy).2⟩)
      hd hc hcont hL hleft hright

  refine ⟨hK.neg.congr_uIoo hEqK,
    hV.neg.congr_uIoo hEqV,?_⟩

  rw [← intervalIntegral.integral_congr_uIoo
    (μ := volume) hEqK,
    ← intervalIntegral.integral_congr_uIoo
      (μ := volume) hEqV,
    intervalIntegral.integral_neg,
    intervalIntegral.integral_neg,hD]


end

end Nuttall.DeficitI.CurvedCauchyDeformation

