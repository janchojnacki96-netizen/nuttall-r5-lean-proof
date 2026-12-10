import Nuttall.DeficitICurvedCauchyValue
import Nuttall.DeficitICurvedGraphComplement
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.Uniqueness

/-! The existing normalized curved-cut integral is holomorphic off its
compact physical support. The derivative is taken only in the target;
the plus trace at the source remains fixed. -/
namespace Nuttall.DeficitI.CurvedCauchyAnalytic

open Complex Set Metric MeasureTheory Filter
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedGraphComplement
open Nuttall.DeficitI.CurvedCauchyDeformation
open Nuttall.DeficitI.DeformationDensity
open Nuttall.DeficitI.CurvedCauchyValue
open scoped Interval Topology

noncomputable section

/-- The y-parametrized density with its pole factor removed. -/
def curvedCauchyNumerator (a b : ℝ) (χ χ' : ℝ → ℝ) (y : ℝ) : ℂ :=
  (plusTrace a b χ y)⁻¹*((χ' y:ℂ)+I)

/-- Exactly the normalized integral already evaluated on the right. -/
def curvedCauchyIntegral (a b : ℝ) (χ χ' : ℝ → ℝ) (w : ℂ) : ℂ :=
  (∫ y in (-b)..b, curvedPlusDensity a b χ χ' w y)/(2*(Real.pi:ℂ)*I)

/-- The target derivative carries a positive sign. -/
def curvedCauchyDerivativeDensity (a b : ℝ) (χ χ' : ℝ → ℝ) (w : ℂ) (y : ℝ) : ℂ :=
  curvedCauchyNumerator a b χ χ' y/(cartPoint (χ y) y-w)^2

private theorem curvedPlusDensity_as_div
    (a b : ℝ) (χ χ' : ℝ → ℝ) (w : ℂ) (y : ℝ) :
    curvedPlusDensity a b χ χ' w y =
      curvedCauchyNumerator a b χ χ' y/(cartPoint (χ y) y-w) := by
  simp only [curvedPlusDensity,curvedCauchyNumerator,div_eq_mul_inv,mul_inv_rev]
  ring

/-- Use the already verified right-hand estimate at one horizontal
unit from each source point. At this reference point the pole factor
has norm exactly one, so this is a bound for the numerator itself. -/
theorem curvedCauchyNumerator_arcsine_bound
    {a b L y : ℝ} {χ χ' : ℝ → ℝ}
    (hb : 0 < b) (hy : y ∈ Ioo (-b) b) (hχ : a < χ y)
    (hL : |χ' y| ≤ L) :
    ‖curvedCauchyNumerator a b χ χ' y‖ ≤ (L+1)*arcsineWeight b y := by
  let w := cartPoint (χ y) y+1
  have hw : χ y+1 ≤ w.re := by simp [w,Complex.add_re,cartPoint_re]
  have hPole : cartPoint (χ y) y-w = -1 := by unfold w; ring
  have hg := graph_arcsine_bound (a := a) (b := b) (M := χ y) (σ := 1)
    (w := w) (by norm_num) hw (le_refl _) hy hL
  have he : curvedPlusDensity a b χ χ' w y = -curvedCauchyNumerator a b χ χ' y := by
    rw [curvedPlusDensity_as_div,hPole,div_neg,div_one]
  rw [← norm_neg (graphDensity a b w χ χ' y),← curvedPlusDensity_eq hb hy hχ,he,
    norm_neg,div_one] at hg
  exact hg

private theorem curvedCauchyGraph_continuousOn
    {b : ℝ} {χ : ℝ → ℝ}
    (hcont : ContinuousOn χ (Icc (-b) b)) :
    ContinuousOn (fun y : ℝ => cartPoint (χ y) y) (Ioo (-b) b) := by
  unfold cartPoint
  exact (Complex.continuous_ofReal.comp_continuousOn (hcont.mono Ioo_subset_Icc_self)).add
    (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)

private theorem curvedCauchyNumerator_continuousOn
    {a b : ℝ} {χ χ' : ℝ → ℝ}
    (hb : 0 < b) (hcont : ContinuousOn χ (Icc (-b) b))
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hc : ContinuousOn χ' (Ioo (-b) b)) :
    ContinuousOn (curvedCauchyNumerator a b χ χ') (Ioo (-b) b) := by
  have hS := curvedCauchyGraph_continuousOn hcont
  have hrad : ContinuousOn (fun y => radicand a b (cartPoint (χ y) y)) (Ioo (-b) b) := by
    unfold radicand
    exact ((hS.sub continuousOn_const).pow 2).add continuousOn_const
  have hl : ContinuousOn Complex.log Complex.slitPlane := fun z hz =>
    (Complex.differentiableAt_log hz).continuousAt.continuousWithinAt
  have hlog : ContinuousOn (fun y => Complex.log (radicand a b (cartPoint (χ y) y))) (Ioo (-b) b) :=
    hl.comp hrad fun y hy => Complex.mem_slitPlane_iff.mpr (Or.inl
      (radicand_re_pos (a := a) (by simpa only [cartPoint_im] using hy)))
  have ht : ContinuousOn (plusTrace a b χ) (Ioo (-b) b) := by
    have H := ((hlog.div_const (2:ℂ)).cexp).neg
    exact H.congr fun y hy => plusTrace_eq hb hy (hχ y hy)
  have ht₀ (y : ℝ) (hy : y ∈ Ioo (-b) b) : plusTrace a b χ y ≠ 0 := by
    rw [plusTrace_eq hb hy (hχ y hy),stripRoot]
    exact neg_ne_zero.mpr (Complex.exp_ne_zero _)
  exact (ht.inv₀ ht₀).mul ((Complex.continuous_ofReal.comp_continuousOn hc).add continuousOn_const)

/-- Actual integrability and the exact normalized derivative at any
target off the compact graph. For δ=dist(w,K), the local majorant of
the derivative on the disk of radius δ/2 is 4(L+1) arcsineWeight/δ². -/
theorem curvedCauchyIntegral_hasDerivAt
    {a b L : ℝ} {χ χ' : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b) (hcont : ContinuousOn χ (Icc (-b) b))
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hc : ContinuousOn χ' (Ioo (-b) b))
    (hL : ∀ y ∈ Ioo (-b) b, |χ' y| ≤ L)
    (hw : w ∉ curvedCut b χ) :
    IntervalIntegrable (curvedPlusDensity a b χ χ' w) volume (-b) b ∧
    IntervalIntegrable (curvedCauchyDerivativeDensity a b χ χ' w) volume (-b) b ∧
    HasDerivAt (curvedCauchyIntegral a b χ χ')
      ((∫ y in (-b)..b, curvedCauchyDerivativeDensity a b χ χ' w y)/(2*(Real.pi:ℂ)*I)) w := by
  let J := Ioo (-b) b
  let μ : Measure ℝ := volume.restrict J
  let S (y : ℝ) := cartPoint (χ y) y
  let N := curvedCauchyNumerator a b χ χ'
  let K := curvedCut b χ
  let δ := infDist w K
  let U := ball w (δ/2)
  let F (z : ℂ) (y : ℝ) := N y/(S y-z)
  let G (z : ℂ) (y : ℝ) := N y/(S y-z)^2
  let A (y : ℝ) := (4*(L+1)/δ^2)*arcsineWeight b y
  have hK : IsCompact K := by
    change IsCompact (curvedCut b χ)
    rw [curvedCut_eq_horizontalGraph]
    exact isCompact_horizontalGraph hcont
  have h0 : (0:ℝ) ∈ J := ⟨by linarith,hb⟩
  have hS (y : ℝ) (hy : y ∈ J) : S y ∈ K := by
    change (cartPoint (χ y) y).im ∈ Icc (-b) b ∧
      (cartPoint (χ y) y).re = χ (cartPoint (χ y) y).im
    rw [cartPoint_re,cartPoint_im]
    exact ⟨⟨hy.1.le,hy.2.le⟩,rfl⟩
  have hδ : 0 < δ :=
    (hK.isClosed.notMem_iff_infDist_pos ⟨S 0,hS 0 h0⟩).mp hw
  have hU : U ∈ 𝓝 w := ball_mem_nhds _ (half_pos hδ)
  have hwU : w ∈ U := mem_ball_self (half_pos hδ)
  have hgap (y : ℝ) (hy : y ∈ J) (z : ℂ) (hz : z ∈ U) :
      δ/2 ≤ ‖S y-z‖ := by
    have H₀ : δ ≤ ‖S y-w‖ := by
      simpa only [dist_comm w (S y),dist_eq_norm] using infDist_le_dist_of_mem (x := w) (hS y hy)
    have H₁ := norm_sub_le (S y-z) (w-z)
    rw [sub_sub_sub_cancel_right] at H₁
    have H₂ : ‖w-z‖ < δ/2 := by
      simpa only [U,mem_ball,dist_eq_norm,norm_sub_rev z w] using hz
    linarith only [H₀,H₁,H₂]
  have hne (y : ℝ) (hy : y ∈ J) (z : ℂ) (hz : z ∈ U) : S y-z ≠ 0 :=
    norm_ne_zero_iff.mp ((half_pos hδ).trans_le (hgap y hy z hz)).ne'
  have hN := curvedCauchyNumerator_continuousOn hb hcont hχ hc
  have hScont := curvedCauchyGraph_continuousOn hcont
  have hFC (z : ℂ) (hz : z ∈ U) : ContinuousOn (F z) J :=
    hN.div (hScont.sub continuousOn_const) fun y hy => hne y hy z hz
  have hGC (z : ℂ) (hz : z ∈ U) : ContinuousOn (G z) J :=
    hN.div ((hScont.sub continuousOn_const).pow 2) fun y hy => pow_ne_zero _ (hne y hy z hz)
  have hle : -b ≤ b := by linarith
  have hArc : Integrable (arcsineWeight b) μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hle (by finiteness) (by finiteness)).mp
      (arcsineWeight_integrable hb)
  have hFint : Integrable (F w) μ := by
    have hM : Integrable (fun y => ((L+1)/(δ/2))*arcsineWeight b y) μ :=
      hArc.const_mul _
    refine hM.mono' ((hFC w hwU).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
    change ‖N y/(S y-w)‖ ≤ _
    rw [norm_div]
    calc
      _ ≤ ‖N y‖/(δ/2) := div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hδ) (hgap y hy w hwU)
      _ ≤ ((L+1)*arcsineWeight b y)/(δ/2) :=
        div_le_div_of_nonneg_right (curvedCauchyNumerator_arcsine_bound hb hy (hχ y hy) (hL y hy))
          (half_pos hδ).le
      _ = _ := by ring
  have hAint : Integrable A μ := hArc.const_mul _
  have hBound : ∀ᵐ y ∂μ, ∀ z ∈ U, ‖G z y‖ ≤ A y := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy z hz
    change ‖N y/(S y-z)^2‖ ≤ _
    rw [norm_div,norm_pow]
    have hgs := pow_le_pow_left₀ (half_pos hδ).le (hgap y hy z hz) 2
    calc
      _ ≤ ‖N y‖/(δ/2)^2 := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hgs
      _ ≤ ((L+1)*arcsineWeight b y)/(δ/2)^2 :=
        div_le_div_of_nonneg_right (curvedCauchyNumerator_arcsine_bound hb hy (hχ y hy) (hL y hy))
          (sq_nonneg _)
      _ = _ := by dsimp [A]; field_simp [hδ.ne']; ring
  have hD : ∀ᵐ y ∂μ, ∀ z ∈ U, HasDerivAt (fun z => F z y) (G z y) z := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy z hz
    have H := (((hasDerivAt_const z (S y)).sub (hasDerivAt_id z)).inv (hne y hy z hz)).const_mul (N y)
    simpa only [F,G,zero_sub,neg_neg,div_eq_mul_inv,neg_div,mul_comm (N y),
      Pi.sub_apply,id_eq,Pi.inv_apply,one_mul] using H
  have hFM : ∀ᶠ z in 𝓝 w, AEStronglyMeasurable (F z) μ := by
    filter_upwards [hU] with z hz
    exact (hFC z hz).aestronglyMeasurable measurableSet_Ioo
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) (bound := A) hU
    hFM hFint ((hGC w hwU).aestronglyMeasurable measurableSet_Ioo) hBound hAint hD
  have hGint : IntervalIntegrable (curvedCauchyDerivativeDensity a b χ χ' w) volume (-b) b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hle (by finiteness) (by finiteness)).mpr H.1
  have hFinal : HasDerivAt (fun z => (∫ y, F z y ∂μ)/(2*(Real.pi:ℂ)*I))
      ((∫ y, G w y ∂μ)/(2*(Real.pi:ℂ)*I)) w :=
    H.2.div_const _
  have hEF (z : ℂ) : curvedPlusDensity a b χ χ' z = F z := by
    funext y
    exact curvedPlusDensity_as_div a b χ χ' z y
  have heF : (fun z => (∫ y, F z y ∂μ)/(2*(Real.pi:ℂ)*I)) =
      curvedCauchyIntegral a b χ χ' := by
    funext z
    unfold curvedCauchyIntegral
    rw [intervalIntegral.integral_of_le hle,integral_Ioc_eq_integral_Ioo,hEF z]
  have heG : (∫ y, G w y ∂μ) = ∫ y in (-b)..b, curvedCauchyDerivativeDensity a b χ χ' w y := by
    simp only [intervalIntegral.integral_of_le hle,integral_Ioc_eq_integral_Ioo,
      curvedCauchyDerivativeDensity,μ,J,G,N,S]
  refine ⟨?_,hGint,?_⟩
  · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hle (by finiteness) (by finiteness)).mpr
    rw [hEF w]
    exact hFint
  · rw [← heF,← heG]
    exact hFinal

/-- Holomorphy on the actual exterior, with no side restriction. -/
theorem curvedCauchyIntegral_holomorphic
    {a b L : ℝ} {χ χ' : ℝ → ℝ}
    (hb : 0 < b) (hcont : ContinuousOn χ (Icc (-b) b))
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hc : ContinuousOn χ' (Ioo (-b) b))
    (hL : ∀ y ∈ Ioo (-b) b, |χ' y| ≤ L) :
    AnalyticOnNhd ℂ (curvedCauchyIntegral a b χ χ') (curvedCut b χ)ᶜ := by
  apply DifferentiableOn.analyticOnNhd _ (curvedCut_closed hcont).isOpen_compl
  intro w hw
  exact (curvedCauchyIntegral_hasDerivAt hb hcont hχ hc hL hw).2.2.differentiableAt.differentiableWithinAt

/-- The already normalized root gives the value throughout the exterior,
by the identity principle from the previously verified open right
half-plane. No cut or branch is changed. -/
theorem curvedCauchyIntegral_eq_curvedRoot_inv
    {a b M L : ℝ} {χ χ' : ℝ → ℝ}
    (hb : 0 < b)
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y ∧ χ y ≤ M)
    (hd : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (χ' y) y)
    (hc : ContinuousOn χ' (Ioo (-b) b))
    (hcont : ContinuousOn χ (Icc (-b) b))
    (hL : ∀ y ∈ Ioo (-b) b, |χ' y| ≤ L)
    (hleft : χ (-b) = a) (hright : χ b = a) :
    EqOn (curvedCauchyIntegral a b χ χ')
      (fun z => (2*curvedRoot a b χ z)⁻¹) (curvedCut b χ)ᶜ := by
  have hχin : ∀ y ∈ Ioo (-b) b, a < χ y := fun y hy => (hχ y hy).1
  have haM : a ≤ M := ((hχ 0 ⟨by linarith,hb⟩).1.le.trans (hχ 0 ⟨by linarith,hb⟩).2)
  have hupper (y : ℝ) (hy : y ∈ Icc (-b) b) : χ y ≤ M := by
    rcases eq_or_lt_of_le hy.1 with h|hl
    · rw [← h,hleft]
      exact haM
    rcases eq_or_lt_of_le hy.2 with h|hu
    · rw [h,hright]
      exact haM
    exact (hχ y ⟨hl,hu⟩).2
  have hoff {z : ℂ} (hz : M < z.re) : z ∈ (curvedCut b χ)ᶜ := by
    intro H
    exact (not_lt_of_ge (H.2.trans_le (hupper z.im H.1))) hz
  have htip : cartPoint a (-b) ∈ curvedCut b χ := by
    simp [curvedCut,hleft,neg_le_self hb.le]
  have hT := curvedRoot_holomorphic hb hcont hleft hright hχin
  have hV : AnalyticOnNhd ℂ (fun z => (2*curvedRoot a b χ z)⁻¹) (curvedCut b χ)ᶜ := by
    apply DifferentiableOn.analyticOnNhd _ (curvedCut_closed hcont).isOpen_compl
    intro z hz
    have hne : z ≠ cartPoint a (-b) := by
      intro E
      exact hz (E.symm ▸ htip)
    exact (((hT z hz).differentiableAt.const_mul (2:ℂ)).inv
      (mul_ne_zero (by norm_num) (curvedRoot_ne_zero hne))).differentiableWithinAt
  have hF := curvedCauchyIntegral_holomorphic hb hcont hχin hc hL
  let z₀ : ℂ := ((M+1:ℝ):ℂ)
  have hz₀ : M+1/2 < z₀.re := by
    rw [show z₀.re = M+1 from Complex.ofReal_re _]
    linarith
  have hn : {z : ℂ | M+1/2 < z.re} ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀
  refine hF.eqOn_of_preconnected_of_eventuallyEq hV
    (isPreconnected_curvedCut_compl hb.le hcont) (hoff (by linarith only [hz₀])) ?_
  filter_upwards [hn] with z hz
  have hM : M+1/2 ≤ z.re := le_of_lt hz
  exact (curved_cauchy_identity_right hb (by norm_num) hM hχ hd hc hcont hL hleft hright).2

end
end Nuttall.DeficitI.CurvedCauchyAnalytic
