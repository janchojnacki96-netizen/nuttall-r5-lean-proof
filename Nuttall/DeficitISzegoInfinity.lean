import Nuttall.DeficitISzegoRegularizedTrace
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Normalization at infinity for the same weighted Szegő kernel and
its physical upward orientation. No change of the root branch is made. -/
namespace Nuttall.DeficitI.SzegoInfinity

open Complex Set Filter MeasureTheory Metric Bornology
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedGraphComplement
open Nuttall.DeficitI.CurvedCauchyDeformation
open Nuttall.DeficitI.CurvedCauchyAnalytic
open Nuttall.DeficitI.SzegoRegularizedTrace
open scoped Interval Topology Asymptotics

noncomputable section

/-- The oriented physical density g(s) ds / T₊(s), in height
coordinates and without its target denominator. -/
def szegoWeightedNumerator (a b : ℝ) (χ χ' : ℝ → ℝ) (g : ℂ → ℂ) (y : ℝ) : ℂ :=
  g (cartPoint (χ y) y)*curvedCauchyNumerator a b χ χ' y

/-- The minus sign is the leading contribution of 1/(s−w).
No choice of a principal logarithm of D∞ is made. -/
def szegoExponentInfinity (a b : ℝ) (χ χ' : ℝ → ℝ) (g : ℂ → ℂ) : ℂ :=
  -(∫ y in (-b)..b, szegoWeightedNumerator a b χ χ' g y)/(2*(Real.pi:ℂ)*I)

def szegoInfinity (a b : ℝ) (χ χ' : ℝ → ℝ) (g : ℂ → ℂ) : ℂ :=
  Complex.exp (szegoExponentInfinity a b χ χ' g)

theorem szegoInfinity_ne_zero (a b : ℝ) (χ χ' : ℝ → ℝ) (g : ℂ → ℂ) :
    szegoInfinity a b χ χ' g ≠ 0 :=
  Complex.exp_ne_zero _

private theorem szegoInf_arc_mem_cut {b : ℝ} {χ : ℝ → ℝ} {y : ℝ}
    (hy : y ∈ Icc (-b) b) : cartPoint (χ y) y ∈ curvedCut b χ := by
  change (cartPoint (χ y) y).im ∈ Icc (-b) b ∧
    (cartPoint (χ y) y).re = χ (cartPoint (χ y) y).im
  rw [cartPoint_im,cartPoint_re]
  exact ⟨hy,rfl⟩

private theorem szegoInf_arc_continuousOn {b : ℝ} {χ : ℝ → ℝ}
    (hχ : ContinuousOn χ (Icc (-b) b)) :
    ContinuousOn (fun y : ℝ => cartPoint (χ y) y) (Icc (-b) b) := by
  unfold cartPoint
  exact (Complex.continuous_ofReal.comp_continuousOn hχ).add
    (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)

private theorem szegoInf_dslope_id (s w : ℂ) : dslope (fun z : ℂ => z) s w = 1 := by
  rcases eq_or_ne w s with rfl|h
  · rw [dslope_same]
    exact (hasDerivAt_id' _).deriv
  · rw [dslope_of_ne _ h,slope_def_field]
    exact div_self (sub_ne_zero.mpr h)

variable {a b M L C : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {U : Set ℂ}

/-- L¹ follows from B38 with the test function g(z)=z, whose removable
quotient is identically one, and from compactness of the source. -/
theorem szegoWeightedNumerator_intervalIntegrable (D : SzegoData a b M L C χ χ' g U) :
    IntervalIntegrable (szegoWeightedNumerator a b χ χ' g) volume (-b) b := by
  let DId : SzegoData a b M L 1 χ χ' (fun z : ℂ => z) univ :=
    ⟨D.height_pos,D.graph_value,D.graph_deriv,D.graph_deriv_cont,D.graph_cont,
      D.graph_deriv_bound,D.left_end,D.right_end,isOpen_univ,convex_univ,subset_univ _,
      analyticOnNhd_id,fun z _ => by rw [(hasDerivAt_id' z).deriv,norm_one]⟩
  have hN : IntervalIntegrable (curvedCauchyNumerator a b χ χ') volume (-b) b := by
    have he : szegoRegularizedDensity a b χ χ' (fun z : ℂ => z) 0 =
        curvedCauchyNumerator a b χ χ' := by
      funext y
      simp only [szegoRegularizedDensity,szegoInf_dslope_id,one_mul]
    rw [← he]
    exact DId.regularizedDensity_intervalIntegrable (w := (0:ℂ)) (mem_univ _)
  have hc : ContinuousOn (fun y => g (cartPoint (χ y) y)) (Icc (-b) b) :=
    D.analytic.continuousOn.comp (szegoInf_arc_continuousOn D.graph_cont)
      (fun y hy => D.cut_subset (szegoInf_arc_mem_cut hy))
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hle : -b ≤ b := by linarith only [D.height_pos]
  have hi : IntegrableOn (curvedCauchyNumerator a b χ χ') (Ioo (-b) b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hle (by finiteness) (by finiteness)).mp hN
  have hG : AEStronglyMeasurable (fun y => g (cartPoint (χ y) y)) (volume.restrict (Ioo (-b) b)) :=
    (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hB : ∀ᵐ y ∂volume.restrict (Ioo (-b) b), ‖g (cartPoint (χ y) y)‖ ≤ K := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
    exact hK y (Ioo_subset_Icc_self hy)
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hle (by finiteness) (by finiteness)).mpr
  have he : szegoWeightedNumerator a b χ χ' g =
      (fun x => curvedCauchyNumerator a b χ χ' x * g (cartPoint (χ x) x)) := by
    funext y
    exact mul_comm _ _
  rw [he]
  exact hi.mul_bdd hG hB

/-- The existing sign T(w)/w→1 selects the denominator T(w)+w in
the square identity. This proves T(w)−w stays bounded, quantitatively,
without imposing any directional restriction at infinity. -/
theorem curvedRoot_sub_id_eventually_bounded (D : SzegoData a b M L C χ χ' g U) :
    ∀ᶠ w : ℂ in cocompact ℂ,
      ‖curvedRoot a b χ w-w‖ ≤
        ‖cartPoint a b+cartPoint a (-b)‖+‖cartPoint a b*cartPoint a (-b)‖ := by
  let A := cartPoint a b
  let B := cartPoint a (-b)
  let T (w : ℂ) := curvedRoot a b χ w
  have ha : A ∈ curvedCut b χ := by
    have H := szegoInf_arc_mem_cut (χ := χ) (show b ∈ Icc (-b) b from ⟨by linarith only [D.height_pos],le_rfl⟩)
    rwa [D.right_end] at H
  have hb : B ∈ curvedCut b χ := by
    have H := szegoInf_arc_mem_cut (χ := χ) (show -b ∈ Icc (-b) b from ⟨le_rfl,by linarith only [D.height_pos]⟩)
    rwa [D.left_end] at H
  have hK : IsCompact (curvedCut b χ) := by
    rw [curvedCut_eq_horizontalGraph]
    exact isCompact_horizontalGraph D.graph_cont
  have hLarge : ∀ᶠ w : ℂ in cocompact ℂ, 1 ≤ ‖w‖ :=
    tendsto_norm_cocompact_atTop.eventually_ge_atTop 1
  have hSign : ∀ᶠ w : ℂ in cocompact ℂ, ‖T w/w-1‖ < 1 := by
    have H := curvedRoot_at_infinity D.height_pos D.graph_cont (fun y hy => (D.graph_value y hy).1)
    simpa only [Metric.mem_ball,dist_eq_norm,T] using
      H.eventually (Metric.ball_mem_nhds (1:ℂ) (by norm_num : (0:ℝ)<1))
  filter_upwards [hK.compl_mem_cocompact,hLarge,hSign] with w hw hlarge hsign
  have hwp : 0 < ‖w‖ := zero_lt_one.trans_le hlarge
  have hw₀ : w ≠ 0 := norm_ne_zero_iff.mp hwp.ne'
  have hu : 1 ≤ ‖T w/w+1‖ := by
    have H := norm_sub_le (T w/w+1) (T w/w-1)
    rw [show (T w/w+1)-(T w/w-1) = (2:ℂ) by ring,show ‖(2:ℂ)‖=(2:ℝ) by norm_num] at H
    linarith only [H,hsign]
  have hTw : ‖w‖ ≤ ‖T w+w‖ := by
    rw [show T w+w = (T w/w+1)*w by rw [add_mul,div_mul_cancel₀ _ hw₀,one_mul],norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hu
  have hA : w ≠ A := fun he => hw (he.symm ▸ ha)
  have hB : w ≠ B := fun he => hw (he.symm ▸ hb)
  have hpoly : (T w-w)*(T w+w) = -(A+B)*w+A*B := by
    calc
      _ = T w^2-w^2 := by ring
      _ = _ := by
        rw [show T w^2 = (w-A)*(w-B) from curvedRoot_square (χ := χ) hA hB]
        ring
  apply (mul_le_mul_iff_left₀ hwp).mp
  calc
    ‖T w-w‖*‖w‖ ≤ ‖T w-w‖*‖T w+w‖ :=
      mul_le_mul_of_nonneg_left hTw (norm_nonneg _)
    _ = ‖-(A+B)*w+A*B‖ := by rw [← norm_mul,hpoly]
    _ ≤ ‖A+B‖*‖w‖+‖A*B‖ := by
      simpa only [norm_mul, norm_neg] using norm_add_le (-(A+B)*w) (A*B)
    _ ≤ (‖A+B‖+‖A*B‖)*‖w‖ := by
      rw [add_mul]
      have hB' : ‖A*B‖ ≤ ‖A*B‖*‖w‖ :=
        le_mul_of_one_le_right (norm_nonneg (A*B)) hlarge
      exact add_le_add le_rfl hB'

/-- The exponent has a quantitative first error O(1/|w|) with its
actual minus sign. This is obtained before exponentiating. -/
theorem szegoExponent_sub_infinity_eventually_le (D : SzegoData a b M L C χ χ' g U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ w : ℂ in cocompact ℂ,
      ‖szegoExponent a b χ χ' g w-szegoExponentInfinity a b χ χ' g‖ ≤ B/‖w‖ := by
  let S (y : ℝ) := cartPoint (χ y) y
  let W := szegoWeightedNumerator a b χ χ' g
  let T (w : ℂ) := curvedRoot a b χ w
  let c : ℂ := 2*(Real.pi:ℂ)*I
  let J := Ioo (-b) b
  let μ : Measure ℝ := volume.restrict J
  let B := ‖cartPoint a b+cartPoint a (-b)‖+‖cartPoint a b*cartPoint a (-b)‖
  have hle : -b ≤ b := by linarith only [D.height_pos]
  have hWi : Integrable W μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hle (by finiteness) (by finiteness)).mp
      (szegoWeightedNumerator_intervalIntegrable D)
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (szegoInf_arc_continuousOn D.graph_cont)
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans (hR 0 ⟨by linarith [D.height_pos],D.height_pos.le⟩)
  have hMass : 0 ≤ ∫ y, ‖W y‖ ∂μ := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨2*(B+R)*(∫ y, ‖W y‖ ∂μ)/‖c‖,by dsimp [B]; positivity,?_⟩
  have hLarge : ∀ᶠ w : ℂ in cocompact ℂ, 2*R+1 ≤ ‖w‖ :=
    tendsto_norm_cocompact_atTop.eventually_ge_atTop _
  filter_upwards [hLarge,curvedRoot_sub_id_eventually_bounded D] with w hw hT
  have hwp : 0 < ‖w‖ := by linarith only [hw,hR₀]
  let F (y : ℝ) := W y/(S y-w)
  have hGap (y : ℝ) (hy : y ∈ J) : ‖w‖/2 ≤ ‖S y-w‖ := by
    have H := norm_sub_le (S y-w) (S y)
    rw [show (S y-w)-S y = -w by ring,norm_neg] at H
    have H' := hR y (Ioo_subset_Icc_self hy)
    linarith only [H,H',hw]
  have hDen (y : ℝ) (hy : y ∈ J) : S y-w ≠ 0 :=
    norm_ne_zero_iff.mp ((half_pos hwp).trans_le (hGap y hy)).ne'
  have hSc : ContinuousOn S J := (szegoInf_arc_continuousOn D.graph_cont).mono Ioo_subset_Icc_self
  have hInv : ContinuousOn (fun y => (S y-w)⁻¹) J :=
    (hSc.sub continuousOn_const).inv₀ hDen
  have hm : AEStronglyMeasurable F μ := by
    simpa only [F,div_eq_mul_inv,Pi.mul_def] using
      hWi.aestronglyMeasurable.mul (hInv.aestronglyMeasurable measurableSet_Ioo)
  have hF : Integrable F μ := by
    refine (hWi.norm.div_const (‖w‖/2)).mono' hm ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
    rw [show ‖F y‖ = ‖W y‖/‖S y-w‖ from norm_div _ _]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hwp) (hGap y hy)
  have hEF (y : ℝ) : g (S y)*curvedPlusDensity a b χ χ' w y = F y := by
    simp only [F,W,szegoWeightedNumerator,curvedPlusDensity,curvedCauchyNumerator,S,
      mul_inv_rev,div_eq_mul_inv]
    ring
  have he : szegoExponent a b χ χ' g w-szegoExponentInfinity a b χ χ' g =
      (∫ y, T w*F y+W y ∂μ)/c := by
    unfold szegoExponent szegoExponentInfinity
    change T w*((∫ y in (-b)..b, g (S y)*curvedPlusDensity a b χ χ' w y)/c)
      - (-(∫ y in (-b)..b, W y)/c) = _
    simp_rw [hEF,intervalIntegral.integral_of_le hle,integral_Ioc_eq_integral_Ioo]
    rw [integral_add (hF.const_mul _) hWi,integral_const_mul]
    ring
  have hBounds : ∀ᵐ y ∂μ, ‖T w*F y+W y‖ ≤
      (2*(B+R)/‖w‖)*‖W y‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
    have he : T w*F y+W y = ((T w-w+S y)/(S y-w))*W y := by
      unfold F
      field_simp [hDen y hy]
      ring
    have hTop : ‖T w-w+S y‖ ≤ B+R :=
      (norm_add_le _ _).trans (add_le_add hT (hR y (Ioo_subset_Icc_self hy)))
    rw [he,norm_mul,norm_div]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc
      _ ≤ ‖T w-w+S y‖/(‖w‖/2) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hwp) (hGap y hy)
      _ ≤ (B+R)/(‖w‖/2) := div_le_div_of_nonneg_right hTop (half_pos hwp).le
      _ = _ := by ring
  have hI : ‖∫ y, T w*F y+W y ∂μ‖ ≤ 2*(B+R)*(∫ y, ‖W y‖ ∂μ)/‖w‖ := calc
    _ ≤ ∫ y, (2*(B+R)/‖w‖)*‖W y‖ ∂μ :=
      norm_integral_le_of_norm_le (hWi.norm.const_mul _) hBounds
    _ = _ := by rw [integral_const_mul]; ring
  rw [he,norm_div]
  exact (div_le_div_of_nonneg_right hI (norm_nonneg _)).trans_eq (by ring)

/-- Quantitative first error for D, with no restriction on the
direction of approach to infinity. -/
theorem szegoFunction_sub_infinity_isBigO (D : SzegoData a b M L C χ χ' g U) :
    (fun w : ℂ => szegoFunction a b χ χ' g w - szegoInfinity a b χ χ' g)
      =O[cocompact ℂ] (fun w : ℂ => w⁻¹) := by
  obtain ⟨B,hB,hErr⟩ := szegoExponent_sub_infinity_eventually_le D
  let dLim := szegoInfinity a b χ χ' g
  let E (w : ℂ) := szegoExponent a b χ χ' g w-szegoExponentInfinity a b χ χ' g
  refine Asymptotics.IsBigO.of_bound (2*‖dLim‖*B) ?_
  have hLarge : ∀ᶠ w : ℂ in cocompact ℂ, max 1 B ≤ ‖w‖ :=
    tendsto_norm_cocompact_atTop.eventually_ge_atTop _
  filter_upwards [hLarge,hErr] with w hw hE
  have hw₀ : 0 < ‖w‖ := zero_lt_one.trans_le ((le_max_left _ _).trans hw)
  have hb : ‖E w‖ ≤ 1 := hE.trans ((div_le_one hw₀).mpr ((le_max_right _ _).trans hw))
  have he : szegoFunction a b χ χ' g w-dLim = dLim*(Complex.exp (E w)-1) := by
    unfold szegoFunction dLim szegoInfinity E
    rw [Complex.exp_sub]
    field_simp [Complex.exp_ne_zero (szegoExponentInfinity a b χ χ' g)]
  change ‖szegoFunction a b χ χ' g w-dLim‖ ≤ _
  rw [he,norm_mul,norm_inv]
  calc
    _ ≤ ‖dLim‖*(2*‖E w‖) :=
      mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hb) (norm_nonneg _)
    _ ≤ ‖dLim‖*(2*(B/‖w‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by norm_num)) (norm_nonneg _)
    _ = _ := by ring

theorem szegoFunction_tendsto_infinity (D : SzegoData a b M L C χ χ' g U) :
    Tendsto (szegoFunction a b χ χ' g) (cocompact ℂ) (𝓝 (szegoInfinity a b χ χ' g)) := by
  have hi : Tendsto (fun w : ℂ => w⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded
  have H := (szegoFunction_sub_infinity_isBigO D).trans_tendsto hi
  simpa only [sub_add_cancel,zero_add] using H.add (tendsto_const_nhds (x := szegoInfinity a b χ χ' g))

/-- The input g is sampled only on the source curve. In particular
holomorphy of D on the exterior does not require extending g off the
tube, and uses L¹ of the weighted numerator rather than L². -/
theorem szegoFunction_holomorphic (D : SzegoData a b M L C χ χ' g U) :
    AnalyticOnNhd ℂ (szegoFunction a b χ χ' g) (curvedCut b χ)ᶜ := by
  let J := Ioo (-b) b
  let μ : Measure ℝ := volume.restrict J
  let S (y : ℝ) := cartPoint (χ y) y
  let W := szegoWeightedNumerator a b χ χ' g
  let F (z : ℂ) (y : ℝ) := W y/(S y-z)
  let G (z : ℂ) (y : ℝ) := W y/(S y-z)^2
  have hle : -b ≤ b := by linarith only [D.height_pos]
  have hWi : Integrable W μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hle (by finiteness) (by finiteness)).mp
      (szegoWeightedNumerator_intervalIntegrable D)
  have heF (z : ℂ) : (fun y => g (S y)*curvedPlusDensity a b χ χ' z y) = F z := by
    funext y
    simp only [F,W,szegoWeightedNumerator,curvedPlusDensity,curvedCauchyNumerator,S,
      mul_inv_rev,div_eq_mul_inv]
    ring
  have he : szegoFunction a b χ χ' g =
      (fun z => Complex.exp (curvedRoot a b χ z*((∫ y, F z y ∂μ)/(2*(Real.pi:ℂ)*I)))) := by
    funext z
    unfold szegoFunction szegoExponent
    rw [intervalIntegral.integral_of_le hle,integral_Ioc_eq_integral_Ioo,heF z]
  have hK := curvedCut_closed D.graph_cont
  rw [he]
  apply DifferentiableOn.analyticOnNhd _ hK.isOpen_compl
  intro w hw
  let δ := infDist w (curvedCut b χ)
  let V := ball w (δ/2)
  have hS (y : ℝ) (hy : y ∈ J) : S y ∈ curvedCut b χ :=
    szegoInf_arc_mem_cut ⟨hy.1.le,hy.2.le⟩
  have hb₀ : (0:ℝ) ∈ J := ⟨by linarith only [D.height_pos],D.height_pos⟩
  have hδ : 0 < δ := (hK.notMem_iff_infDist_pos ⟨S 0,hS 0 hb₀⟩).mp hw
  have hV : V ∈ 𝓝 w := ball_mem_nhds _ (half_pos hδ)
  have hwV : w ∈ V := mem_ball_self (half_pos hδ)
  have hgap (y : ℝ) (hy : y ∈ J) (z : ℂ) (hz : z ∈ V) :
      δ/2 ≤ ‖S y-z‖ := by
    have H₀ : δ ≤ ‖S y-w‖ := by
      simpa only [dist_comm w (S y),dist_eq_norm] using infDist_le_dist_of_mem (x := w) (hS y hy)
    have H := norm_sub_le (S y-z) (w-z)
    rw [sub_sub_sub_cancel_right] at H
    have H₁ : ‖w-z‖ < δ/2 := by simpa only [V,mem_ball,dist_eq_norm,norm_sub_rev z w] using hz
    linarith only [H,H₀,H₁]
  have hne (y : ℝ) (hy : y ∈ J) (z : ℂ) (hz : z ∈ V) : S y-z ≠ 0 :=
    norm_ne_zero_iff.mp ((half_pos hδ).trans_le (hgap y hy z hz)).ne'
  have hSc : ContinuousOn S J := (szegoInf_arc_continuousOn D.graph_cont).mono Ioo_subset_Icc_self
  have hInv (z : ℂ) (hz : z ∈ V) : ContinuousOn (fun y => (S y-z)⁻¹) J :=
    (hSc.sub continuousOn_const).inv₀ (fun y hy => hne y hy z hz)
  have hFm (z : ℂ) (hz : z ∈ V) : AEStronglyMeasurable (F z) μ := by
    simpa only [F,div_eq_mul_inv,Pi.mul_def] using
      hWi.aestronglyMeasurable.mul ((hInv z hz).aestronglyMeasurable measurableSet_Ioo)
  have hGm : AEStronglyMeasurable (G w) μ := by
    simpa only [G,div_eq_mul_inv,Pi.mul_def,Pi.pow_apply,inv_pow] using
      hWi.aestronglyMeasurable.mul (((hInv w hwV).pow 2).aestronglyMeasurable measurableSet_Ioo)
  have hFi : Integrable (F w) μ := by
    refine (hWi.norm.div_const (δ/2)).mono' (hFm w hwV) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
    rw [show ‖F w y‖ = ‖W y‖/‖S y-w‖ from norm_div _ _]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hδ) (hgap y hy w hwV)
  have hBound : ∀ᵐ y ∂μ, ∀ z ∈ V, ‖G z y‖ ≤ ‖W y‖/(δ/2)^2 := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy z hz
    change ‖W y/(S y-z)^2‖ ≤ _
    rw [norm_div,norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ (half_pos hδ).le (hgap y hy z hz) 2)
  have hD : ∀ᵐ y ∂μ, ∀ z ∈ V, HasDerivAt (fun z => F z y) (G z y) z := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy z hz
    have H := (((hasDerivAt_const z (S y)).sub (hasDerivAt_id z)).inv (hne y hy z hz)).const_mul (W y)
    simpa only [F,G,zero_sub,neg_neg,div_eq_mul_inv,neg_div,mul_comm (W y),
      Pi.sub_apply,id_eq,Pi.inv_apply,one_mul] using H
  have hFM : ∀ᶠ z in 𝓝 w, AEStronglyMeasurable (F z) μ := by
    filter_upwards [hV] with z hz
    exact hFm z hz
  have hC := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hV hFM hFi hGm
    hBound (hWi.norm.div_const ((δ/2)^2)) hD
  have hT := (curvedRoot_holomorphic D.height_pos D.graph_cont D.left_end D.right_end
    (fun y hy => (D.graph_value y hy).1) w hw).differentiableAt
  exact (hT.mul (hC.2.differentiableAt.div_const _)).cexp.differentiableWithinAt

end
end Nuttall.DeficitI.SzegoInfinity
