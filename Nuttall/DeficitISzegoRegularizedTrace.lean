import Nuttall.DeficitICurvedCauchyAnalytic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Regularization for the physical curved-cut Szegő factor. The
subtracted divided difference is defined on the diagonal as well. -/
namespace Nuttall.DeficitI.SzegoRegularizedTrace

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedCauchyDeformation
open Nuttall.DeficitI.CurvedCauchyValue
open Nuttall.DeficitI.CurvedCauchyAnalytic
open scoped Interval Topology

noncomputable section

/-- The tube can be any open real-convex neighborhood of the physical
cut (in particular a right half-plane). Its complex derivative bound
is needed only for uniform control of the removable quotient. -/
structure SzegoData (a b M L C : ℝ) (χ χ' : ℝ → ℝ)
    (g : ℂ → ℂ) (U : Set ℂ) : Prop where
  height_pos : 0 < b
  graph_value : ∀ y ∈ Ioo (-b) b, a < χ y ∧ χ y ≤ M
  graph_deriv : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (χ' y) y
  graph_deriv_cont : ContinuousOn χ' (Ioo (-b) b)
  graph_cont : ContinuousOn χ (Icc (-b) b)
  graph_deriv_bound : ∀ y ∈ Ioo (-b) b, |χ' y| ≤ L
  left_end : χ (-b) = a
  right_end : χ b = a
  tube_open : IsOpen U
  tube_convex : Convex ℝ U
  cut_subset : curvedCut b χ ⊆ U
  analytic : AnalyticOnNhd ℂ g U
  deriv_bound : ∀ z ∈ U, ‖deriv g z‖ ≤ C

/-- The usual divided difference with its derivative value on the
diagonal. There is no small-denominator constant. -/
theorem dslope_norm_le_on_convex {g : ℂ → ℂ} {U : Set ℂ}
    {C : ℝ} {s w : ℂ} (hU : Convex ℝ U)
    (hg : ∀ z ∈ U, DifferentiableAt ℂ g z)
    (hC : ∀ z ∈ U, ‖deriv g z‖ ≤ C)
    (hs : s ∈ U) (hw : w ∈ U) : ‖dslope g s w‖ ≤ C := by
  rcases eq_or_ne w s with rfl | hne
  · rw [dslope_same]
    exact hC _ hs
  · rw [dslope_of_ne g hne, slope_def_field, norm_div,
      div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
    exact Convex.norm_image_sub_le_of_norm_deriv_le hg hC hU hs hw

private theorem szego_dslope_symm (g : ℂ → ℂ) (s w : ℂ) : dslope g s w = dslope g w s := by
  rcases eq_or_ne w s with rfl | h
  · rfl
  · rw [dslope_of_ne g h,dslope_of_ne g h.symm,slope_comm]

private theorem szego_arc_mem_cut {b : ℝ} {χ : ℝ → ℝ} {y : ℝ}
    (hy : y ∈ Icc (-b) b) : cartPoint (χ y) y ∈ curvedCut b χ := by
  change (cartPoint (χ y) y).im ∈ Icc (-b) b ∧
    (cartPoint (χ y) y).re = χ (cartPoint (χ y) y).im
  rw [cartPoint_im,cartPoint_re]
  exact ⟨hy,rfl⟩

private theorem szego_arc_continuousOn {b : ℝ} {χ : ℝ → ℝ}
    (hχ : ContinuousOn χ (Icc (-b) b)) :
    ContinuousOn (fun y : ℝ => cartPoint (χ y) y) (Ioo (-b) b) := by
  unfold cartPoint
  exact (Complex.continuous_ofReal.comp_continuousOn (hχ.mono Ioo_subset_Icc_self)).add
    (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)

def szegoRegularizedDensity (a b : ℝ) (χ χ' : ℝ → ℝ)
    (g : ℂ → ℂ) (w : ℂ) (y : ℝ) : ℂ :=
  dslope g (cartPoint (χ y) y) w * curvedCauchyNumerator a b χ χ' y

/-- Continuous correction, including at the entire cut. -/
def szegoH (a b : ℝ) (χ χ' : ℝ → ℝ) (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  (∫ y in (-b)..b, szegoRegularizedDensity a b χ χ' g w y)/(2*(Real.pi:ℂ)*I)

/-- The defining analytic exponent; not the principal logarithm of its
exponential. The original Cauchy kernel fixes the normalization. -/
def szegoExponent (a b : ℝ) (χ χ' : ℝ → ℝ) (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  curvedRoot a b χ w *
    ((∫ y in (-b)..b, g (cartPoint (χ y) y) * curvedPlusDensity a b χ χ' w y)/(2*(Real.pi:ℂ)*I))

def szegoFunction (a b : ℝ) (χ χ' : ℝ → ℝ) (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  Complex.exp (szegoExponent a b χ χ' g w)

namespace SzegoData

variable {a b M L C : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {U : Set ℂ}
variable (D : SzegoData a b M L C χ χ' g U)
include D

private theorem height_order : -b ≤ b := by linarith only [D.height_pos]

private theorem numerator_aestronglyMeasurable :
    AEStronglyMeasurable (curvedCauchyNumerator a b χ χ') (volume.restrict (Ioo (-b) b)) := by
  let z₀ := cartPoint 0 (b+1)
  have hz₀ : z₀ ∉ curvedCut b χ := by
    intro H
    have H' : (z₀.im) ≤ b := H.1.2
    rw [show z₀.im = b+1 from cartPoint_im _ _] at H'
    linarith
  have hi := (curvedCauchyIntegral_hasDerivAt D.height_pos D.graph_cont
    (fun y hy => (D.graph_value y hy).1) D.graph_deriv_cont D.graph_deriv_bound hz₀).1
  have hI : -b ≤ b := D.height_order
  have hi' : IntegrableOn (curvedPlusDensity a b χ χ' z₀) (Ioo (-b) b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hI (by finiteness) (by finiteness)).mp hi
  have hγ := (szego_arc_continuousOn D.graph_cont).sub
    (continuousOn_const (c := z₀))
  refine (hi'.aestronglyMeasurable.mul (hγ.aestronglyMeasurable measurableSet_Ioo)).congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
  let V := cartPoint (χ y) y-z₀
  have hn : V ≠ 0 := by
    intro he
    have E : cartPoint (χ y) y = z₀ := sub_eq_zero.mp he
    exact hz₀ (E ▸ szego_arc_mem_cut ⟨hy.1.le, hy.2.le⟩)
  change curvedPlusDensity a b χ χ' z₀ y*V = curvedCauchyNumerator a b χ χ' y
  change (plusTrace a b χ y*V)⁻¹*((χ' y:ℂ)+I)*V = _
  rw [mul_inv_rev]
  calc
    _ = curvedCauchyNumerator a b χ χ' y*(V⁻¹*V) := by unfold curvedCauchyNumerator; ring
    _ = _ := by rw [inv_mul_cancel₀ hn,mul_one]

private theorem numerator_integrable :
    IntegrableOn (curvedCauchyNumerator a b χ χ') (Ioo (-b) b) volume := by
  have hI : -b ≤ b := D.height_order
  have h := (arcsineWeight_integrable D.height_pos).const_mul (L+1)
  have h' : IntegrableOn (fun y => (L+1)*arcsineWeight b y) (Ioo (-b) b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hI (by finiteness) (by finiteness)).mp h
  refine h'.mono' D.numerator_aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
  exact curvedCauchyNumerator_arcsine_bound D.height_pos hy (D.graph_value y hy).1 (D.graph_deriv_bound y hy)

private theorem dslope_continuousOn {s : ℂ} (hs : s ∈ U) :
    ContinuousOn (dslope g s) U :=
  (continuousOn_dslope (D.tube_open.mem_nhds hs)).mpr
    ⟨D.analytic.continuousOn,(D.analytic s hs).differentiableAt⟩

private theorem regularized_aestronglyMeasurable {w : ℂ} (hw : w ∈ U) :
    AEStronglyMeasurable (szegoRegularizedDensity a b χ χ' g w)
      (volume.restrict (Ioo (-b) b)) := by
  have hC := (D.dslope_continuousOn hw).comp (szego_arc_continuousOn D.graph_cont)
    (fun y hy => D.cut_subset (szego_arc_mem_cut ⟨hy.1.le,hy.2.le⟩))
  have h' : ContinuousOn (fun y => dslope g (cartPoint (χ y) y) w) (Ioo (-b) b) :=
    hC.congr fun y _ => szego_dslope_symm g _ _
  exact (h'.aestronglyMeasurable measurableSet_Ioo).mul D.numerator_aestronglyMeasurable

theorem regularizedDensity_uniform_bound {w : ℂ} (hw : w ∈ U) {y : ℝ} (hy : y ∈ Ioo (-b) b) :
    ‖szegoRegularizedDensity a b χ χ' g w y‖ ≤ C*‖curvedCauchyNumerator a b χ χ' y‖ := by
  rw [szegoRegularizedDensity,norm_mul]
  exact mul_le_mul_of_nonneg_right
    (dslope_norm_le_on_convex D.tube_convex (fun z hz => (D.analytic z hz).differentiableAt)
      D.deriv_bound (D.cut_subset (szego_arc_mem_cut ⟨hy.1.le,hy.2.le⟩)) hw)
    (norm_nonneg _)

/-- The regularized integral has a single continuous value on the cut,
with one integrable bound independent of the target throughout the tube. -/
theorem szegoH_continuousOn : ContinuousOn (szegoH a b χ χ' g) U := by
  let J := Ioo (-b) b
  let μ : Measure ℝ := volume.restrict J
  let F (z : ℂ) (y : ℝ) := szegoRegularizedDensity a b χ χ' g z y
  have hB : Integrable (fun y => C*‖curvedCauchyNumerator a b χ χ' y‖) μ :=
    D.numerator_integrable.norm.const_mul C
  have hC : ContinuousOn (fun z => ∫ y, F z y ∂μ) U := by
    intro w hw
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun y => C*‖curvedCauchyNumerator a b χ χ' y‖)
    · filter_upwards [self_mem_nhdsWithin (a := w) (s := U)] with z hz
      exact D.regularized_aestronglyMeasurable hz
    · filter_upwards [self_mem_nhdsWithin (a := w) (s := U)] with z hz
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
      exact D.regularizedDensity_uniform_bound hz hy
    · exact hB
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
      have hs := D.cut_subset (szego_arc_mem_cut ⟨hy.1.le,hy.2.le⟩)
      exact ((D.dslope_continuousOn hs).mul continuousOn_const) w hw
  unfold szegoH
  simp_rw [intervalIntegral.integral_of_le (D.height_order),integral_Ioc_eq_integral_Ioo]
  exact hC.div_const _

/-- Actual absolute integrability of the regularized density, even at
a point of the cut or at an endpoint. -/
theorem regularizedDensity_intervalIntegrable {w : ℂ} (hw : w ∈ U) :
    IntervalIntegrable (szegoRegularizedDensity a b χ χ' g w) volume (-b) b := by
  have hB : IntegrableOn (fun y => C*‖curvedCauchyNumerator a b χ χ' y‖) (Ioo (-b) b) volume :=
    D.numerator_integrable.norm.const_mul C
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (D.height_order)
    (by finiteness) (by finiteness)).mpr
  refine hB.mono' (D.regularized_aestronglyMeasurable hw) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
  exact D.regularizedDensity_uniform_bound hw hy

private theorem lower_tip_mem_cut :
    cartPoint a (-b) ∈ curvedCut b χ := by
  have H := szego_arc_mem_cut (χ := χ) (show -b ∈ Icc (-b) b from ⟨le_rfl,D.height_order⟩)
  rwa [D.left_end] at H

private theorem upper_tip_mem_cut :
    cartPoint a b ∈ curvedCut b χ := by
  have H := szego_arc_mem_cut (χ := χ) (show b ∈ Icc (-b) b from ⟨D.height_order,le_rfl⟩)
  rwa [D.right_end] at H

/-- Exact normalization of the regularization, and actual integrability
of the original weighted Cauchy kernel off the cut. The coefficient is
one half because the already proved Cauchy integral equals 1/(2T). -/
theorem szegoExponent_eq {w : ℂ} (hw : w ∈ U) (hoff : w ∉ curvedCut b χ) :
    IntervalIntegrable (fun y => g (cartPoint (χ y) y)*curvedPlusDensity a b χ χ' w y)
      volume (-b) b ∧
    szegoExponent a b χ χ' g w =
      g w/2 + curvedRoot a b χ w*szegoH a b χ χ' g w := by
  let S (y : ℝ) := cartPoint (χ y) y
  let P := curvedPlusDensity a b χ χ' w
  let G := szegoRegularizedDensity a b χ χ' g w
  let T := curvedRoot a b χ w
  let c : ℂ := 2*(Real.pi:ℂ)*I
  have hP : IntervalIntegrable P volume (-b) b :=
    (curvedCauchyIntegral_hasDerivAt D.height_pos D.graph_cont (fun y hy => (D.graph_value y hy).1)
      D.graph_deriv_cont D.graph_deriv_bound hoff).1
  have hG : IntervalIntegrable G volume (-b) b := D.regularizedDensity_intervalIntegrable hw
  have hpoint (y : ℝ) (hy : y ∈ Ioo (-b) b) :
      g (S y)*P y = g w*P y+G y := by
    have hne : S y ≠ w := fun he => hoff (he ▸ szego_arc_mem_cut ⟨hy.1.le,hy.2.le⟩)
    have hds : dslope g (S y) w = (g (S y)-g w)/(S y-w) := by
      rw [szego_dslope_symm g (S y) w,dslope_of_ne g hne,slope_def_field]
    dsimp [P,G,szegoRegularizedDensity,curvedPlusDensity,curvedCauchyNumerator]
    rw [hds]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hsum : (∫ y in (-b)..b, g (S y)*P y) =
      g w*(∫ y in (-b)..b, P y)+(∫ y in (-b)..b, G y) := calc
    _ = ∫ y in (-b)..b, g w*P y+G y :=
      intervalIntegral.integral_congr_Ioo_of_le D.height_order hpoint
    _ = _ := by
      rw [intervalIntegral.integral_add (hP.const_mul _) hG,intervalIntegral.integral_const_mul]
  have hI : ((∫ y in (-b)..b, P y)/c) = (2*T)⁻¹ :=
    curvedCauchyIntegral_eq_curvedRoot_inv D.height_pos D.graph_value D.graph_deriv
      D.graph_deriv_cont D.graph_cont D.graph_deriv_bound D.left_end D.right_end hoff
  have hT : T ≠ 0 := curvedRoot_ne_zero (fun e => hoff (e.symm ▸ D.lower_tip_mem_cut))
  refine ⟨?_,?_⟩
  · have H : IntegrableOn (fun y => g w*P y+G y) (Ioo (-b) b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le D.height_order
        (by finiteness) (by finiteness)).mp ((hP.const_mul (g w)).add hG)
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le D.height_order
      (by finiteness) (by finiteness)).mpr
    exact H.congr_fun (fun y hy => (hpoint y hy).symm) measurableSet_Ioo
  · calc
      _ = T*(g w*((∫ y in (-b)..b, P y)/c)+szegoH a b χ χ' g w) := by
        change T*((∫ y in (-b)..b, g (S y)*P y)/c) = _
        rw [hsum,add_div]
        unfold szegoH c G
        ring
      _ = _ := by
        rw [hI]
        change T*(g w*(2*T)⁻¹+szegoH a b χ χ' g w) =
          g w/2+T*szegoH a b χ χ' g w
        field_simp [hT]

/-- Any verified sectorwise root limit transfers to the scalar factor
through the single continuous H. No new geometric sector is assumed. -/
theorem tendsto_szegoFunction_of_root
    {S : Set ℂ} {x T₀ : ℂ} (hx : x ∈ U) (hS : S ⊆ (curvedCut b χ)ᶜ)
    (hT : Tendsto (curvedRoot a b χ) (𝓝[S] x) (𝓝 T₀)) :
    Tendsto (szegoFunction a b χ χ' g) (𝓝[S] x)
      (𝓝 (Complex.exp (g x/2+T₀*szegoH a b χ χ' g x))) := by
  have hTube : U ∈ 𝓝[S] x :=
    mem_nhdsWithin_of_mem_nhds (D.tube_open.mem_nhds hx)
  have hg := (D.analytic x hx).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[S] x ≤ 𝓝 x)
  have hH := (D.szegoH_continuousOn.continuousAt (D.tube_open.mem_nhds hx)).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[S] x ≤ 𝓝 x)
  have hev : szegoFunction a b χ χ' g =ᶠ[𝓝[S] x]
      (fun w => Complex.exp (g w/2+curvedRoot a b χ w*szegoH a b χ χ' g w)) := by
    filter_upwards [self_mem_nhdsWithin,hTube] with w hwS hwU
    rw [szegoFunction,(D.szegoExponent_eq hwU (hS hwS)).2]
  exact (tendsto_congr' hev).mpr
    (Complex.continuous_exp.continuousAt.tendsto.comp ((hg.div_const (2:ℂ)).add (hT.mul hH)))

/-- The upward plus bank is the left sector. The two actual limits
have product e^g, by exact sign cancellation in their exponents. -/
theorem szegoFunction_traces_and_product {y : ℝ} (hy : y ∈ Ioo (-b) b) :
    let k := cartPoint (χ y) y
    let T₀ := stripRoot a b k
    let H₀ := szegoH a b χ χ' g k
    let Dp := Complex.exp (g k/2+(-T₀)*H₀)
    let Dm := Complex.exp (g k/2+T₀*H₀)
    Tendsto (szegoFunction a b χ χ' g) (𝓝[betweenCuts a b χ] k) (𝓝 Dp) ∧
    Tendsto (szegoFunction a b χ χ' g) (𝓝[rightPatch a b χ] k) (𝓝 Dm) ∧
    Dp*Dm = Complex.exp (g k) := by
  intro k T₀ H₀ Dp Dm
  have hk : k ∈ U := D.cut_subset (szego_arc_mem_cut ⟨hy.1.le,hy.2.le⟩)
  obtain ⟨hTp,hTm⟩ := curvedRoot_strip_traces D.height_pos hy (D.graph_value y hy).1
  have hplus : betweenCuts a b χ ⊆ (curvedCut b χ)ᶜ := fun _ hz hcut =>
    (ne_of_lt hz.2.2) hcut.2
  have hminus : rightPatch a b χ ⊆ (curvedCut b χ)ᶜ := fun _ hz hcut =>
    (ne_of_gt hz.2.2) hcut.2
  refine ⟨D.tendsto_szegoFunction_of_root hk hplus hTp,
    D.tendsto_szegoFunction_of_root hk hminus hTm,?_⟩
  dsimp [Dp,Dm]
  rw [← Complex.exp_add]
  congr 1
  ring

private theorem curvedRoot_tendsto_zero_at_tip
    {e : ℂ} (he : e = cartPoint a b ∨ e = cartPoint a (-b)) :
    Tendsto (curvedRoot a b χ) (𝓝[(curvedCut b χ)ᶜ] e) (𝓝 0) := by
  let R (z : ℂ) := Real.sqrt (‖z-cartPoint a b‖*‖z-cartPoint a (-b)‖)
  have hR : Continuous R := by unfold R; fun_prop
  have hR₀ : R e = 0 := by rcases he with h|h <;> simp [R,h]
  have hlim : Tendsto R (𝓝[(curvedCut b χ)ᶜ] e) (𝓝 0) := by
    rw [← hR₀]
    exact (hR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have He : (fun z => ‖curvedRoot a b χ z‖) =ᶠ[𝓝[(curvedCut b χ)ᶜ] e] R := by
    filter_upwards [self_mem_nhdsWithin (a := e) (s := (curvedCut b χ)ᶜ)] with z hz
    have hA : z ≠ cartPoint a b := fun he => hz (he.symm ▸ D.upper_tip_mem_cut)
    have hB : z ≠ cartPoint a (-b) := fun he => hz (he.symm ▸ D.lower_tip_mem_cut)
    rw [show R z = Real.sqrt (‖z-cartPoint a b‖*‖z-cartPoint a (-b)‖) from rfl,
      ← curvedRoot_norm_sq (χ := χ) hA hB,Real.sqrt_sq (norm_nonneg _)]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_zero] using (tendsto_congr' He).mpr hlim

/-- The two endpoint limits are exactly exp(g/2). The correction
does not contribute because H is continuous and T vanishes. -/
theorem szegoFunction_tendsto_at_tip
    {e : ℂ} (he : e = cartPoint a b ∨ e = cartPoint a (-b)) :
    Tendsto (szegoFunction a b χ χ' g) (𝓝[(curvedCut b χ)ᶜ] e)
      (𝓝 (Complex.exp (g e/2))) := by
  have heU : e ∈ U := D.cut_subset (by
    rcases he with h|h
    · exact h.symm ▸ D.upper_tip_mem_cut
    · exact h.symm ▸ D.lower_tip_mem_cut)
  simpa only [zero_mul,add_zero] using
    D.tendsto_szegoFunction_of_root heU (subset_rfl : (curvedCut b χ)ᶜ ⊆ (curvedCut b χ)ᶜ)
      (D.curvedRoot_tendsto_zero_at_tip he)

end SzegoData
end
end Nuttall.DeficitI.SzegoRegularizedTrace
