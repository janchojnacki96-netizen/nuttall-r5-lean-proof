import Nuttall.DeficitISzegoRegularizedTrace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! A genuinely local tube suffices for the scalar Szegő factor.
Only the small balls near sources are required to lie in the larger
analytic set; neither the target tube nor the larger set is assumed convex. -/
namespace Nuttall.DeficitI.SzegoLocalTubeBound

open Complex Set Metric MeasureTheory Filter
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedCauchyDeformation
open Nuttall.DeficitI.CurvedCauchyValue
open Nuttall.DeficitI.CurvedCauchyAnalytic
open Nuttall.DeficitI.SzegoRegularizedTrace
open scoped Interval Topology

noncomputable section

/-- Close targets use the segment in one source ball. Distant targets
use the uniform bounds on the two values. In particular this estimate
also covers exact coincidence of the source and target. -/
theorem dslope_norm_le_of_guarded_source_ball
    {g : ℂ → ℂ} {s w : ℂ} {η B G : ℝ} {W : Set ℂ}
    (hη : 0 < η) (hG : 0 ≤ G) (hW : Convex ℝ W) (hsW : s ∈ W) (hwW : w ∈ W)
    (hg : ∀ z ∈ ball s η ∩ W, DifferentiableAt ℂ g z)
    (hB : ∀ z ∈ ball s η ∩ W, ‖deriv g z‖ ≤ B)
    (hs : ‖g s‖ ≤ G) (hw : ‖g w‖ ≤ G) :
    ‖dslope g s w‖ ≤ max B (2*G/η) := by
  by_cases hn : w ∈ ball s η
  · exact (dslope_norm_le_on_convex ((convex_ball s η).inter hW) hg hB
      ⟨mem_ball_self hη,hsW⟩ ⟨hn,hwW⟩).trans (le_max_left _ _)
  · have hd : η ≤ ‖w-s‖ := by
      exact le_of_not_gt (by simpa only [mem_ball,dist_eq_norm] using hn)
    have hne : w ≠ s := fun e => hn (e.symm ▸ mem_ball_self hη)
    rw [dslope_of_ne _ hne,slope_def_field,norm_div]
    refine le_trans ?_ (le_max_right _ _)
    calc
      _ ≤ (2*G)/‖w-s‖ := by
        apply div_le_div_of_nonneg_right _ (hη.le.trans hd)
        exact (norm_sub_le _ _).trans (by linarith only [hs,hw])
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hη hd

/-- Unguarded source balls are the special case W = univ. -/
theorem dslope_norm_le_of_source_ball
    {g : ℂ → ℂ} {s w : ℂ} {η B G : ℝ} (hη : 0 < η) (hG : 0 ≤ G)
    (hg : ∀ z ∈ ball s η, DifferentiableAt ℂ g z)
    (hB : ∀ z ∈ ball s η, ‖deriv g z‖ ≤ B)
    (hs : ‖g s‖ ≤ G) (hw : ‖g w‖ ≤ G) :
    ‖dslope g s w‖ ≤ max B (2*G/η) :=
  dslope_norm_le_of_guarded_source_ball hη hG convex_univ (mem_univ _) (mem_univ _)
    (fun z hz => hg z hz.1) (fun z hz => hB z hz.1) hs hw

/-- Exact source mass, independent of the height of the cut. Endpoint
integrability is supplied by the already verified arcsine majorant. -/
theorem arcsineWeight_intervalIntegral {b : ℝ} (hb : 0 < b) :
    (∫ y in (-b)..b, arcsineWeight b y) = Real.pi := by
  let f (y : ℝ) := Real.arcsin (y/b)
  have hc : ContinuousOn f (Icc (-b) b) :=
    (Real.continuous_arcsin.comp (continuous_id.div_const b)).continuousOn
  have hd : ∀ y ∈ Ioo (-b) b, HasDerivAt f (arcsineWeight b y) y := by
    intro y hy
    have hl : -1 < y/b := by
      rw [lt_div_iff₀ hb,neg_one_mul]
      exact hy.1
    have hr : y/b < 1 := by
      rw [div_lt_iff₀ hb,one_mul]
      exact hy.2
    have H := (Real.hasDerivAt_arcsin hl.ne' hr.ne).comp y ((hasDerivAt_id' y).div_const b)
    have he : b^2-y^2 = b^2*(1-(y/b)^2) := by
      field_simp [hb.ne']
    change HasDerivAt (Real.arcsin ∘ fun x : ℝ => x/b) _ y
    convert H using 1
    unfold arcsineWeight
    rw [he, Real.sqrt_mul (sq_nonneg b),Real.sqrt_sq hb.le]
    simp [div_eq_mul_inv,mul_inv_rev,mul_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by linarith : -b ≤ b) hc hd (arcsineWeight_integrable hb)]
  simp [f,hb.ne',Real.arcsin_neg,Real.arcsin_one]

private theorem arc_mem_cut {b : ℝ} {χ : ℝ → ℝ} {y : ℝ}
    (hy : y ∈ Icc (-b) b) : cartPoint (χ y) y ∈ curvedCut b χ := by
  change (cartPoint (χ y) y).im ∈ Icc (-b) b ∧
    (cartPoint (χ y) y).re = χ (cartPoint (χ y) y).im
  rw [cartPoint_im,cartPoint_re]
  exact ⟨hy,rfl⟩

private theorem arc_continuousOn {b : ℝ} {χ : ℝ → ℝ}
    (hχ : ContinuousOn χ (Icc (-b) b)) :
    ContinuousOn (fun y : ℝ => cartPoint (χ y) y) (Ioo (-b) b) := by
  unfold cartPoint
  exact (Complex.continuous_ofReal.comp_continuousOn (hχ.mono Ioo_subset_Icc_self)).add
    (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)

private theorem local_dslope_symm (g : ℂ → ℂ) (s w : ℂ) : dslope g s w = dslope g w s := by
  rcases eq_or_ne w s with rfl | h
  · rfl
  · rw [dslope_of_ne g h,dslope_of_ne g h.symm,slope_comm]

private theorem dslope_id_eq_one (s w : ℂ) : dslope (fun z : ℂ => z) s w = 1 := by
  rcases eq_or_ne w s with rfl | h
  · rw [dslope_same]
    exact (hasDerivAt_id' _).deriv
  · rw [dslope_of_ne _ h,slope_def_field]
    exact div_self (sub_ne_zero.mpr h)

/-- The graph is recorded by the old Szegő package with the harmless
test function z ↦ z. The actual g only needs an analytic set V,
bounds on its values throughout target tube U, and derivative bounds on
source balls clipped by a convex guard W. Neither U nor V need be
convex. The guard may be chosen as univ for ordinary source balls. -/
structure SzegoLocalTubeData (a b M L η B G : ℝ) (χ χ' : ℝ → ℝ)
    (g : ℂ → ℂ) (U V W : Set ℂ) : Prop where
  graph : SzegoData a b M L 1 χ χ' (fun z : ℂ => z) univ
  tube_open : IsOpen U
  tube_subset : U ⊆ V
  guard_convex : Convex ℝ W
  tube_in_guard : U ⊆ W
  cut_subset : curvedCut b χ ⊆ U
  analytic : AnalyticOnNhd ℂ g V
  radius_pos : 0 < η
  value_nonneg : 0 ≤ G
  value_bound : ∀ z ∈ U, ‖g z‖ ≤ G
  source_ball : ∀ s ∈ curvedCut b χ, ball s η ∩ W ⊆ V
  source_deriv : ∀ s ∈ curvedCut b χ, ∀ z ∈ ball s η ∩ W, ‖deriv g z‖ ≤ B

namespace SzegoLocalTubeData

variable {a b M L η B G : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {U V W : Set ℂ}
variable (D : SzegoLocalTubeData a b M L η B G χ χ' g U V W)
include D

private theorem height_order : -b ≤ b := by linarith only [D.graph.height_pos]

/-- Test the old regularized density with the identity function.
No new measurability proof for the bank or its normalization. -/
theorem numerator_intervalIntegrable :
    IntervalIntegrable (curvedCauchyNumerator a b χ χ') volume (-b) b := by
  have he : szegoRegularizedDensity a b χ χ' (fun z : ℂ => z) 0 =
      curvedCauchyNumerator a b χ χ' := by
    funext y
    simp only [szegoRegularizedDensity,dslope_id_eq_one,one_mul]
  rw [← he]
  exact D.graph.regularizedDensity_intervalIntegrable (w := (0:ℂ)) (mem_univ _)

theorem dslope_bound {s w : ℂ} (hs : s ∈ curvedCut b χ) (hw : w ∈ U) :
    ‖dslope g s w‖ ≤ max B (2*G/η) :=
  dslope_norm_le_of_guarded_source_ball D.radius_pos D.value_nonneg D.guard_convex
    (D.tube_in_guard (D.cut_subset hs)) (D.tube_in_guard hw)
    (fun z hz => (D.analytic z (D.source_ball s hs hz)).differentiableAt)
    (D.source_deriv s hs) (D.value_bound s (D.cut_subset hs)) (D.value_bound w hw)

private theorem local_dslope_continuousOn {s : ℂ} (hs : s ∈ U) :
    ContinuousOn (dslope g s) U :=
  (continuousOn_dslope (D.tube_open.mem_nhds hs)).mpr
    ⟨D.analytic.continuousOn.mono D.tube_subset,(D.analytic s (D.tube_subset hs)).differentiableAt⟩

private theorem regularized_aestronglyMeasurable {w : ℂ} (hw : w ∈ U) :
    AEStronglyMeasurable (szegoRegularizedDensity a b χ χ' g w)
      (volume.restrict (Ioo (-b) b)) := by
  have hN : IntegrableOn (curvedCauchyNumerator a b χ χ') (Ioo (-b) b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le D.height_order
      (by finiteness) (by finiteness)).mp D.numerator_intervalIntegrable
  have hC := (D.local_dslope_continuousOn hw).comp (arc_continuousOn D.graph.graph_cont)
    (fun y hy => D.cut_subset (arc_mem_cut ⟨hy.1.le,hy.2.le⟩))
  have h' : ContinuousOn (fun y => dslope g (cartPoint (χ y) y) w) (Ioo (-b) b) :=
    hC.congr fun y _ => local_dslope_symm g _ _
  exact (h'.aestronglyMeasurable measurableSet_Ioo).mul hN.aestronglyMeasurable

theorem regularizedDensity_bound {w : ℂ} (hw : w ∈ U) {y : ℝ} (hy : y ∈ Ioo (-b) b) :
    ‖szegoRegularizedDensity a b χ χ' g w y‖ ≤
      max B (2*G/η)*‖curvedCauchyNumerator a b χ χ' y‖ := by
  rw [szegoRegularizedDensity,norm_mul]
  exact mul_le_mul_of_nonneg_right
    (D.dslope_bound (arc_mem_cut ⟨hy.1.le,hy.2.le⟩) hw) (norm_nonneg _)

theorem regularizedDensity_intervalIntegrable {w : ℂ} (hw : w ∈ U) :
    IntervalIntegrable (szegoRegularizedDensity a b χ χ' g w) volume (-b) b := by
  have hf : IntegrableOn (fun y => max B (2*G/η)*‖curvedCauchyNumerator a b χ χ' y‖)
      (Ioo (-b) b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le D.height_order
      (by finiteness) (by finiteness)).mp (D.numerator_intervalIntegrable.norm.const_mul _)
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le D.height_order
    (by finiteness) (by finiteness)).mpr
  refine hf.mono' (D.regularized_aestronglyMeasurable hw) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
  exact D.regularizedDensity_bound hw hy

/-- The same regularized integral extends through all of the cut,
including both endpoints, in the nonconvex tube. -/
theorem szegoH_continuousOn : ContinuousOn (szegoH a b χ χ' g) U := by
  let μ : Measure ℝ := volume.restrict (Ioo (-b) b)
  let F (z : ℂ) (y : ℝ) := szegoRegularizedDensity a b χ χ' g z y
  have hB : Integrable (fun y => max B (2*G/η)*‖curvedCauchyNumerator a b χ χ' y‖) μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le D.height_order
      (by finiteness) (by finiteness)).mp (D.numerator_intervalIntegrable.norm.const_mul _)
  have hC : ContinuousOn (fun z => ∫ y, F z y ∂μ) U := by
    intro w hw
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun y => max B (2*G/η)*‖curvedCauchyNumerator a b χ χ' y‖)
    · filter_upwards [self_mem_nhdsWithin (a := w) (s := U)] with z hz
      exact D.regularized_aestronglyMeasurable hz
    · filter_upwards [self_mem_nhdsWithin (a := w) (s := U)] with z hz
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
      exact D.regularizedDensity_bound hz hy
    · exact hB
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
      have hs := D.cut_subset (arc_mem_cut ⟨hy.1.le,hy.2.le⟩)
      exact ((D.local_dslope_continuousOn hs).mul continuousOn_const) w hw
  unfold szegoH
  simp_rw [intervalIntegral.integral_of_le D.height_order,integral_Ioc_eq_integral_Ioo]
  exact hC.div_const _

/-- The factor 1/2 is the ratio of the exact arcsine mass π to
the normalization 2π. All constants are independent of b and w. -/
theorem szegoH_norm_le {w : ℂ} (hw : w ∈ U) :
    ‖szegoH a b χ χ' g w‖ ≤ max B (2*G/η)*(L+1)/2 := by
  let C := max B (2*G/η)
  have hC : 0 ≤ C := (div_nonneg (mul_nonneg (by norm_num) D.value_nonneg) D.radius_pos.le).trans (le_max_right _ _)
  let F := szegoRegularizedDensity a b χ χ' g w
  have hF : IntervalIntegrable F volume (-b) b := D.regularizedDensity_intervalIntegrable hw
  have hA := (arcsineWeight_integrable D.graph.height_pos).const_mul (C*(L+1))
  have hi : ‖∫ y in (-b)..b, F y‖ ≤ (C*(L+1))*Real.pi :=
    calc
      _ ≤ ∫ y in (-b)..b, ‖F y‖ := intervalIntegral.norm_integral_le_integral_norm D.height_order
      _ ≤ ∫ y in (-b)..b, (C*(L+1))*arcsineWeight b y :=
        intervalIntegral.integral_mono_on_of_le_Ioo D.height_order hF.norm hA (by
          intro y hy
          calc
            _ ≤ C*‖curvedCauchyNumerator a b χ χ' y‖ := D.regularizedDensity_bound hw hy
            _ ≤ C*((L+1)*arcsineWeight b y) := mul_le_mul_of_nonneg_left
              (curvedCauchyNumerator_arcsine_bound D.graph.height_pos hy
                (D.graph.graph_value y hy).1 (D.graph.graph_deriv_bound y hy)) hC
            _ = _ := by ring)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,arcsineWeight_intervalIntegral D.graph.height_pos]
  have hc : ‖(2:ℂ)*(Real.pi:ℂ)*I‖ = 2*Real.pi := by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  rw [szegoH,norm_div,hc,div_le_iff₀ (by positivity : 0 < 2*Real.pi)]
  convert hi using 1
  dsimp [C]
  ring

/-- The exponent splitting is an algebraic use of the already
proved global Cauchy identity; no new contour calculation. -/
theorem szegoExponent_eq {w : ℂ} (hw : w ∈ U) (hoff : w ∉ curvedCut b χ) :
    szegoExponent a b χ χ' g w =
      g w/2 + curvedRoot a b χ w*szegoH a b χ χ' g w := by
  let S (y : ℝ) := cartPoint (χ y) y
  let P := curvedPlusDensity a b χ χ' w
  let F := szegoRegularizedDensity a b χ χ' g w
  let T := curvedRoot a b χ w
  let c : ℂ := 2*(Real.pi:ℂ)*I
  have hP : IntervalIntegrable P volume (-b) b :=
    (curvedCauchyIntegral_hasDerivAt D.graph.height_pos D.graph.graph_cont
      (fun y hy => (D.graph.graph_value y hy).1)
      D.graph.graph_deriv_cont D.graph.graph_deriv_bound hoff).1
  have hF : IntervalIntegrable F volume (-b) b := D.regularizedDensity_intervalIntegrable hw
  have hsum : (∫ y in (-b)..b, g (S y)*P y) =
      g w*(∫ y in (-b)..b, P y)+(∫ y in (-b)..b, F y) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hP.const_mul (g w)) hF]
    apply intervalIntegral.integral_congr_Ioo_of_le D.height_order
    intro y hy
    have hne : S y ≠ w := fun he => hoff (he ▸ arc_mem_cut ⟨hy.1.le,hy.2.le⟩)
    have hds : dslope g (S y) w = (g (S y)-g w)/(S y-w) := by
      rw [local_dslope_symm g (S y) w,dslope_of_ne g hne,slope_def_field]
    dsimp [P,F,szegoRegularizedDensity,curvedPlusDensity,curvedCauchyNumerator]
    rw [hds]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hI : ((∫ y in (-b)..b, P y)/c) = (2*T)⁻¹ :=
    curvedCauchyIntegral_eq_curvedRoot_inv D.graph.height_pos D.graph.graph_value
      D.graph.graph_deriv D.graph.graph_deriv_cont D.graph.graph_cont D.graph.graph_deriv_bound
      D.graph.left_end D.graph.right_end hoff
  have hB := arc_mem_cut (χ := χ) (show -b ∈ Icc (-b) b from ⟨le_rfl,D.height_order⟩)
  rw [D.graph.left_end] at hB
  have hT : T ≠ 0 := curvedRoot_ne_zero (fun e => hoff (e.symm ▸ hB))
  change T*((∫ y in (-b)..b, g (S y)*P y)/c) = _
  rw [hsum,add_div]
  unfold szegoH
  change T*(g w*(∫ y in (-b)..b, P y)/c+(∫ y in (-b)..b, F y)/c) =
    g w/2+T*((∫ y in (-b)..b, F y)/c)
  rw [mul_div_assoc,hI]
  field_simp [hT]

/-- Quantitative bound for the actual chosen Szegő exponent, not an
assertion about the principal log of its exponential. For the physical
Mellin log a useful guard is Re z ≥ a/2, with a fixed source radius
η ≤ δ/2 once ‖s‖ ≥ δ > 0 uniformly on K is verified. In that case
each guarded source ball has ‖z‖ ≥ δ/2. The separate radius-ρ disks used
to estimate the Mellin-log derivative must satisfy the scaled
clearance d(a/2−ρ) ≥ L₀; inclusion of the actual target tube in the
guard, bounded target values, and all these uniform geometric inputs
are obligations of the physical substitution, not consequences here. -/
theorem szegoExponent_norm_le {w : ℂ} (hw : w ∈ U) (hoff : w ∉ curvedCut b χ) :
    ‖szegoExponent a b χ χ' g w‖ ≤
      G/2+‖curvedRoot a b χ w‖*(max B (2*G/η)*(L+1)/2) := by
  rw [D.szegoExponent_eq hw hoff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  exact add_le_add (div_le_div_of_nonneg_right (D.value_bound w hw) (by norm_num))
    (mul_le_mul_of_nonneg_left (D.szegoH_norm_le hw) (norm_nonneg _))

end SzegoLocalTubeData
end
end Nuttall.DeficitI.SzegoLocalTubeBound
