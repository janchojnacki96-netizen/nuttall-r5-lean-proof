import Nuttall.DeficitIOuterPhysicalPrefactor
import Nuttall.DeficitIPhysicalVerticalJumpBound
import Mathlib.Topology.Metrizable.Basic

/-! The outer model on the two exterior vertical rays. The growing
coarse Szegő upper bound is absorbed in true q ε jump damping. -/
namespace Nuttall.DeficitI.PhysicalVerticalOuterBound

open Complex Set Metric MeasureTheory Filter
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedCauchyDeformation
open Nuttall.DeficitI.CurvedCauchyAnalytic
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.OuterPhysicalPrefactor
open Nuttall.DeficitI.PhysicalVerticalJumpBound
open Nuttall.DeficitI.OuterLog
open scoped Matrix Matrix.Norms.Operator Interval ENNReal Topology

noncomputable section

set_option maxHeartbeats 650000

/-- The gap to every cut source is at least the outward height t,
on either vertical arm. The graph's horizontal location is irrelevant. -/
theorem exterior_vertical_gap {a b σ t x y : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hy : y ∈ Icc (-b) b) :
    t ≤ ‖cartPoint x y-exteriorPhaseRayPoint a b σ t‖ := by
  let v := cartPoint x y-exteriorPhaseRayPoint a b σ t
  have H := Complex.abs_im_le_norm v
  have Hv : v.im = y-σ*(b+t) := by
    simp [v,exteriorPhaseRayPoint,Complex.mul_im,cartPoint_im]
  rw [Hv] at H
  rcases hσ with hr | hr
  · rw [hr,one_mul] at H
    exact (show t ≤ -(y-(b+t)) by linarith only [hy.2]).trans
      ((show -(y-(b+t)) ≤ |y-(b+t)| by simpa only [abs_neg] using le_abs_self (-(y-(b+t)))).trans H)
  · rw [hr,neg_one_mul] at H
    exact (show t ≤ y-(-(b+t)) by linarith only [hy.1]).trans
      ((le_abs_self _).trans H)

theorem exterior_vertical_notMem_cut {a b σ t : ℝ} {χ : ℝ → ℝ}
    (hσ : σ = 1 ∨ σ = -1) (ht : 0 < t) :
    exteriorPhaseRayPoint a b σ t ∉ curvedCut b χ := by
  intro H
  have Hy := H.1
  change (exteriorPhaseRayPoint a b σ t).im ∈ Icc (-b) b at Hy
  have Hi : (exteriorPhaseRayPoint a b σ t).im = σ*(b+t) := by
    simp [exteriorPhaseRayPoint,Complex.mul_im]
  rw [Hi] at Hy
  rcases hσ with hs | hs
  · rw [hs,one_mul] at Hy
    linarith only [Hy.2,ht]
  · rw [hs,neg_one_mul] at Hy
    linarith only [Hy.1,ht]

private theorem ray_tip_distances {a b σ t : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hb : 0 ≤ b) (ht : 0 ≤ t) :
    let w := exteriorPhaseRayPoint a b σ t
    (‖w-cartPoint a b‖ = t ∧ ‖w-cartPoint a (-b)‖ = t+2*b) ∨
    (‖w-cartPoint a (-b)‖ = t ∧ ‖w-cartPoint a b‖ = t+2*b) := by
  intro w
  have E₀ : exteriorPhaseRayPoint a b σ 0 = cartPoint a (σ*b) := by
    simp [exteriorPhaseRayPoint,cartPoint,mul_comm]
  have E₁ : exteriorPhaseRayPoint a b σ (-2*b) = cartPoint a (-σ*b) := by
    unfold exteriorPhaseRayPoint cartPoint
    push_cast
    ring_nf
  have h₀ := exteriorPhaseRayPoint_dist_between (t:=t) (s:=0) (a:=a) (b:=b) hσ
  have h₁ := exteriorPhaseRayPoint_dist_between (t:=t) (s:=-2*b) (a:=a) (b:=b) hσ
  rw [E₀,dist_eq_norm,sub_zero,abs_of_nonneg ht] at h₀
  rw [E₁,dist_eq_norm,show t-(-2*b)=t+2*b by ring_nf,abs_of_nonneg (by positivity)] at h₁
  rcases hσ with hs | hs
  · left
    simpa [hs,w] using And.intro h₀ h₁
  · right
    simpa [hs,w] using And.intro h₀ h₁

/-- A common real upper scale for |T|/t and the square of the gamma
envelope. Unlike the near-cut scale, this is valid all the way to ∞. -/
def verticalOuterRootScale (B ρ : ℝ) : ℝ := Real.sqrt (1+2*B)/Real.sqrt ρ

theorem verticalOuterRootScale_pos {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ) :
    0 < verticalOuterRootScale B ρ := by
  unfold verticalOuterRootScale
  positivity

private theorem scale_ratio_bounds {b B t ρ : ℝ}
    (hb : 0 ≤ b) (hB : b ≤ B) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (ht : ρ ≤ t) :
    (t+2*b)/t ≤ (verticalOuterRootScale B ρ)^2 ∧
      t/(t+2*b) ≤ (verticalOuterRootScale B ρ)^2 := by
  have ht₀ := hρ.trans_le ht
  have hB₀ := hb.trans hB
  have hscale : verticalOuterRootScale B ρ ^ 2 = (1+2*B)/ρ := by
    unfold verticalOuterRootScale
    rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hρ.le]
  have h₁ : 1 ≤ (1+2*B)/ρ := (le_div_iff₀ hρ).mpr (by linarith)
  rw [hscale]
  constructor
  · calc
      _ = 1+2*b/t := by field_simp [ht₀.ne']
      _ ≤ (1+2*B)/ρ := by
        have K := (div_le_div_of_nonneg_right (by linarith only [hB] : 2*b ≤ 2*B) ht₀.le).trans
          (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*B) hρ ht)
        have hK : 1 ≤ (1:ℝ)/ρ := (le_div_iff₀ hρ).mpr (by linarith only [hρ₁])
        rw [add_div]
        exact add_le_add hK K
  · exact ((div_le_one (by positivity : 0 < t+2*b)).mpr (by linarith)).trans h₁

theorem curvedRoot_norm_le_on_vertical {a b B σ t ρ : ℝ} {χ : ℝ → ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hb : 0 ≤ b) (hB : b ≤ B) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (ht : ρ ≤ t) :
    ‖curvedRoot a b χ (exteriorPhaseRayPoint a b σ t)‖ ≤ t*verticalOuterRootScale B ρ := by
  let w := exteriorPhaseRayPoint a b σ t
  have ht₀ := hρ.trans_le ht
  have hd := ray_tip_distances (a:=a) hσ hb ht₀.le
  change (‖w-cartPoint a b‖ = t ∧ ‖w-cartPoint a (-b)‖ = t+2*b) ∨ _ at hd
  have hA : w ≠ cartPoint a b := by
    rcases hd with H|H <;> apply sub_ne_zero.mp <;> apply norm_pos_iff.mp
    · rw [H.1]; exact ht₀
    · rw [H.2]; positivity
  have hB' : w ≠ cartPoint a (-b) := by
    rcases hd with H|H <;> apply sub_ne_zero.mp <;> apply norm_pos_iff.mp
    · rw [H.2]; positivity
    · rw [H.1]; exact ht₀
  have hs : ‖curvedRoot a b χ w‖^2 = t*(t+2*b) := by
    rw [curvedRoot_norm_sq hA hB']
    rcases hd with H|H
    · rw [H.1,H.2]
    · rw [H.1,H.2,mul_comm]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity [verticalOuterRootScale_pos (hb.trans hB) hρ])).mp
  have H' : t*(t+2*b)=t^2*((t+2*b)/t) := by field_simp [ht₀.ne']
  rw [hs,mul_pow,H']
  exact mul_le_mul_of_nonneg_left (scale_ratio_bounds hb hB hρ hρ₁ ht).1 (sq_nonneg _)

theorem curvedGamma_bounds_on_vertical {a b B σ t ρ : ℝ} {χ : ℝ → ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hb : 0 ≤ b) (hB : b ≤ B) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (ht : ρ ≤ t) :
    let γ := curvedGamma a b χ (exteriorPhaseRayPoint a b σ t)
    ‖γ‖ ≤ Real.sqrt (verticalOuterRootScale B ρ) ∧
      ‖γ⁻¹‖ ≤ Real.sqrt (verticalOuterRootScale B ρ) := by
  intro γ
  let w := exteriorPhaseRayPoint a b σ t
  have ht₀ := hρ.trans_le ht
  have hd := ray_tip_distances (a:=a) hσ hb ht₀.le
  change (‖w-cartPoint a b‖ = t ∧ ‖w-cartPoint a (-b)‖ = t+2*b) ∨ _ at hd
  have hA : w ≠ cartPoint a b := by
    rcases hd with H|H <;> apply sub_ne_zero.mp <;> apply norm_pos_iff.mp
    · rw [H.1]; exact ht₀
    · rw [H.2]; positivity
  have hB' : w ≠ cartPoint a (-b) := by
    rcases hd with H|H <;> apply sub_ne_zero.mp <;> apply norm_pos_iff.mp
    · rw [H.2]; positivity
    · rw [H.1]; exact ht₀
  have hpow : γ^4 = (w-cartPoint a b)/(w-cartPoint a (-b)) := curvedGamma_fourth hA hB'
  have H := scale_ratio_bounds hb hB hρ hρ₁ ht
  have hr := (verticalOuterRootScale_pos (hb.trans hB) hρ).le
  have root (z : ℂ) (hz : ‖z‖^4 ≤ verticalOuterRootScale B ρ ^ 2) :
      ‖z‖ ≤ Real.sqrt (verticalOuterRootScale B ρ) := by
    apply le_of_not_gt
    intro ht'
    have hlt := pow_lt_pow_left₀ ht' (Real.sqrt_nonneg _) (by norm_num : 4 ≠ 0)
    rw [show (Real.sqrt (verticalOuterRootScale B ρ))^4 =
      ((Real.sqrt (verticalOuterRootScale B ρ))^2)^2 by ring_nf,Real.sq_sqrt hr] at hlt
    exact (not_lt_of_ge hz) hlt
  constructor
  · apply root
    rw [← norm_pow,hpow,norm_div]
    rcases hd with H'|H'
    · rw [H'.1,H'.2]; exact H.2
    · rw [H'.1,H'.2]; exact H.1
  · apply root
    rw [← norm_pow,inv_pow,hpow,inv_div,norm_div]
    rcases hd with H'|H'
    · rw [H'.1,H'.2]; exact H.1
    · rw [H'.1,H'.2]; exact H.2

private theorem verticalSource_mem_cut {b : ℝ} {χ : ℝ → ℝ} {y : ℝ} (hy : y ∈ Icc (-b) b) :
    cartPoint (χ y) y ∈ curvedCut b χ := by
  change (cartPoint (χ y) y).im ∈ Icc (-b) b ∧
    (cartPoint (χ y) y).re = χ (cartPoint (χ y) y).im
  rw [cartPoint_im,cartPoint_re]
  exact ⟨hy,rfl⟩

private theorem szegoExponent_eq_weighted_kernel
    {a b : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {w : ℂ} (hb : -b ≤ b) :
    szegoExponent a b χ χ' g w =
      curvedRoot a b χ w*((∫ y in Ioo (-b) b,
        szegoWeightedNumerator a b χ χ' g y/(cartPoint (χ y) y-w))/(2*(Real.pi:ℂ)*I)) := by
  have H : (fun y => g (cartPoint (χ y) y)*curvedPlusDensity a b χ χ' w y) =
      fun y => szegoWeightedNumerator a b χ χ' g y/(cartPoint (χ y) y-w) := by
    funext y
    simp only [szegoWeightedNumerator,curvedPlusDensity,curvedCauchyNumerator,
      mul_inv_rev,div_eq_mul_inv]
    ring_nf
  unfold szegoExponent
  rw [intervalIntegral.integral_of_le hb,integral_Ioc_eq_integral_Ioo,H]

/-- A coarse but sufficient bound using only the source values of g.
It grows as exp(O(ρ⁻¹/²)) after exponentiation. In particular this
does not extend the B42 tube to the exterior arms. -/
theorem szegoExponent_norm_le_on_vertical
    {a b Xr L η B G R ρ σ t : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {U V W : Set ℂ}
    (D : SzegoLocalTubeData a b Xr L η B G χ χ' g U V W)
    (hL : 0 ≤ L) (hσ : σ = 1 ∨ σ = -1) (hB : b ≤ R)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (ht : ρ ≤ t) :
    ‖szegoExponent a b χ χ' g (exteriorPhaseRayPoint a b σ t)‖ ≤
      szegoInfinityExponentCap G L * verticalOuterRootScale R ρ := by
  let w := exteriorPhaseRayPoint a b σ t
  let f (y : ℝ) := szegoWeightedNumerator a b χ χ' g y/(cartPoint (χ y) y-w)
  let C := G*(L+1)/t
  have ht₀ := hρ.trans_le ht
  have hb₀ : 0 ≤ b := D.graph.height_pos.le
  have hb : -b ≤ b := by linarith
  have hC : IntegrableOn (fun y => C*arcsineWeight b y) (Ioo (-b) b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb (by finiteness) (by finiteness)).mp
      ((arcsineWeight_integrable D.graph.height_pos).const_mul C)
  have hCap : ∀ᵐ y ∂volume.restrict (Ioo (-b) b), ‖f y‖ ≤ C*arcsineWeight b y := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
    have hg := D.value_bound _ (D.cut_subset (verticalSource_mem_cut ⟨hy.1.le,hy.2.le⟩))
    have hN := curvedCauchyNumerator_arcsine_bound D.graph.height_pos hy
      (D.graph.graph_value y hy).1 (D.graph.graph_deriv_bound y hy)
    have hgap := exterior_vertical_gap (a:=a) (σ:=σ) (t:=t) (x:=χ y) hσ ⟨hy.1.le,hy.2.le⟩
    rw [show ‖f y‖ = ‖szegoWeightedNumerator a b χ χ' g y‖/‖cartPoint (χ y) y-w‖ from norm_div _ _]
    calc
      _ ≤ ‖szegoWeightedNumerator a b χ χ' g y‖/t :=
        div_le_div_of_nonneg_left (norm_nonneg _) ht₀ hgap
      _ ≤ (G*((L+1)*arcsineWeight b y))/t := by
        apply div_le_div_of_nonneg_right _ ht₀.le
        rw [szegoWeightedNumerator,norm_mul]
        exact mul_le_mul hg hN (norm_nonneg _) D.value_nonneg
      _ = _ := by unfold C; ring_nf
  have hmass : (∫ y in Ioo (-b) b, arcsineWeight b y) = Real.pi := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hb]
    exact arcsineWeight_intervalIntegral D.graph.height_pos
  have hI : ‖∫ y in Ioo (-b) b, f y‖ ≤ C*Real.pi := by
    exact (norm_integral_le_of_norm_le hC hCap).trans_eq (by rw [integral_const_mul,hmass])
  have hconst : ‖(2:ℂ)*(Real.pi:ℂ)*I‖ = 2*Real.pi := by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have hT := curvedRoot_norm_le_on_vertical (a:=a) (χ:=χ) hσ hb₀ hB hρ hρ₁ ht
  rw [szegoExponent_eq_weighted_kernel hb,norm_mul,norm_div,hconst]
  change ‖curvedRoot a b χ w‖*(‖∫ y in Ioo (-b) b, f y‖/(2*Real.pi)) ≤ _
  calc
    _ ≤ (t*verticalOuterRootScale R ρ)*(C*Real.pi/(2*Real.pi)) :=
      mul_le_mul hT (div_le_div_of_nonneg_right hI (by positivity)) (by positivity)
        (mul_nonneg ht₀.le (verticalOuterRootScale_pos (hb₀.trans hB) hρ).le)
    _ = _ := by
      unfold C szegoInfinityExponentCap
      field_simp [ht₀.ne',Real.pi_pos.ne']

/-- Continuity of the exact scalar along the actual ray from the
original weighted integral. The simple cutoff ρ gives an integrable
dominating function, so no additional contour holomorphy is needed. -/
theorem szegoFunction_continuousOn_vertical
    {a b Xr L η B G ρ σ : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {U V W : Set ℂ}
    (D : SzegoLocalTubeData a b Xr L η B G χ χ' g U V W)
    (hσ : σ = 1 ∨ σ = -1) (hρ : 0 < ρ) :
    ContinuousOn (fun t => szegoFunction a b χ χ' g (exteriorPhaseRayPoint a b σ t)) (Ioi ρ) := by
  let S (y : ℝ) := cartPoint (χ y) y
  let w := exteriorPhaseRayPoint a b σ
  let F (t y : ℝ) := szegoWeightedNumerator a b χ χ' g y/(S y-w t)
  let μ : Measure ℝ := volume.restrict (Ioo (-b) b)
  have hb : -b ≤ b := by linarith only [D.graph.height_pos]
  have hWi : Integrable (szegoWeightedNumerator a b χ χ' g) μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb (by finiteness) (by finiteness)).mp
      (szegoExponentInfinity_bound_of_local_data D).1
  have hS : ContinuousOn S (Ioo (-b) b) := by
    unfold S cartPoint
    exact (Complex.continuous_ofReal.comp_continuousOn (D.graph.graph_cont.mono Ioo_subset_Icc_self)).add
      (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
  have hw : Continuous w := by unfold w exteriorPhaseRayPoint; fun_prop
  have gap {y t : ℝ} (hy : y ∈ Ioo (-b) b) (ht : t ∈ Ioi ρ) :
      ρ ≤ ‖S y-w t‖ :=
    (mem_Ioi.mp ht).le.trans (exterior_vertical_gap hσ ⟨hy.1.le,hy.2.le⟩)
  have ne {y t : ℝ} (hy : y ∈ Ioo (-b) b) (ht : t ∈ Ioi ρ) : S y-w t ≠ 0 :=
    norm_ne_zero_iff.mp (hρ.trans_le (gap hy ht)).ne'
  have hC : ContinuousOn (fun t => ∫ y, F t y ∂μ) (Ioi ρ) := by
    intro t ht
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun y => ‖szegoWeightedNumerator a b χ χ' g y‖/ρ)
    · filter_upwards [self_mem_nhdsWithin (a := t) (s := Ioi ρ)] with v hv
      have hInv : ContinuousOn (fun y => (S y-w v)⁻¹) (Ioo (-b) b) :=
        (hS.sub continuousOn_const).inv₀ (fun _ hy => ne hy hv)
      simpa only [F,div_eq_mul_inv,Pi.mul_def] using
        hWi.aestronglyMeasurable.mul (hInv.aestronglyMeasurable measurableSet_Ioo)
    · filter_upwards [self_mem_nhdsWithin (a := t) (s := Ioi ρ)] with v hv
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
      rw [show ‖F v y‖ = ‖szegoWeightedNumerator a b χ χ' g y‖/‖S y-w v‖ from norm_div _ _]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hρ (gap hy hv)
    · exact hWi.norm.div_const ρ
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a := -b) (b := b))] with y hy
      have H : ContinuousAt (fun v => S y-w v) t :=
        (continuous_const.sub hw).continuousAt
      have Hv : ContinuousAt (fun v => F v y) t :=
        continuousAt_const.div H (ne hy ht)
      exact Hv.continuousWithinAt
  have hT : ContinuousOn (fun t => curvedRoot a b χ (w t)) (Ioi ρ) := by
    apply (curvedRoot_holomorphic D.graph.height_pos D.graph.graph_cont D.graph.left_end
        D.graph.right_end (fun y hy => (D.graph.graph_value y hy).1)).continuousOn.comp hw.continuousOn
    intro t ht
    exact exterior_vertical_notMem_cut hσ (hρ.trans (mem_Ioi.mp ht))
  have he : (fun t => szegoFunction a b χ χ' g (w t)) =
      (fun t => Complex.exp (curvedRoot a b χ (w t)*((∫ y, F t y ∂μ)/(2*(Real.pi:ℂ)*I)))) := by
    funext t
    rw [szegoFunction,szegoExponent_eq_weighted_kernel hb]
  rw [he]
  exact Complex.continuous_exp.comp_continuousOn (hT.mul (hC.div_const _))

theorem szegoFunction_bounds_on_vertical
    {a b Xr L η B G R ρ σ t : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {U V W : Set ℂ}
    (D : SzegoLocalTubeData a b Xr L η B G χ χ' g U V W)
    (hL : 0 ≤ L) (hσ : σ = 1 ∨ σ = -1) (hB : b ≤ R)
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (ht : ρ ≤ t) :
    let d := szegoFunction a b χ χ' g (exteriorPhaseRayPoint a b σ t)
    let M := Real.exp (szegoInfinityExponentCap G L*verticalOuterRootScale R ρ)
    ‖d‖ ≤ M ∧ ‖d⁻¹‖ ≤ M :=
  norm_exp_and_inverse_le (szegoExponent_norm_le_on_vertical D hL hσ hB hρ hρ₁ ht)

def verticalOuterModel (a b σ : ℝ) (χ χ' : ℝ → ℝ) (g : ℂ → ℂ) (t : ℝ) : Mat2 :=
  let w := exteriorPhaseRayPoint a b σ t
  outerModel (szegoInfinity a b χ χ' g) (curvedGamma a b χ w) (szegoFunction a b χ χ' g w)

def verticalOuterModelInv (a b σ : ℝ) (χ χ' : ℝ → ℝ) (g : ℂ → ℂ) (t : ℝ) : Mat2 :=
  let w := exteriorPhaseRayPoint a b σ t
  outerModelInv (szegoInfinity a b χ χ' g) (curvedGamma a b χ w) (szegoFunction a b χ χ' g w)

theorem verticalOuterModel_right_inverse (a b σ : ℝ) (χ χ' : ℝ → ℝ) (g : ℂ → ℂ) (t : ℝ) :
    verticalOuterModel a b σ χ χ' g t * verticalOuterModelInv a b σ χ χ' g t = 1 :=
  (outerModel_inverse _ _ _ (szegoInfinity_ne_zero a b χ χ' g)
    (curvedGamma_ne_zero a b χ (exteriorPhaseRayPoint a b σ t))
    (Complex.exp_ne_zero _)).1

def verticalOuterNormProductCap (I B ρ : ℝ) : ℝ :=
  4*(Real.exp I)^2*(Real.exp (I*verticalOuterRootScale B ρ))^2*Real.sqrt (1+2*B)

theorem verticalOuterNormProductCap_nonneg (I B ρ : ℝ) :
    0 ≤ verticalOuterNormProductCap I B ρ := by
  unfold verticalOuterNormProductCap
  positivity

theorem verticalOuterModel_norm_product_le
    {a b Xr L η B G R ρ σ t : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {U V W : Set ℂ}
    (D : SzegoLocalTubeData a b Xr L η B G χ χ' g U V W)
    (hL : 0 ≤ L) (hσ : σ = 1 ∨ σ = -1) (hB : b ≤ R) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (ht : ρ ≤ t) :
    ‖verticalOuterModel a b σ χ χ' g t‖*‖verticalOuterModelInv a b σ χ χ' g t‖ ≤
      verticalOuterNormProductCap (szegoInfinityExponentCap G L) R ρ/Real.sqrt ρ := by
  let I := szegoInfinityExponentCap G L
  let S := verticalOuterRootScale R ρ
  obtain ⟨hi,hii⟩ := szegoInfinity_norm_and_inv_norm_le_of_local_data D
  obtain ⟨hd,hdi⟩ := szegoFunction_bounds_on_vertical D hL hσ hB hρ hρ₁ ht
  obtain ⟨hg,hgi⟩ := curvedGamma_bounds_on_vertical (a:=a) (χ:=χ) hσ D.graph.height_pos.le hB hρ hρ₁ ht
  obtain ⟨hN,hNi⟩ := outerModel_norms_le hi hii hd hdi hg hgi
  let M := 2*Real.exp I*Real.exp (I*S)*Real.sqrt S
  have H : ‖verticalOuterModel a b σ χ χ' g t‖*
      ‖verticalOuterModelInv a b σ χ χ' g t‖ ≤ M*M :=
    mul_le_mul hN hNi (norm_nonneg _) (by unfold M; positivity)
  refine H.trans_eq ?_
  have hS : 0 ≤ S := (verticalOuterRootScale_pos (D.graph.height_pos.le.trans hB) hρ).le
  calc
    M*M = 4*(Real.exp I)^2*(Real.exp (I*S))^2*(Real.sqrt S)^2 := by unfold M; ring_nf
    _ = _ := by
      rw [Real.sq_sqrt hS]
      unfold S verticalOuterNormProductCap I verticalOuterRootScale
      ring_nf

/-- This constant no longer depends on the shrinking radius. -/
def verticalOuterUniformConstant (I B a b : ℝ) : ℝ :=
  6*Real.exp 2*(4*(Real.exp I)^2*Real.sqrt (1+2*B))*(4*(1+a+b)^2)

/-- The polynomially growing exponent from the crude Szegő estimate
costs only another fixed fraction of real damping. The parameter k is
the same c(q ε) as in B44, not q by itself. -/
theorem verticalOuterDamping_absorb {I B a b ρ k : ℝ}
    (_hB : 0 ≤ B) (hρ : 0 < ρ) (hlarge : 8*I*Real.sqrt (1+2*B) ≤ k*ρ^2) :
    verticalDampingEnvelope k ρ (physicalVerticalPolynomialCap (verticalOuterNormProductCap I B ρ) a b ρ) ≤
      (verticalOuterUniformConstant I B a b/Real.sqrt ρ)*Real.exp (-k*ρ^(3/2:ℝ)/4) := by
  let S := verticalOuterRootScale B ρ
  have hroot := Real.sqrt_pos.mpr hρ
  have he : 2*I*S ≤ k*ρ^(3/2:ℝ)/4 := by
    apply (mul_le_mul_iff_left₀ hroot).mp
    calc
      _ = 2*I*Real.sqrt (1+2*B) := by unfold S verticalOuterRootScale; field_simp
      _ ≤ k*ρ^2/4 := by linarith only [hlarge]
      _ = _ := by
        have H : ρ^(3/2:ℝ)*Real.sqrt ρ = ρ^2 := by
          rw [Real.sqrt_eq_rpow,← Real.rpow_add hρ]
          norm_num
        rw [show k*ρ^(3/2:ℝ)/4*Real.sqrt ρ = k*(ρ^(3/2:ℝ)*Real.sqrt ρ)/4 by ring_nf,H]
  have hC : 0 ≤ verticalOuterUniformConstant I B a b/Real.sqrt ρ := by
    unfold verticalOuterUniformConstant
    positivity
  calc
    _ = (verticalOuterUniformConstant I B a b/Real.sqrt ρ)*
        Real.exp (2*I*S-k*ρ^(3/2:ℝ)/2) := by
      rw [sub_eq_add_neg,Real.exp_add,show Real.exp (2*I*S)=(Real.exp (I*S))^2 by
        rw [pow_two,← Real.exp_add]
        congr 1
        ring_nf]
      unfold verticalDampingEnvelope physicalVerticalPolynomialCap verticalOuterNormProductCap
        verticalOuterUniformConstant S
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [he])) hC

private theorem vertical_matrix_continuousOn {A : ℝ → Mat2} {S : Set ℝ}
    (h : ∀ i j, ContinuousOn (fun t => A t i j) S) : ContinuousOn A S := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_matrix
  intro i j
  exact continuousOn_iff_continuous_domRestrict.mp (h i j)

private theorem vertical_gauges_continuousOn {f : ℝ → ℂ} {S : Set ℝ}
    (hf : ContinuousOn f S) (hn : ∀ t ∈ S, f t ≠ 0) :
    ContinuousOn (fun t => JumpAlgebra.gauge (f t)) S ∧
    ContinuousOn (fun t => gaugeInv (f t)) S := by
  have hi := hf.inv₀ hn
  constructor
  · apply vertical_matrix_continuousOn
    intro i j
    fin_cases i <;> fin_cases j <;> simp [JumpAlgebra.gauge]
    all_goals first | exact hf | exact hi | exact continuousOn_const
  · apply vertical_matrix_continuousOn
    intro i j
    fin_cases i <;> fin_cases j <;> simp [gaugeInv]
    all_goals first | exact hf | exact hi | exact continuousOn_const

theorem verticalOuterModels_continuousOn
    {a b Xr L η B G ρ σ : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {U V W : Set ℂ}
    (D : SzegoLocalTubeData a b Xr L η B G χ χ' g U V W)
    (hσ : σ = 1 ∨ σ = -1) (hρ : 0 < ρ) :
    ContinuousOn (verticalOuterModel a b σ χ χ' g) (Ioi ρ) ∧
    ContinuousOn (verticalOuterModelInv a b σ χ χ' g) (Ioi ρ) := by
  let w := exteriorPhaseRayPoint a b σ
  let γ (t : ℝ) := curvedGamma a b χ (w t)
  let d (t : ℝ) := szegoFunction a b χ χ' g (w t)
  let S := Ioi ρ
  have hd : ContinuousOn d S := szegoFunction_continuousOn_vertical D hσ hρ
  have hd0 : ∀ t ∈ S, d t ≠ 0 := fun _ _ => Complex.exp_ne_zero _
  have hw : Continuous w := by unfold w exteriorPhaseRayPoint; fun_prop
  have hγ : ContinuousOn γ S := by
    intro t ht
    have H := curvedGamma_global_diff (w:=w t) D.graph.height_pos D.graph.graph_cont D.graph.left_end
      D.graph.right_end (fun y hy => (D.graph.graph_value y hy).1)
      (exterior_vertical_notMem_cut (a:=a) (b:=b) (χ:=χ) hσ (hρ.trans (mem_Ioi.mp ht)))
    exact (H.continuousAt.comp hw.continuousAt).continuousWithinAt
  have hγ0 : ∀ t ∈ S, γ t ≠ 0 := fun t _ => curvedGamma_ne_zero a b χ (w t)
  have hγinv : ContinuousOn (fun t => (γ t)⁻¹) S := hγ.inv₀ hγ0
  have H (z : ℝ → ℂ) (hz : ContinuousOn z S) (hn : ∀ t ∈ S, z t ≠ 0) :
      ContinuousOn (fun t => outer0 (z t)) S :=
    (continuousOn_const.mul (vertical_gauges_continuousOn hz hn).2).mul continuousOn_const
  obtain ⟨hg,hgi⟩ := vertical_gauges_continuousOn hd hd0
  exact ⟨(continuousOn_const.mul (H γ hγ hγ0)).mul hg,
    (hgi.mul (H (fun t => (γ t)⁻¹) hγinv (fun t ht => inv_ne_zero (hγ0 t ht)))).mul continuousOn_const⟩

theorem actualVerticalDelta_aestronglyMeasurable
    {a b u h R lam ε σ d q ρ Xr L η B G : ℝ}
    {χ χ' : ℝ → ℝ} {U V W : Set ℂ}
    (D : SzegoLocalTubeData a b Xr L η B G χ χ' (weightLog d) U V W)
    (hu : 0 < u) (hσ : σ = 1 ∨ σ = -1) (hρ : 0 < ρ) (hd : 0 < d) (hda : 128 ≤ d*a) :
    AEStronglyMeasurable
      (physicalVerticalDelta (verticalOuterModel a b σ χ χ' (weightLog d))
        (verticalOuterModelInv a b σ χ χ' (weightLog d)) a b u h R lam ε σ d q)
      (volume.restrict (Ioi ρ)) := by
  let w := exteriorPhaseRayPoint a b σ
  let φ := exteriorPhysicalPhase a b u h R lam ε σ
  let S := Ioi ρ
  have hw : Continuous w := by unfold w exteriorPhaseRayPoint; fun_prop
  have hg : ContinuousOn (fun t => weightLog d (w t)) S := by
    intro t _
    have hr : (w t).re = a := by simp [w,exteriorPhaseRayPoint,Complex.mul_re]
    exact ((weightLog_hasDerivAt hd (hr.symm ▸ hda)).continuousAt.comp
      hw.continuousAt).continuousWithinAt
  have hφ : ContinuousOn (fun t => φ (w t)) S := by
    intro t ht
    exact ((exteriorPhysicalPhase_continuousAt_ray hu D.graph.height_pos
      (hρ.le.trans (mem_Ioi.mp ht).le) hσ).comp hw.continuousAt).continuousWithinAt
  have hz : ContinuousOn (fun t => Complex.exp (weightLog d (w t))*Complex.exp ((q:ℂ)*φ (w t))) S :=
    (Complex.continuous_exp.comp_continuousOn hg).mul
      (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ))
  have hV : ContinuousOn
      (fun t => verticalNilpotent (Complex.exp (weightLog d (w t))*Complex.exp ((q:ℂ)*φ (w t)))) S := by
    apply vertical_matrix_continuousOn
    intro i j
    fin_cases i <;> fin_cases j <;> simp [verticalNilpotent]
    all_goals first | exact hz | exact continuousOn_const
  obtain ⟨hN,hNi⟩ := verticalOuterModels_continuousOn D hσ hρ
  letI : TopologicalSpace.PseudoMetrizableSpace Mat2 := by
    change TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℂ)
    infer_instance
  exact ((hN.mul hV).mul hNi).aestronglyMeasurable measurableSet_Ioi

/-- B44 on both actual model-conjugated arms, without an assumed
model norm or measurability on the rays. The only extra asymptotic
premise is the displayed absorption budget on k ρ². -/
theorem actualPhysicalVerticalOuterJump_Linfty_L2
    {a b u h R lam ε σ d q ρ u₀ U₀ b₀ B₀ Xr L η B G : ℝ}
    {χ χ' : ℝ → ℝ} {U V W : Set ℂ}
    (D : SzegoLocalTubeData a b Xr L η B G χ χ' (weightLog d) U V W) (hL : 0 ≤ L)
    (hu₀ : 0 < u₀) (hu : u₀ ≤ u) (hh : 0 ≤ h) (hR : 0 < R)
    (he : 0 ≤ ε) (ha₀ : 0 ≤ a) (hσ : σ = 1 ∨ σ = -1)
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hB : b ≤ B₀) (hU : u+h+a ≤ U₀)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h) (hs : R = u+h)
    (hl : lam = h*(2/R+ε))
    (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hq : 0 ≤ q) (hd : 0 < d) (hda : 128 ≤ d*a)
    (hk : 4 ≤ exteriorRayDecayCoeff u₀ U₀ b₀ B₀*(q*ε))
    (hlarge : 8*szegoInfinityExponentCap G L*Real.sqrt (1+2*B₀) ≤
      exteriorRayDecayCoeff u₀ U₀ b₀ B₀*(q*ε)*ρ^2) :
    let k := exteriorRayDecayCoeff u₀ U₀ b₀ B₀*(q*ε)
    let I := szegoInfinityExponentCap G L
    let A := (verticalOuterUniformConstant I B₀ a b/Real.sqrt ρ)*Real.exp (-k*ρ^(3/2:ℝ)/4)
    let j := physicalVerticalDelta (verticalOuterModel a b σ χ χ' (weightLog d))
      (verticalOuterModelInv a b σ χ χ' (weightLog d)) a b u h R lam ε σ d q
    (∀ t ∈ Ioi ρ, ‖j t‖ ≤ A*Real.exp (-t)) ∧
    MemLp j ∞ (volume.restrict (Ioi ρ)) ∧
    (∀ t ∈ Ioi ρ, ‖j t‖ ≤ A) ∧
    MemLp j 2 (volume.restrict (Ioi ρ)) ∧
    (∫ t in Ioi ρ, ‖j t‖^2) ≤ A^2/2 := by
  intro k I A j
  have hB₀ : 0 ≤ B₀ := hb₀.le.trans (hb.trans hB)
  have hN (t : ℝ) (ht : t ∈ Ioi ρ) :
      ‖verticalOuterModel a b σ χ χ' (weightLog d) t‖*
        ‖verticalOuterModelInv a b σ χ χ' (weightLog d) t‖ ≤
      verticalOuterNormProductCap I B₀ ρ/Real.sqrt ρ :=
    verticalOuterModel_norm_product_le D hL hσ hB hρ hρ₁ (mem_Ioi.mp ht).le
  have hΔ : AEStronglyMeasurable j (volume.restrict (Ioi ρ)) :=
    actualVerticalDelta_aestronglyMeasurable D (hu₀.trans_le hu) hσ hρ hd hda
  have H := (physicalVerticalDelta_Linfty_L2_of_model_caps hu₀ hu hh hR he ha₀ hσ hb₀ hb hB hU
    ha hb₂ hs hl hρ hρ₁ hq hd hda hk (verticalOuterNormProductCap_nonneg I B₀ ρ) hN hΔ).1
  have hA : 0 ≤ A := by unfold A verticalOuterUniformConstant; positivity
  have hpoint (t : ℝ) (ht : t ∈ Ioi ρ) : ‖j t‖ ≤ A*Real.exp (-t) :=
    (H t ht).trans (mul_le_mul_of_nonneg_right
      (verticalOuterDamping_absorb hB₀ hρ hlarge) (Real.exp_pos _).le)
  exact ⟨hpoint,vertical_exp_envelope_Linfty_L2 hA hρ.le hΔ hpoint⟩

/-- For ρ = (log q)⁻² and ε log q ≥ κ, one explicit threshold suffices
for both B44's k ≥ 4 and any fixed absorption budget θ. -/
theorem verticalOuter_absorption_budget_log_radius
    {q ε c κ θ : ℝ} (hq : 0 < q) (hl : 1 ≤ Real.log q) (hc : 0 < c) (hκ : 0 < κ)
    (he : κ ≤ ε*Real.log q) (hlarge : 720*max 4 θ/(c*κ) ≤ Real.log q) :
    let k := c*(q*ε)
    let ρ := 1/(Real.log q)^2
    4 ≤ k ∧ θ ≤ k*ρ^2 := by
  intro k ρ
  let ℓ := Real.log q
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hl
  have he' : κ/ℓ ≤ ε := (div_le_iff₀ hℓ).mpr he
  have H := Real.pow_div_factorial_le_exp ℓ hℓ.le 6
  norm_num at H
  rw [show Real.exp ℓ = q from Real.exp_log hq] at H
  have hqL : ℓ/720 ≤ q/ℓ^5 := by
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
    nlinarith only [H]
  have hT : max 4 θ ≤ (c*κ)*(ℓ/720) := by
    have H' := (div_le_iff₀ (mul_pos hc hκ)).mp hlarge
    nlinarith only [H']
  have hb : (c*κ)*(q/ℓ^5) ≤ k*ρ^2 := by
    calc
      _ = c*q*(κ/ℓ)*ρ^2 := by
        unfold ρ
        field_simp
        rfl
      _ ≤ c*q*ε*ρ^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he' (by positivity)) (sq_nonneg _)
      _ = _ := by unfold k; ring_nf
  have hbudget := hT.trans ((mul_le_mul_of_nonneg_left hqL (by positivity : 0 ≤ c*κ)).trans hb)
  have hk : 0 ≤ k := by
    have he₀ := (div_pos hκ hℓ).le.trans he'
    unfold k
    positivity
  have hρ₁ : ρ ≤ 1 := by
    change 1/ℓ^2 ≤ 1
    exact (div_le_one (by positivity)).mpr (by nlinarith only [hl,sq_nonneg (ℓ-1)])
  have hρ₂ : ρ^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by unfold ρ; positivity) hρ₁ 2
  exact ⟨(le_max_left (4:ℝ) θ).trans (hbudget.trans (mul_le_of_le_one_right hk hρ₂)),
    (le_max_right (4:ℝ) θ).trans hbudget⟩

end
end Nuttall.DeficitI.PhysicalVerticalOuterBound
