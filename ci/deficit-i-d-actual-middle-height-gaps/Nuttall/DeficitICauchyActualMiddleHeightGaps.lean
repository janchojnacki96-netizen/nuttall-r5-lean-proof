import Nuttall.DeficitICauchyCommonAxisFixedWidth
import Nuttall.DeficitICauchyConjugateUpperBanks
import Nuttall.DeficitICauchyCircleRayGeometry
import Nuttall.DeficitILensOpenedRemainderHeight

/-! Project the actual fixed-window joins onto physical height. The
whole middle profile, including both blends, is then separated from
the two physical circles and true infinite outward rays. -/

noncomputable section

open Complex Set
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap

namespace Nuttall.DeficitI

/-- The exact left endpoint of the lower fixed window and the exact
right endpoint of the upper one are both attained axis heights.
The genuine fixed projected height band applies between them. -/
theorem d8ActualFixedWindow_middle_heightBand
    {q : Scales} {A B : ℂ} {ZU ZL FU FU₁ FU₂ ZU₁ FL FL₁ FL₂ ZL₁ : ℂ → ℂ}
    {vU wU vL wL : ℝ → ℂ} {b TU TL mxU mxL BU BL : ℝ}
    (DU : Chart q A FU FU₁ FU₂ ZU ZU₁ 1) (DL : Chart q B FL FL₁ FL₂ ZL ZL₁ (-1))
    (RU : PhysicalInwardRayData (fun t => ZU (-(t : ℂ))) vU wU A 1 TU mxU q.my q.V BU)
    (RL : PhysicalInwardRayData (fun t => ZL (-(t : ℂ))) vL wL B (-1) TL mxL q.my q.V BL)
    (hA : A.im = b) (hB : B.im = -b) (hTU : q.t₁ < TU) (hTL : q.t₁ < TL) :
    let w := d8AxisFixedWidth q;
    let yL := (ZL (-(q.t₀ : ℂ))).im+w;
    let yUr := ((d8ConjugateChartFn ZU) (-(q.t₀ : ℂ))).im+w;
    Icc yL (-yUr) ⊆ Icc (-b+q.my*q.t₀) (b-q.my*q.t₀) := by
  intro w yL yUr
  have hw := d8AxisFixedWidth_admissible q
  have hw₀ : 0 < w := hw.1
  have HL := d8Chart_axisWidthGuard DL hw.1 hw.2
  have HU := d8Chart_axisWidthGuard (d8Chart_conjugate DU) hw.1 hw.2
  simp only [neg_neg,one_mul] at HL HU
  let rL := (ZL (-(q.t₀ : ℂ))).im+4*w
  let rU := ((d8ConjugateChartFn ZU) (-(q.t₀ : ℂ))).im+4*w
  have hrL : yL ≤ rL := by dsimp only [yL,rL]; linarith only [hw₀]
  have hrU : yUr ≤ rU := by dsimp only [yUr,rU]; linarith only [hw₀]
  have hL : yL ∈ axisHeights q ZL := HL.2.2.2.2.2 yL ⟨le_rfl,hrL⟩
  have hUr : yUr ∈ axisHeights q (d8ConjugateChartFn ZU) := HU.2.2.2.2.2 yUr ⟨le_rfl,hrU⟩
  rw [d8ConjChart_axisHeights] at hUr
  obtain ⟨u,hu,he⟩ := hUr
  have hu' : u = -yUr := by
    change -u = yUr at he
    linarith only [he]
  have hU : -yUr ∈ axisHeights q ZU := by simpa only [hu'] using hu
  exact actual_lens_axis_seams_height_band RU RL hA hB hTU hTL hL hU

/-- Quantitative geometry on the literal height graph. In particular
the continuous closed ray starts at the real circle attachment, and
the lower distance grows along the entire infinite ray. The central
abscissa and its blend formula do not enter this height argument. -/
theorem d8MiddleGraph_circle_ray_gaps
    {A B : ℂ} {b δ ρ y : ℝ} (G : ℝ → ℝ)
    (hA : A.im = b) (hB : B.im = -b)
    (hy : y ∈ Icc (-b+δ) (b-δ)) :
    let z := graphPoint G y;
    (∀ w : ℂ, ‖w-A‖ = ρ → δ-ρ ≤ ‖z-w‖) ∧
    (∀ w : ℂ, ‖w-B‖ = ρ → δ-ρ ≤ ‖z-w‖) ∧
    (∀ t : ℝ, δ+ρ+t ≤ ‖cauchyCircleOutRay A Complex.I ρ t-z‖ ∧
      δ+ρ+t ≤ ‖cauchyCircleOutRay B (-Complex.I) ρ t-z‖) := by
  intro z
  have hz : z.im = y := by simp [z,graphPoint,Complex.mul_im]
  have hDA : δ ≤ ‖z-A‖ := by
    have H := Complex.im_le_norm (A-z)
    rw [Complex.sub_im,hA,hz,norm_sub_rev] at H
    linarith only [H,hy.2]
  have hDB : δ ≤ ‖z-B‖ := by
    have H := Complex.im_le_norm (z-B)
    rw [Complex.sub_im,hB,hz] at H
    linarith only [H,hy.1]
  refine ⟨?_,?_,?_⟩
  · intro w hw
    have H := norm_sub_norm_le (z-A) (w-A)
    rw [sub_sub_sub_cancel_right,hw] at H
    linarith only [H,hDA]
  · intro w hw
    have H := norm_sub_norm_le (z-B) (w-B)
    rw [sub_sub_sub_cancel_right,hw] at H
    linarith only [H,hDB]
  · intro t
    constructor
    · have H := Complex.im_le_norm (cauchyCircleOutRay A Complex.I ρ t-z)
      have hI : (cauchyCircleOutRay A Complex.I ρ t-z).im = b+ρ+t-y := by
        simp only [cauchyCircleOutRay,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
          Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,hA,hz,add_assoc]
      rw [hI] at H
      linarith only [H,hy.2]
    · have H := Complex.im_le_norm (z-cauchyCircleOutRay B (-Complex.I) ρ t)
      have hI : (z-cauchyCircleOutRay B (-Complex.I) ρ t).im = y+b+ρ+t := by
        simp only [cauchyCircleOutRay,Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
          Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,neg_zero,
          zero_mul,neg_one_mul,zero_add,hB,hz]
        ring
      rw [hI,norm_sub_rev] at H
      linarith only [H,hy.1]

end Nuttall.DeficitI
