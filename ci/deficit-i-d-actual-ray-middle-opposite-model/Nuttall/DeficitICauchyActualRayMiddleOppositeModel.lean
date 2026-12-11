import Nuttall.DeficitICauchyLensEndpointCarrier
import Nuttall.DeficitICauchyActualMiddleHeightGaps
import Nuttall.DeficitILensActualEndpointSupport

/-! Exact closed outward-ray exclusions for the middle graph and
the opposite stopped physical model. The outward ray is never
placed inside an endpoint inverse chart; its affine physical height
is used along the entire half-line, including its circle attachment. -/

noncomputable section

open Complex Set Metric
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensActualEndpointSupport

namespace Nuttall.DeficitI.CauchyLensEndpointAssemblyData

private theorem outRay_upper_im (E : CauchyLensEndpointAssemblyData)
    {b : ℝ} (hTip : E.chart.tip.im = b) (hOut : E.o = I) (t : ℝ) :
    (E.outRay t).im = b + E.ρ + t := by
  simp only [CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,hOut,
    Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,hTip,add_assoc]

private theorem outRay_lower_im (E : CauchyLensEndpointAssemblyData)
    {b : ℝ} (hTip : E.chart.tip.im = -b) (hOut : E.o = -I) (t : ℝ) :
    (E.outRay t).im = -b - E.ρ - t := by
  simp only [CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,hOut,
    Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,neg_zero,
    zero_mul,neg_one_mul,zero_add,hTip]
  ring

theorem ray_closed_disjoint_middle_image
    (E : CauchyLensEndpointAssemblyData) {b δ l u : ℝ} (G : ℝ → ℝ)
    (hDir : (E.chart.tip.im = b ∧ E.o = I) ∨ (E.chart.tip.im = -b ∧ E.o = -I))
    (hBand : Icc l u ⊆ Icc (-b+δ) (b-δ)) (hδ : 0 ≤ δ) :
    Disjoint (E.analyticSource (.inr none)).closedSource (graphPoint G '' Icc l u) := by
  rw [E.ray_closedSource,Set.disjoint_left]
  rintro z ⟨t,ht,htz⟩ ⟨y,hy,hyz⟩
  have ht₀ : 0 ≤ t := ht
  have hEq : (E.outRay t).im = y := by
    simpa [graphPoint,Complex.mul_im] using congrArg Complex.im (htz.trans hyz.symm)
  have hy' := hBand hy
  rcases hDir with ⟨hA,ho⟩|⟨hB,ho⟩
  · rw [E.outRay_upper_im hA ho] at hEq
    linarith only [hEq,hy'.2,ht₀,E.ρ_pos,hδ]
  · rw [E.outRay_lower_im hB ho] at hEq
    linarith only [hEq,hy'.1,ht₀,E.ρ_pos,hδ]

/-- Exact opposite stopped lens/ray exclusion with the strict gap
stemming from the stop before S; no old-frame reach is needed for
this particular pair. -/
theorem ray_closed_disjoint_opposite_model
    (E : CauchyLensEndpointAssemblyData)
    {q : Scales} {B : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ b start stop : ℝ}
    (D : Chart q B F F₁ F₂ Z Z₁ σ) (bank : Bool)
    (hDir : (E.chart.tip.im = b ∧ E.o = I ∧ B.im = -b) ∨
      (E.chart.tip.im = -b ∧ E.o = -I ∧ B.im = b))
    (hDepth : q.V*q.S ≤ b) (hSmall : 2*q.c₁ ≤ q.C₁)
    (hStart₀ : 0 < start) (hStart : start ≤ q.C₁*E.ρ)
    (hStop : stop ∈ Icc (2*(q.C₁*E.ρ)) q.upper) :
    Disjoint (E.analyticSource (.inr none)).closedSource
      (Z '' modelSupport E.ρ q.c₁ q.C₁ start stop bank) := by
  have hC : 0 < q.C₁ := by linarith only [q.c₁_pos,hSmall]
  have hS : 0 ≤ q.S := q.t₀_pos.le.trans (q.t₀_lt_t₁.le.trans q.t₁_lt_S.le)
  have hQ : q.upper < q.S := by unfold Scales.upper; linarith only [q.t₁_lt_S]
  have hb : 0 ≤ b := (mul_nonneg q.V_pos.le hS).trans hDepth
  have hV : q.V*q.upper ≤ b :=
    (mul_le_mul_of_nonneg_left hQ.le q.V_pos.le).trans hDepth
  rw [E.ray_closedSource,Set.disjoint_left]
  rintro z ⟨t,ht,htz⟩ ⟨w,hw,hwz⟩
  have hwN : ‖w‖ ≤ q.upper :=
    (modelSupport_slit_radius bank E.ρ_pos q.c₁_pos hC hSmall hStart₀ hStart
      hStop.1 w hw).2.2.trans hStop.2
  have hwS : w ∈ closedBall (0:ℂ) q.S := by
    rw [mem_closedBall,dist_zero_right]
    exact hwN.trans hQ.le
  have H := D.distortion 0 (mem_closedBall_self hS) w hwS
  rw [D.zero,sub_zero] at H
  have hIm := (Complex.abs_im_le_norm (Z w-B)).trans
    (H.trans ((mul_le_mul_of_nonneg_left hwN q.V_pos.le).trans hV))
  rw [Complex.sub_im] at hIm
  have hEq : (E.outRay t).im = (Z w).im := congrArg Complex.im (htz.trans hwz.symm)
  have ht₀ : 0 ≤ t := ht
  rcases hDir with ⟨hA,ho,hB⟩|⟨hA,ho,hB⟩
  · rw [E.outRay_upper_im hA ho] at hEq
    rw [hB] at hIm
    have hLe := (abs_le.mp hIm).2
    linarith only [ht₀,hEq,hLe,E.ρ_pos,hb]
  · rw [E.outRay_lower_im hA ho] at hEq
    rw [hB] at hIm
    have hGe := (abs_le.mp hIm).1
    linarith only [ht₀,hEq,hGe,E.ρ_pos,hb]

end Nuttall.DeficitI.CauchyLensEndpointAssemblyData
