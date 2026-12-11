import Nuttall.DeficitICauchyActualNativeFrameBlocks
import Nuttall.DeficitICauchyActualEndpointMiddleIncidences

/-! Quantitative actual frame-versus-middle blocks. The finite
native circle/collar inputs use a true height-reach gap. The
original outward ray is treated as its affine arclength ray, with
the existing inverse-square tail rather than a finite-length
estimate. Both directions preserve the true source signs. -/

noncomputable section

open Complex Set MeasureTheory
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensEndpointAngles

namespace Nuttall.DeficitI

set_option maxHeartbeats 800000 in
theorem d8ActualFrameMiddle_nativeBlocks
    {q : Scales} (E : Bool → CauchyLensEndpointAssemblyData)
    {F F₁ F₂ Z Z₁ : Bool → ℂ → ℂ} {b δ ρ lo hi : ℝ} (G : ℝ → ℝ)
    (D : ∀ tip, Chart q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (Z tip) (Z₁ tip)
      (if tip then 1 else -1))
    (hA : (E true).chart.tip.im = b) (hB : (E false).chart.tip.im = -b)
    (hoU : (E true).o = I) (hoL : (E false).o = -I)
    (hZ : ∀ tip, (E tip).chart.Z = Z tip) (hρE : ∀ tip, (E tip).ρ = ρ)
    (hStop : ∀ tip j, ((E tip).collar j).stop = q.C₁*ρ)
    (hρ : ρ ∈ Ioc 0 q.ρmax) (hBand : Icc lo hi ⊆ Icc (-b+δ) (b-δ))
    (hCircleScale : 2*ρ ≤ δ) (hCollarScale : q.V*(2*(q.C₁*ρ))+ρ ≤ δ)
    {A : CauchyAnalyticSource} {γ v : ℝ → ℂ} {L a κ m : ℝ}
    (J : CauchyNativeParentArcCell A γ v L a κ m)
    (hPhys : A.closedSource ⊆ graphPoint G '' Icc lo hi) (hm : m ≤ ρ)
    (tip : Bool) (k : CauchyLensEndpointPiece)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ (E tip).C ∧ ‖U‖ ≤ (E tip).C ∧
      CauchyEndpointBlockRep ((E tip).analyticSource k).support A.support
        ((E tip).analyticSource k).point A.point A.tangent σ T ∧
      CauchyEndpointBlockRep A.support ((E tip).analyticSource k).support
        A.point ((E tip).analyticSource k).point ((E tip).analyticSource k).tangent τ U := by
  let F₀ := E tip
  have hF₁ : 1 ≤ F₀.C := F₀.C_ge
  have hF₀ : 0 ≤ F₀.C := zero_le_one.trans hF₁
  have hρF : F₀.ρ = ρ := hρE tip
  have hπ : (1:ℝ) ≤ 2*Real.pi := by linarith only [Real.pi_gt_three]
  have hπ₂ : (2:ℝ) ≤ 2*Real.pi := by linarith only [Real.pi_gt_three]
  have hRδ : ρ ≤ δ-ρ := by linarith only [hCircleScale]
  have hRδ' : ρ ≤ δ-q.V*(2*(q.C₁*ρ)) := by linarith only [hCollarScale]
  have hCut : 2*(q.C₁*ρ) ≤ q.S := (q.transition_radius hρ).trans
    (by unfold Scales.lower; linarith only [q.t₀_pos,q.t₀_lt_t₁,q.t₁_lt_S])
  have hY (t : ℝ) (ht : t ∈ Icc 0 m) :
      ∃ y ∈ Icc lo hi, graphPoint G y = γ (a+t) := by
    have htA : t ∈ A.support := J.support.symm ▸ ht
    have hp := hPhys (subset_closure ⟨t,htA,rfl⟩)
    rwa [J.point htA] at hp
  have hFinGap (p : CauchyEndpointFinitePiece) (s : ℝ) (hs : s ∈ Icc 0 (p.length F₀))
      (t : ℝ) (ht : t ∈ Icc 0 m) : ρ ≤ ‖F₀.point p.toPiece s-γ (a+t)‖ := by
    obtain ⟨y,hy,hyz⟩ := hY t ht
    rw [← hyz,norm_sub_rev]
    rcases p with i|j
    · have hC : ‖F₀.cellPoint i s-F₀.chart.tip‖ = ρ := by
        rw [CauchyLensEndpointAssemblyData.cellPoint,cauchyLensCircleCellPatch_angular,← hρF]
        exact cauchyCirclePoint_norm_sub_center F₀.o_unit F₀.ρ_pos.le _ _
      have hG := d8MiddleGraph_circle_ray_gaps (ρ := ρ) G hA hB (hBand hy)
      change ρ ≤ ‖graphPoint G y-F₀.cellPoint i s‖
      cases tip
      · exact hRδ.trans (hG.2.1 _ hC)
      · exact hRδ.trans (hG.1 _ hC)
    · change s ∈ Icc 0 (F₀.collar j).len at hs
      change ρ ≤ ‖graphPoint G y-(F₀.collar j).point s‖
      let u := (F₀.collar j).curveIndex s
      have hu : u ∈ Icc (F₀.collar j).start (q.C₁*ρ) := by
        have H := (F₀.collar j).curveIndex_mem hs
        exact ⟨H.1,H.2.trans_eq (hStop tip j)⟩
      have hPoint : (F₀.collar j).point s = Z tip (lensRay j u) := by
        rw [(F₀.collar j).point_index]
        change F₀.chart.Z (cauchyAiryLensDirection (F₀.collar j).side*(u:ℂ)) = Z tip (lensRay j u)
        rw [F₀.side j,show F₀.chart.Z = Z tip from hZ tip,d8AiryModelRay_eq]
      have hF : (F₀.collar j).point s ∈ Z tip '' (lensRay j '' Icc (F₀.collar j).start (q.C₁*ρ)) :=
        ⟨lensRay j u,⟨u,hu,rfl⟩,hPoint.symm⟩
      have hTip : F₀.chart.tip.im = b ∨ F₀.chart.tip.im = -b := by
        cases tip
        · exact Or.inr hB
        · exact Or.inl hA
      exact hRδ'.trans (d8ActualEarlyEndpoint_middle_gap (D tip) j G hρ.1
        (F₀.collar j).start_pos.le hCut hTip hBand _ (Or.inl hF) y hy)
  have hFin (p : CauchyEndpointFinitePiece) :
      ∃ T U : CauchyArcOp, ‖T‖ ≤ F₀.C ∧ ‖U‖ ≤ F₀.C ∧
        CauchyEndpointBlockRep (F₀.analyticSource p.toPiece).support A.support
          (F₀.analyticSource p.toPiece).point A.point A.tangent σ T ∧
        CauchyEndpointBlockRep A.support (F₀.analyticSource p.toPiece).support
          A.point (F₀.analyticSource p.toPiece).point (F₀.analyticSource p.toPiece).tangent τ U := by
    obtain ⟨T,U,hT,hU,hTR,hUR⟩ := cauchyEndpointSeparatedArcs_both (p.data F₀)
      J.shortData.toFiniteArcData hσ hτ hρ.1 (hFinGap p)
    have hL : p.length F₀ ≤ F₀.C*ρ := by simpa only [hρF] using p.length_le F₀
    have hCr : ρ ≤ F₀.C*ρ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hF₁ hρ.1.le
    have hp : p.length F₀*m ≤ (F₀.C*ρ)^2 := by
      calc
        _ ≤ (F₀.C*ρ)*ρ := mul_le_mul hL hm J.shortData.length_nonneg
          (mul_nonneg hF₀ hρ.1.le)
        _ ≤ (F₀.C*ρ)*(F₀.C*ρ) :=
          mul_le_mul_of_nonneg_left hCr (mul_nonneg hF₀ hρ.1.le)
        _ = _ := by ring
    have hSqrt := Real.sqrt_le_sqrt hp
    rw [Real.sqrt_sq (mul_nonneg hF₀ hρ.1.le)] at hSqrt
    have hCap : √(p.length F₀*m)/(2*Real.pi*ρ) ≤ F₀.C := by
      apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) Real.pi_pos) hρ.1)).2
      refine hSqrt.trans ?_
      have hh := mul_le_mul_of_nonneg_right hπ (mul_nonneg hF₀ hρ.1.le)
      calc
        _ ≤ (2*Real.pi)*(F₀.C*ρ) := by simpa only [one_mul] using hh
        _ = _ := by ring
    rw [← p.support F₀,← J.support,← F₀.analyticSource_support p.toPiece] at hTR hUR
    exact ⟨T,U,hT.trans hCap,hU.trans hCap,
      hTR.congrOn A.support_measurable
        (fun _ hs => (F₀.analyticSource_point p.toPiece
          (F₀.analyticSource_support p.toPiece ▸ hs)).symm)
        (fun _ ht => (J.point ht).symm) (fun _ ht => (J.tangent ht).symm),
      hUR.congrOn (F₀.analyticSource p.toPiece).support_measurable
        (fun _ ht => (J.point ht).symm)
        (fun _ hs => (F₀.analyticSource_point p.toPiece
          (F₀.analyticSource_support p.toPiece ▸ hs)).symm)
        (fun _ hs => (F₀.analyticSource_tangent p.toPiece
          (F₀.analyticSource_support p.toPiece ▸ hs)).symm)⟩
  rcases k with k|k
  · exact hFin (.inl k)
  cases k with
  | some k => exact hFin (.inr k)
  | none =>
    let ray : CauchyLensEndpointPiece := .inr none
    have hAff : F₀.outRay = cauchySeparatedLine (F₀.chart.tip+F₀.o*(F₀.ρ:ℂ)) F₀.o := by
      funext t
      unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay cauchySeparatedLine
      push_cast
      ring
    have hSep (s : ℝ) (hs : s ∈ Icc 0 m) (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
        ρ ≤ ‖cauchySeparatedLine (F₀.chart.tip+F₀.o*(F₀.ρ:ℂ)) F₀.o t-γ (a+s)‖ := by
      obtain ⟨y,hy,hye⟩ := hY s hs
      rw [← hAff,← hye]
      have ht' : 0 ≤ t := (show 0 < t from ht).le
      have hδ : 0 ≤ δ := by linarith only [hρ.1,hCircleScale]
      have hLe : ρ ≤ δ+ρ+t := by linarith only [hδ,ht']
      have h := (d8MiddleGraph_circle_ray_gaps (ρ := ρ) G hA hB (hBand hy)).2.2 t
      cases tip
      · change ρ ≤ ‖cauchyCircleOutRay (E false).chart.tip (E false).o (E false).ρ t-graphPoint G y‖
        rw [hoL,hρE false]
        exact hLe.trans h.2
      · change ρ ≤ ‖cauchyCircleOutRay (E true).chart.tip (E true).o (E true).ρ t-graphPoint G y‖
        rw [hoU,hρE true]
        exact hLe.trans h.1
    obtain ⟨U,T,hU,hT,hUR,hTR⟩ := cauchySeparated_finite_line_both
      J.shortData.toFiniteArcData hρ.1 (R := Ioi (0:ℝ)) measurableSet_Ioi F₀.o_unit hτ hσ hSep
    have hCap : √(4*m/ρ)/(2*Real.pi) ≤ F₀.C := by
      have hFour : 4*m/ρ ≤ (2:ℝ)^2 := by
        apply (div_le_iff₀ hρ.1).2
        calc
          _ ≤ 4*ρ := mul_le_mul_of_nonneg_left hm (by norm_num)
          _ = _ := by ring
      have hRoot := Real.sqrt_le_sqrt hFour
      rw [Real.sqrt_sq (by norm_num : 0 ≤ (2:ℝ))] at hRoot
      exact ((div_le_iff₀ (by positivity : 0 < 2*Real.pi)).2
        (by simpa only [one_mul] using hRoot.trans hπ₂) : √(4*m/ρ)/(2*Real.pi) ≤ 1).trans hF₁
    have hRR : (F₀.analyticSource ray).support = Ioi 0 := F₀.analyticSource_support ray
    rw [← hAff,← J.support,← hRR] at hTR hUR
    exact ⟨T,U,hT.trans hCap,hU.trans hCap,
      CauchyEndpointBlockRep.congrOn A.support_measurable
        (fun _ hs => (F₀.analyticSource_point ray (F₀.analyticSource_support ray ▸ hs)).symm)
        (fun _ ht => (J.point ht).symm) (fun _ ht => (J.tangent ht).symm) hTR,
      CauchyEndpointBlockRep.congrOn (F₀.analyticSource ray).support_measurable
        (fun _ ht => (J.point ht).symm)
        (fun _ hs => (F₀.analyticSource_point ray (F₀.analyticSource_support ray ▸ hs)).symm)
        (fun _ hs => (F₀.analyticSource_tangent ray (F₀.analyticSource_support ray ▸ hs)).symm) hUR⟩

end Nuttall.DeficitI
