import Nuttall.DeficitICauchyActualNativeFrameBlocks

/-! Transfer a genuine closed-support gap into the exact two directed
native finite/frame operator blocks. This does not assert any gap;
use it only for pairs whose geometry supplies the stated separation. -/

noncomputable section

open Complex Set MeasureTheory

namespace Nuttall.DeficitI

set_option maxHeartbeats 800000 in
theorem CauchyLensEndpointAssemblyData.separated_nativeCell_blocks
    (E : CauchyLensEndpointAssemblyData)
    {A : CauchyAnalyticSource} {γ v : ℝ → ℂ} {L a κ m ρ K : ℝ}
    (J : CauchyNativeParentArcCell A γ v L a κ m)
    (hρ : 0 < ρ) (hρE : E.ρ = ρ) (hK : 1 ≤ K) (hm : m ≤ K*ρ)
    (k : CauchyLensEndpointPiece)
    (hGap : ∀ z ∈ (E.analyticSource k).closedSource, ∀ w ∈ A.closedSource, ρ ≤ ‖z-w‖)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    ∃ T U : CauchyArcOp, ‖T‖ ≤ K*E.C ∧ ‖U‖ ≤ K*E.C ∧
      CauchyEndpointBlockRep (E.analyticSource k).support A.support
        (E.analyticSource k).point A.point A.tangent σ T ∧
      CauchyEndpointBlockRep A.support (E.analyticSource k).support
        A.point (E.analyticSource k).point (E.analyticSource k).tangent τ U := by
  have hF₁ : 1 ≤ E.C := E.C_ge
  have hF₀ : 0 ≤ E.C := zero_le_one.trans hF₁
  have hπ : (1:ℝ) ≤ 2*Real.pi := by linarith only [Real.pi_gt_three]
  have hπ₂ : (2:ℝ) ≤ 2*Real.pi := by linarith only [Real.pi_gt_three]
  have hChild_closed (t : ℝ) (ht : t ∈ Icc 0 m) : γ (a+t) ∈ A.closedSource := by
    have htA : t ∈ A.support := J.support.symm ▸ ht
    exact subset_closure ⟨t,htA,J.point htA⟩
  have hFrame_closed (p : CauchyLensEndpointPiece) (s : ℝ) (hs : s ∈ E.support p) :
      E.point p s ∈ (E.analyticSource p).closedSource := by
    exact subset_closure ⟨s,(E.analyticSource_support p).symm ▸ hs,E.analyticSource_point p hs⟩
  have hFin (p : CauchyEndpointFinitePiece)
      (hg : ∀ z ∈ (E.analyticSource p.toPiece).closedSource, ∀ w ∈ A.closedSource, ρ ≤ ‖z-w‖) :
      ∃ T U : CauchyArcOp, ‖T‖ ≤ K*E.C ∧ ‖U‖ ≤ K*E.C ∧
        CauchyEndpointBlockRep (E.analyticSource p.toPiece).support A.support
          (E.analyticSource p.toPiece).point A.point A.tangent σ T ∧
        CauchyEndpointBlockRep A.support (E.analyticSource p.toPiece).support
          A.point (E.analyticSource p.toPiece).point (E.analyticSource p.toPiece).tangent τ U := by
    obtain ⟨T,U,hT,hU,hTR,hUR⟩ := cauchyEndpointSeparatedArcs_both (p.data E)
      J.shortData.toFiniteArcData hσ hτ hρ (by
        intro s hs t ht
        exact hg _ (hFrame_closed p.toPiece s (by rwa [p.support E])) _ (hChild_closed t ht))
    have hL : p.length E ≤ E.C*ρ := by simpa only [hρE] using p.length_le E
    have hK₀ : 0 ≤ K := zero_le_one.trans hK
    have hKC : 0 ≤ K*E.C := mul_nonneg hK₀ hF₀
    have hProd₁ : E.C*K ≤ K*E.C := by rw [mul_comm E.C K]
    have hProd₂ : K*E.C ≤ (K*E.C)*(K*E.C) := by
      have hOne : 1 ≤ K*E.C := by
        calc
          1 ≤ K := hK
          _ = K*1 := by ring
          _ ≤ K*E.C := mul_le_mul_of_nonneg_left hF₁ hK₀
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hOne hKC
    have hp : p.length E*m ≤ ((K*E.C)*ρ)^2 := by
      calc
        _ ≤ (E.C*ρ)*(K*ρ) := mul_le_mul hL hm J.shortData.length_nonneg
          (mul_nonneg hF₀ hρ.le)
        _ = (E.C*K)*(ρ*ρ) := by ring
        _ ≤ ((K*E.C)*(K*E.C))*(ρ*ρ) :=
          mul_le_mul_of_nonneg_right (hProd₁.trans hProd₂) (mul_nonneg hρ.le hρ.le)
        _ = _ := by ring
    have hSqrt := Real.sqrt_le_sqrt hp
    rw [Real.sqrt_sq (mul_nonneg hKC hρ.le)] at hSqrt
    have hCap : √(p.length E*m)/(2*Real.pi*ρ) ≤ K*E.C := by
      apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) Real.pi_pos) hρ)).2
      refine hSqrt.trans ?_
      have hh := mul_le_mul_of_nonneg_right hπ (mul_nonneg hKC hρ.le)
      calc
        _ ≤ (2*Real.pi)*((K*E.C)*ρ) := by simpa only [one_mul] using hh
        _ = _ := by ring
    rw [← p.support E,← J.support,← E.analyticSource_support p.toPiece] at hTR hUR
    exact ⟨T,U,hT.trans hCap,hU.trans hCap,
      hTR.congrOn A.support_measurable
        (fun _ hs => (E.analyticSource_point p.toPiece
          (E.analyticSource_support p.toPiece ▸ hs)).symm)
        (fun _ ht => (J.point ht).symm) (fun _ ht => (J.tangent ht).symm),
      hUR.congrOn (E.analyticSource p.toPiece).support_measurable
        (fun _ ht => (J.point ht).symm)
        (fun _ hs => (E.analyticSource_point p.toPiece
          (E.analyticSource_support p.toPiece ▸ hs)).symm)
        (fun _ hs => (E.analyticSource_tangent p.toPiece
          (E.analyticSource_support p.toPiece ▸ hs)).symm)⟩
  rcases k with k|k
  · exact hFin (.inl k) hGap
  cases k with
  | some k => exact hFin (.inr k) hGap
  | none =>
    let ray : CauchyLensEndpointPiece := .inr none
    have hAff : E.outRay = cauchySeparatedLine (E.chart.tip+E.o*(E.ρ:ℂ)) E.o := by
      funext t
      unfold CauchyLensEndpointAssemblyData.outRay cauchyCircleOutRay cauchySeparatedLine
      push_cast
      ring
    have hSep (s : ℝ) (hs : s ∈ Icc 0 m) (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
        ρ ≤ ‖cauchySeparatedLine (E.chart.tip+E.o*(E.ρ:ℂ)) E.o t-γ (a+s)‖ := by
      rw [← hAff]
      exact hGap _ (hFrame_closed ray t ht) _ (hChild_closed s hs)
    obtain ⟨U,T,hU,hT,hUR,hTR⟩ := cauchySeparated_finite_line_both
      J.shortData.toFiniteArcData hρ (R := Ioi (0:ℝ)) measurableSet_Ioi E.o_unit hτ hσ hSep
    have hCap : √(4*m/ρ)/(2*Real.pi) ≤ K*E.C := by
      have hK₀ : 0 ≤ K := zero_le_one.trans hK
      have hKK : K ≤ K*K := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hK hK₀
      have hFour : 4*m/ρ ≤ (2*K)^2 := by
        apply (div_le_iff₀ hρ).2
        calc
          _ ≤ 4*(K*ρ) := mul_le_mul_of_nonneg_left hm (by norm_num)
          _ = K*(4*ρ) := by ring
          _ ≤ (K*K)*(4*ρ) :=
            mul_le_mul_of_nonneg_right hKK (by positivity)
          _ = _ := by ring
      have hRoot := Real.sqrt_le_sqrt hFour
      rw [Real.sqrt_sq (by positivity : 0 ≤ 2*K)] at hRoot
      have hK' : √(4*m/ρ)/(2*Real.pi) ≤ K := by
        apply (div_le_iff₀ (by positivity)).2
        refine hRoot.trans ?_
        calc
        2*K ≤ (2*Real.pi)*K := mul_le_mul_of_nonneg_right hπ₂ hK₀
        _ = K*(2*Real.pi) := by ring
      exact hK'.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hF₁ hK₀)
    have hRR : (E.analyticSource ray).support = Ioi 0 := E.analyticSource_support ray
    rw [← hAff,← J.support,← hRR] at hTR hUR
    exact ⟨T,U,hT.trans hCap,hU.trans hCap,
      CauchyEndpointBlockRep.congrOn A.support_measurable
        (fun _ hs => (E.analyticSource_point ray (E.analyticSource_support ray ▸ hs)).symm)
        (fun _ ht => (J.point ht).symm) (fun _ ht => (J.tangent ht).symm) hTR,
      CauchyEndpointBlockRep.congrOn (E.analyticSource ray).support_measurable
        (fun _ ht => (J.point ht).symm)
        (fun _ hs => (E.analyticSource_point ray (E.analyticSource_support ray ▸ hs)).symm)
        (fun _ hs => (E.analyticSource_tangent ray (E.analyticSource_support ray ▸ hs)).symm) hUR⟩

end Nuttall.DeficitI
