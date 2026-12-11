import Nuttall.DeficitICauchyEndpointFrameFiniteRayCross
import Nuttall.DeficitICauchyEndpointFrameOppositeRays
import Nuttall.DeficitICauchyNativeCellSeparatedBlock

/-! Every actual ordered native frame pair, both within a genuine
27-source frame and across the two physical frames. The normalized
operators keep the literal unpadded native point/tangent on their
true supports, and all dependences on the geometric scale cancel
using the existing cross-frame reach estimate. -/

noncomputable section

open Complex Set MeasureTheory

namespace Nuttall.DeficitI

private theorem frameRep_as_native
    (U L : CauchyLensEndpointAssemblyData) (i j : CauchyLensEndpointPiece)
    {σ : ℂ} {T : CauchyArcOp}
    (H : CauchyEndpointBlockRep (U.support i) (L.support j) (U.point i) (L.point j) (L.velocity j) σ T) :
    CauchyEndpointBlockRep (U.analyticSource i).support (L.analyticSource j).support
      (U.analyticSource i).point (L.analyticSource j).point (L.analyticSource j).tangent σ T := by
  rw [← U.analyticSource_support i,← L.analyticSource_support j] at H
  exact H.congrOn (L.analyticSource j).support_measurable
    (fun _ hs => (U.analyticSource_point i (U.analyticSource_support i ▸ hs)).symm)
    (fun _ ht => (L.analyticSource_point j (L.analyticSource_support j ▸ ht)).symm)
    (fun _ ht => (L.analyticSource_tangent j (L.analyticSource_support j ▸ ht)).symm)

theorem CauchyLensEndpointAssemblyData.offdiag_native
    (E : CauchyLensEndpointAssemblyData) {i j : CauchyLensEndpointPiece}
    (hij : i ≠ j) {σ : ℂ} (hσ : ‖σ‖ = 1) :
    ∃ T : CauchyArcOp, ‖T‖ ≤ E.cap ∧
      CauchyEndpointBlockRep (E.analyticSource i).support (E.analyticSource j).support
        (E.analyticSource i).point (E.analyticSource j).point (E.analyticSource j).tangent σ T := by
  obtain ⟨T,hT,hTR⟩ := E.offdiag hij hσ
  exact ⟨T,hT,frameRep_as_native E E i j hTR⟩

private theorem finitePiece_or_ray (i : CauchyLensEndpointPiece) :
    (∃ k : CauchyEndpointFinitePiece, i = k.toPiece) ∨ i = .inr none := by
  rcases i with k|k
  · exact Or.inl ⟨.inl k,rfl⟩
  · cases k with
    | none => exact Or.inr rfl
    | some k => exact Or.inl ⟨.inr k,rfl⟩

/-- Across the actual two frames every finite/finite, finite/ray,
ray/finite or ray/ray pair has both true oriented row operators. -/
theorem d8PhysicalEndpointFrames_native_crossOperators
    (U L : CauchyLensEndpointAssemblyData) (a b ρ : ℝ) (hb : 0 < b)
    (hUρ : U.ρ = ρ) (hLρ : L.ρ = ρ)
    (hUtip : U.chart.tip = d8CircleCenter a b true)
    (hLtip : L.chart.tip = d8CircleCenter a b false)
    (hUo : U.o = I) (hLo : L.o = -I)
    (hUb : U.ρ ≤ b) (hLb : L.ρ ≤ b)
    (hGap : ∀ z ∈ U.closedEnvelope, ∀ w ∈ L.closedEnvelope, b ≤ ‖z-w‖)
    {K : ℝ} (hKU : U.C ≤ K) (hKL : L.C ≤ K)
    (i j : CauchyLensEndpointPiece) {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    ∃ T V : CauchyArcOp, ‖T‖ ≤ K ∧ ‖V‖ ≤ K ∧
      CauchyEndpointBlockRep (U.analyticSource i).support (L.analyticSource j).support
        (U.analyticSource i).point (L.analyticSource j).point (L.analyticSource j).tangent σ T ∧
      CauchyEndpointBlockRep (L.analyticSource j).support (U.analyticSource i).support
        (L.analyticSource j).point (U.analyticSource i).point (U.analyticSource i).tangent τ V := by
  have hK₁ : 1 ≤ K := U.C_ge.trans hKU
  have hK₀ : 0 ≤ K := zero_le_one.trans hK₁
  have hπ : (1 : ℝ) ≤ 2*Real.pi := by linarith only [Real.pi_gt_three]
  have hπ₂ : (2 : ℝ) ≤ 2*Real.pi := by linarith only [Real.pi_gt_three]
  have hFF : √(U.C*L.C)/(2*Real.pi) ≤ K := by
    have hmul : U.C*L.C ≤ K*K :=
      mul_le_mul hKU hKL (zero_le_one.trans L.C_ge) hK₀
    have hs := Real.sqrt_le_sqrt hmul
    rw [← pow_two,Real.sqrt_sq hK₀] at hs
    exact (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).2
      (hs.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hπ hK₀))
  have hFR (E : CauchyLensEndpointAssemblyData) (hEC : E.C ≤ K) :
      √(4*E.C)/(2*Real.pi) ≤ K := by
    have hKK : K ≤ K*K := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hK₁ hK₀
    have hmul : 4*E.C ≤ (2*K)^2 := by
      have h := mul_le_mul_of_nonneg_left (hEC.trans hKK) (by norm_num : (0:ℝ) ≤ 4)
      calc
        _ ≤ 4*(K*K) := h
        _ = _ := by ring
    have hs := Real.sqrt_le_sqrt hmul
    rw [Real.sqrt_sq (by positivity : 0 ≤ 2*K)] at hs
    have hle : 2*K ≤ K*(2*Real.pi) := by
      simpa only [mul_comm 2 K] using mul_le_mul_of_nonneg_left hπ₂ hK₀
    exact (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).2 (hs.trans hle)
  have hRev (z : ℂ) (hz : z ∈ L.closedEnvelope) (w : ℂ) (hw : w ∈ U.closedEnvelope) :
      b ≤ ‖z-w‖ := by
    rw [norm_sub_rev]
    exact hGap w hw z hz
  rcases finitePiece_or_ray i with ⟨i,hi⟩|hi <;>
    rcases finitePiece_or_ray j with ⟨j,hj⟩|hj <;> rw [hi,hj]
  · obtain ⟨T,V,hT,hV,hTR,hVR⟩ := d8EndpointFrames_finite_crossOperators
      U L hb hUb hLb hGap i j hσ hτ
    exact ⟨T,V,hT.trans hFF,hV.trans hFF,
      frameRep_as_native U L i.toPiece j.toPiece hTR,frameRep_as_native L U j.toPiece i.toPiece hVR⟩
  · obtain ⟨T,V,hT,hV,hTR,hVR⟩ := d8EndpointFrames_finite_ray_crossOperators_of_radius_le
      U L hb hUb hGap i hσ hτ
    exact ⟨T,V,hT.trans (hFR U hKU),hV.trans (hFR U hKU),
      frameRep_as_native U L i.toPiece (.inr none) hTR,frameRep_as_native L U (.inr none) i.toPiece hVR⟩
  · obtain ⟨T,V,hT,hV,hTR,hVR⟩ := d8EndpointFrames_finite_ray_crossOperators_of_radius_le
      L U hb hLb hRev j hτ hσ
    exact ⟨V,T,hV.trans (hFR L hKL),hT.trans (hFR L hKL),
      frameRep_as_native U L (.inr none) j.toPiece hVR,frameRep_as_native L U j.toPiece (.inr none) hTR⟩
  · obtain ⟨T,V,hT,hV,hTR,hVR⟩ := d8PhysicalEndpointFrames_ray_crossOperators
      U L a b ρ hb.le hUρ hLρ hUtip hLtip hUo hLo hσ hτ
    have hhalf : 1/2 ≤ K := (by norm_num : (1:ℝ)/2 ≤ 1).trans hK₁
    exact ⟨T,V,hT.trans hhalf,hV.trans hhalf,
      frameRep_as_native U L (.inr none) (.inr none) hTR,
      frameRep_as_native L U (.inr none) (.inr none) hVR⟩

end Nuttall.DeficitI
