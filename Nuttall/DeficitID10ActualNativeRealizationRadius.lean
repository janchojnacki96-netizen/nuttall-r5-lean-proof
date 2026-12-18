import Nuttall.DeficitID10ActualNativeGeometry
import Nuttall.DeficitIActualStoppedFirstOrderRankGuards
import Nuttall.DeficitIActualCutCircleFiniteAngles

/-! Rank/radius geometry independent of the physical rank band and of
the Mellin tube producer. In §10 only the radius is changed: the
actual two frames and their common native matrix still come from
the original same-chart constructor. -/

namespace Nuttall.DeficitI

open Complex Set Filter
open LensCommonCollar LensEndpointActualLift CurvedRoot
open RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds

noncomputable section
set_option autoImplicit false

/-- The manuscript's §10 radius is eventually positive and no
larger than the original square radius. -/
theorem eventually_logCube_radius_pos_le_square :
    ∀ᶠ q : ℕ in atTop, 0 < 1/(Real.log (q:ℝ))^3 ∧
      1/(Real.log (q:ℝ))^3 ≤ 1/(Real.log (q:ℝ))^2 := by
  have H : Tendsto (fun q : ℕ => Real.log (q:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [H.eventually (eventually_ge_atTop (1:ℝ))] with q hq
  let L := Real.log (q:ℝ)
  have hL : 0<L := zero_lt_one.trans_le hq
  refine ⟨div_pos zero_lt_one (pow_pos hL 3),?_⟩
  have hPow : L^2≤L^3 := by
    calc
      L^2=L^2*1 := (mul_one _).symm
      _ ≤ L^2*L := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
      _ = L^3 := by ring
  exact div_le_div_of_nonneg_left zero_le_one (pow_pos hL 2) hPow

set_option maxHeartbeats 2300000 in
/-- Once B has chosen one anchor, every later point on that anchor
reuses the genuine common chart, fixed native count/speed and actual
closed contour. No scalar or tube input is chosen here. -/
theorem D10ActualOuterScales.eventually_native_realization_of_radius_le_square
    {C E₀ X rExtra R₀ rAfter : ℝ}
    (A : D10ActualOuterScales C E₀ X rExtra)
    (hE₀ : 0≤E₀) (hAnchor : RightAnchor C E₀ X)
    (hR₀ : 0<R₀) (hAfter : 0<rAfter)
    (UC : D8CentralNativeUniformData C E₀ X R₀)
    (circle : Bool→ℝ) (hCircle : ∀ tip, circle tip=1 ∨ circle tip= -1)
    (radius : ℕ→ℝ)
    (hRadius : ∀ᶠ q in atTop, 0<radius q ∧ radius q≤1/(Real.log (q:ℝ))^2) :
    ∀ᶠ q : ℕ in atTop,
      let Q := A.Q
      let ρ := radius q
      let rShort := d8NativeEndpoint_shortRadius Q.ρmax Q.C₁ A.dlo A.dhi Q.K
      1 < q ∧ ρ < A.rFix ∧ ρ < rAfter ∧
      ρ ∈ Ioc 0 Q.ρmax ∧ 2*ρ < Q.R ∧ Q.U*(2*ρ) ≤ Q.S ∧
      Q.K*(2*ρ) ≤ Q.V⁻¹/8 ∧ 2*ρ ≤ 1 ∧ ρ ∈ Ioc 0 (d8OperatorRhoMax Q) ∧
      ρ ∈ Ioc 0 rShort ∧ ρ ≤ R₀ ∧
      ρ < d8AxisFixedWidth Q ∧ ρ < Q.my*Q.t₀ ∧ Q.C₁*ρ < Q.S ∧
      Q.V*(2*(Q.C₁*ρ)) < Q.my*Q.t₀ ∧
      Q.V*(Q.c₁*ρ) ≤ d8AxisFixedWidth Q ∧ Q.c₁*ρ ≤ (Q.t₁-Q.t₀)/2 ∧
      ∀ {P : PhaseParameterVector}, P ∈ saddleParamDomain C E₀ →
        let χ := supportCut P X
        ρ < P 1 ∧ P 0 < χ 0-ρ ∧
        ∃ J : D10ActualNativeGeometry Q A.dlo A.dhi X ρ R₀ UC.speedCap UC.countCap P circle,
          ∀ tip : Bool, ∃ z : ℂ, curvedCut (P 1) χ ∩
            {w : ℂ | ‖w-(J.frame tip).E.chart.tip‖=ρ}={z} := by
  obtain ⟨rK,hrK,hK⟩ := exists_actual_cut_circle_singleton C E₀ hE₀
  let Q := A.Q
  let rUse := min A.rFix (min rAfter (min R₀ rK))
  have hrUse : 0<rUse := lt_min A.rFix_pos (lt_min hAfter (lt_min hR₀ hrK))
  have hUseFix : rUse≤A.rFix := min_le_left _ _
  have hUseAfter : rUse≤rAfter := (min_le_right _ _).trans (min_le_left _ _)
  have hUseDeep : rUse ≤ min R₀ rK := (min_le_right _ _).trans (min_le_right _ _)
  have hUseR₀ : rUse≤R₀ := hUseDeep.trans (min_le_left _ _)
  have hUseK : rUse≤rK := hUseDeep.trans (min_le_right _ _)
  filter_upwards [hRadius, eventually_actual_firstOrder_stopped_radius_guards Q
    A.dlo_pos A.dhi_pos Q.c₁_pos A.C_large hrUse] with q hq hR
  change 0<radius q ∧ radius q≤1/(Real.log (q:ℝ))^2 at hq
  let ρ := radius q
  let r := 1/(Real.log (q:ℝ))^2
  have hpos : 0<ρ := hq.1
  have hle : ρ≤r := hq.2
  obtain ⟨hq₁,hs,hsR,hsS,hsK,hs₁,hsUse,hsShort,hsW,hsD,hsCut,hsTiny,hsPad,hsWidth⟩ := hR
  have hCap : ρ<rUse := hle.trans_lt hsUse
  have hρA : ρ<A.rFix := hCap.trans_le hUseFix
  have hρ₀ : ρ∈Ioc 0 Q.ρmax := ⟨hpos,hle.trans hs.2⟩
  have hρShort : ρ∈Ioc 0 (d8NativeEndpoint_shortRadius Q.ρmax Q.C₁ A.dlo A.dhi Q.K) :=
    ⟨hpos,hle.trans hsShort.2⟩
  have hρR₀ : ρ≤R₀ := hCap.le.trans hUseR₀
  have htwo : 2*ρ≤2*r := mul_le_mul_of_nonneg_left hle (by norm_num)
  have hC₁ := mul_le_mul_of_nonneg_left hle Q.C₁_nonneg
  have hc₁ := mul_le_mul_of_nonneg_left hle Q.c₁_pos.le
  have hCt : 2*(Q.C₁*ρ)≤2*(Q.C₁*r) := mul_le_mul_of_nonneg_left hC₁ (by norm_num)
  refine ⟨hq₁,hρA,hCap.trans_le hUseAfter,hρ₀,htwo.trans_lt hsR,
    (mul_le_mul_of_nonneg_left htwo Q.U_pos.le).trans hsS,
    (mul_le_mul_of_nonneg_left htwo Q.K_nonneg).trans hsK,htwo.trans hs₁,
    ⟨hpos,hρA.le.trans A.cap_operator⟩,hρShort,hρR₀,hle.trans_lt hsW,hle.trans_lt hsD,
    hC₁.trans_lt hsCut,(mul_le_mul_of_nonneg_left hCt Q.V_pos.le).trans_lt hsTiny,
    (mul_le_mul_of_nonneg_left hc₁ Q.V_pos.le).trans hsPad,hc₁.trans hsWidth,?_⟩
  intro P hP χ
  have hbMin : endpointBMin C E₀ ≤ P 1 := by
    simpa [parameterLower] using hP.1.1 (1:Fin 7)
  have hχ : A.rFix ≤ χ 0-P 0 := A.cap_at_zero hP
  have hLeft : P 0<χ 0-ρ := by linarith only [hρA,hχ]
  obtain ⟨J⟩ := exists_d10ActualNativeGeometry_from_outerScales A hE₀ hAnchor hR₀ UC hP
    ⟨hpos,hρA.le⟩ hρR₀ hρShort circle hCircle
  refine ⟨hρA.trans_le (A.cap_bottom.trans hbMin),hLeft,J,?_⟩
  intro tip
  rw [(J.frame tip).center]
  exact hK P X hP hAnchor tip ρ hpos (hCap.le.trans hUseK)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.eventually_logCube_radius_pos_le_square
#print axioms Nuttall.DeficitI.D10ActualOuterScales.eventually_native_realization_of_radius_le_square
