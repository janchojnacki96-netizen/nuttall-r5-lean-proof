import Nuttall.DeficitIIFirstModeCircleActualRegularAE
import Nuttall.DeficitIIFirstModeCircleActualLocalHeightGraph

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
open TruncatedDeformation CurvedRoot LensEndpointAngles
open scoped Topology
noncomputable section

/-- Almost every parameter of an exact stopped circle cell has the
local graph and point guards required by its native bank formulas.
The cell endpoints and circle extrema are added to the finite height
calendar, without deleting anything from the actual integration measure. -/
theorem firstMode_native_circle_ae_local_graph_and_physical_guards
    {E : Bool → CauchyLensEndpointAssemblyData} {N : D10NativeParentFamily}
    {R : D8StoppedArcRefinement N} {a b C₁ : ℝ} {χ : ℝ → ℝ}
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip
      (L tip) (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (hFrames : Disjoint (E true).closedEnvelope (E false).closedEnvelope)
    (hdhi : ∀ tip, 0<dhi tip) (hC : ∀ tip, 2*dhi tip≤C₁)
    (hClip : ∀ tip, C₁*(E tip).ρ≤S tip)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (tip : Bool) (cell : Fin 24)
    (k : Fin (d8StoppedArcParents E N R (Sum.inl (tip,.inl cell))).count)
    (hTip : (E tip).chart.tip=d8CircleCenter a b tip)
    (hρb : (E tip).ρ≤b)
    (hCut : ∃ z : ℂ, curvedCut b χ ∩ {w : ℂ | ‖w-(E tip).chart.tip‖=(E tip).ρ}={z})
    {levels : Set ℝ} (hLevels : levels.Finite) :
    let i : D8StoppedArcIndex E N R := ⟨Sum.inl (tip,.inl cell),k⟩
    let A := d10StoppedSource E N R i
    ∀ᵐ s ∂volume.restrict A.support,
      s∈(E tip).support (.inl cell) ∧ (E tip).point (.inl cell) s = A.point s ∧
      A.point s∉range (physicalMomentPoint a b χ) ∧
      A.point s∉d8InternalAirySectorInterfaces (D false) C₁ (E false).ρ ∧
      A.point s∉d8InternalAirySectorInterfaces (D true) C₁ (E true).ρ ∧
      (A.point s).im ∉ levels ∧ (A.point s).im ≠ 0 ∧
      (A.point s).im ≠ (E tip).chart.tip.im-(E tip).ρ ∧
      (A.point s).im ≠ (E tip).chart.tip.im+(E tip).ρ ∧
      (A.tangent s).im ≠ 0 ∧ (A.point s).re ≠ (E tip).chart.tip.re ∧
      ∃ (lo hi : ℝ) (X : ℝ → ℝ),
        (A.point s).im∈Ioo lo hi ∧ ContinuousAt X (A.point s).im ∧
        (A.point s).re=X (A.point s).im ∧
        ∀ y∈Ioo lo hi, cartPoint (X y) y∈A.closedSource := by
  intro i A
  let f := ((E tip).cellPoint cell 0).im
  let l := ((E tip).cellPoint cell ((E tip).cellLen cell)).im
  let y₀ := (E tip).chart.tip.im-(E tip).ρ
  let y₁ := (E tip).chart.tip.im+(E tip).ρ
  let T := insert f (insert l (insert y₀ (insert y₁ levels)))
  have hT : T.Finite := (((hLevels.insert y₁).insert y₀).insert l).insert f
  have hf : f∈T := Or.inl rfl
  have hl : l∈T := Or.inr (Or.inl rfl)
  have hy₀ : y₀∈T := Or.inr (Or.inr (Or.inl rfl))
  have hy₁ : y₁∈T := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hReg := firstMode_native_circle_ae_off_source_and_internal
    (E:=E) (N:=N) (R:=R) D hFrames hdhi hC hClip hEnds tip cell k hTip hρb hCut hT
  have hSupport : A.support = (E tip).support (.inl cell) :=
    (E tip).analyticSource_support (.inl cell)
  have hSuppAE : ∀ᵐ s ∂volume.restrict A.support, s∈A.support := by
    apply ae_restrict_mem
    rw [hSupport]
    change MeasurableSet (Icc (0:ℝ) ((E tip).cellLen cell))
    exact measurableSet_Icc
  filter_upwards [hReg,hSuppAE] with s h hs
  rcases h with ⟨_,hOn,hSrc,hBadL,hBadU,hMarks,hNZ,hLo,hHi,hTangent,hRe⟩
  have hs₀ : s∈(E tip).support (.inl cell) := by rw [←hSupport]; exact hs
  have hPt : (E tip).point (.inl cell) s=A.point s :=
    ((E tip).analyticSource_point (.inl cell) hs₀).symm
  have hGraph := firstMode_native_circle_local_height_graph_at_unmarked
    (E:=E) (N:=N) (R:=R) tip cell k hT hf hl hy₀ hy₁ hOn hMarks
  exact ⟨hs₀,hPt,hSrc,hBadL,hBadU,
    fun h => hMarks (Or.inr (Or.inr (Or.inr (Or.inr h)))),
    hNZ,hLo,hHi,hTangent,hRe,hGraph⟩

end
end Nuttall.DeficitII
