import Nuttall.DeficitIIFirstModeCentralRawBankFromLabels

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance LowerEndpointGraph SzegoLocalTubeBound
open LensPhysicalOrientation LensHorizontalOverlap LensEndpointAngles
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- The selected central chart provides continuity and closed-source
membership on the entire literal native child's support, not only
on the compact trims used for the normal traces. -/
theorem firstMode_native_central_raw_bank_memLp_whole_support
    (G : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε Xr L η B K ρ S : ℝ} {χ : ℝ → ℝ}
    {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) S) (firstModeLogDomain d) W)
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (hρ : 0 < ρ) (hS : ρ < S)
    (hCross : 0 < χ 0-ρ)
    (haPhys : a = u-h) (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (c : Fin p → ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (right : Bool) (child : Fin (G.R right (Sum.inr none)).cells.count)
    (g : Bool → Bool → ℝ → ℝ) (stopL stopU : Bool → ℝ)
    (hLabel : ∀ side,
      let q := G.Q
      let ω := d8AxisFixedWidth q
      let ZL := (G.E false).chart.Z
      let ZU := (G.E true).chart.Z
      let yL := (ZL (-(q.t₀:ℂ))).im
      let yU := ((d8ConjugateChartFn ZU) (-(q.t₀:ℂ))).im
      D8StoppedLipLabelCarriers (G.N side) ZL ZU ρ q.c₁ q.C₁
        (stopL side) (stopU side) (endpointLensUpper false side) (endpointLensUpper true side)
        (g side false) (fun y => χ y+sideSign side*ρ) (g side true)
        (yL+ω) (yL+4*ω) (-(yU+4*ω)) (-(yU+ω)))
    (hLower : -b ≤ ((G.E false).chart.Z (-(G.Q.t₀:ℂ))).im)
    (hUpper : ((G.E true).chart.Z (-(G.Q.t₀:ℂ))).im ≤ b)
    (hOrder : c64CentralLo G ≤ c64CentralHi G) :
    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr none),child⟩
    let A := d10StoppedSource G.E G.N G.R i
    ∀ tag : Option Bool,
      let bank := fun s => firstModeLipRawRow q p a b u h R lam d ε χ c
        (upperVerticalGConstant a u h R lam ε) tag (A.point s)
      ContinuousOn bank A.support ∧ MemLp bank 2 (volume.restrict A.support) := by
  intro i A tag bank
  let Rm := G.R right (Sum.inr none)
  have hc : CauchyNativeParentArcCell A Rm.parentPoint Rm.parentTangent
      Rm.parentLength (Rm.start child) Rm.curvature Rm.length := Rm.chart child
  have hA : ContinuousOn A.point (Icc 0 Rm.length) :=
    hc.shortData.toFiniteArcData.continuousOn.congr (fun _ hs => hc.point (hc.support.symm ▸ hs))
  have hMem (s : ℝ) (hs : s∈Icc 0 Rm.length) : A.point s ∈ A.closedSource := by
    exact subset_closure ⟨s,hc.support.symm ▸ hs,rfl⟩
  have h := firstMode_native_central_raw_bank_memLp_of_labels (R:=R) G HS hu hh hd hρ hS hCross
    haPhys hb₂ hDegree c hI right child g stopL stopU hLabel hLower hUpper hOrder hA hMem tag
  change ContinuousOn bank (Icc 0 Rm.length) ∧ MemLp bank 2 (volume.restrict (Icc 0 Rm.length)) at h
  rw [hc.support]
  exact h

end
end Nuttall.DeficitII
