import Nuttall.DeficitIIFirstModeOffMarkedHeightHomogeneousTerminal
import Nuttall.DeficitIIFirstModeRankRealExteriorContinuity
import Nuttall.DeficitIIFirstModeAugmentedD9Data

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot
open SzegoLocalTubeBound
open scoped Topology Matrix
noncomputable section

namespace FirstModeRankInput

/-- Close the literal moment-matrix contradiction once the D9 data
and native Cauchy identity hold off the same finite marks. The real
exterior continuity needed by the terminal is supplied by the rank. -/
theorem det_ne_zero_from_marked_d9_representation
    {q p : ℕ} {d ε x₀ : ℝ} (P : FirstModeRankInput q p d ε x₀)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (P.G.E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (hAxis : ∀ tip : Bool, curvedCut P.b P.χ ∩ ball (P.G.E tip).chart.tip (P.G.E tip).ρ =
      d8InternalAiryUnitAxis (D tip) (-1) P.G.Q.C₁ (P.G.E tip).ρ ∩
        ball (P.G.E tip).chart.tip (P.G.E tip).ρ)
    (hCut : ∀ tip, P.G.Q.C₁*(P.G.E tip).ρ ≤ S tip)
    (marks : Finset ℝ) (hq : 0 < q) (hp : 0 < p) (hd : 144 ≤ d) (he : 0 < ε)
    {η B Gc : ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData P.a P.b P.Xr P.L η B Gc P.χ (deriv P.χ) (firstModeLog d) U V W)
    (hCross : 0 < P.χ 0) (haPhys : P.a = P.u-P.h)
    (hMid : ∀ y ∈ Icc
      (d8ActualStoppedLensSeam P.G.E P.G.Q false)
      (d8ActualStoppedLensSeam P.G.E P.G.Q true), y ∈ Icc (-P.b) P.b ∧
        ∀ bank : Bool, |d8ActualStoppedLensMiddleAbscissa P.G.E P.G.Q (ε^8) P.χ bank y-P.χ y| ≤
          max (P.G.Q.c₁/P.G.Q.m) 1*(ε^8)) :
    let aug := ⋃ i, d8AugmentedHeightParentCarrier P.G.E P.G.N P.G.R D P.G.Q.C₁ P.b P.χ i
    (∀ c : Fin p → ℂ, c ≠ 0 →
      FirstModeLiteralMomentZero q p P.a P.b d ε P.χ c →
      Integrable (firstModeSourceDensity q p P.a P.b d ε P.χ c) →
      P.FarField c → P.NormalizedDecay c →
      ∃ D₉ : FirstModeAugmentedD9Data P.G (q:ℝ) (ε^8)
        (aug ∪ Complex.im ⁻¹' (marks : Set ℝ)) (P.stoppedH c),
        D₉.LiteralRepresentation) →
    (firstModeMomentMatrix q p d ε x₀).det ≠ 0 := by
  intro aug hReady
  apply P.det_ne_zero_of_vanish_off_marked_heights D hAxis hCut marks hq hp hd he
  · intro c hc hMom hI hFar hNorm w hw hMark
    obtain ⟨D₉,hRep⟩ := hReady c hc hMom hI hFar hNorm
    exact D₉.vanish hRep w (fun h => h.elim hw hMark)
  · intro c hI
    exact P.stoppedH_eventually_continuous_on_real_exterior HS hCross haPhys
      ((by norm_num : (0:ℝ) < 144).trans_le hd) hMid c hI

end FirstModeRankInput
end
end Nuttall.DeficitII
