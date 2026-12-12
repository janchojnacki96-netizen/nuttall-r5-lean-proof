import Nuttall.DeficitID10ActualFixedBadBoundaryReceipts
import Nuttall.DeficitID10ActualOldVerticalExceptions

/-! A fixed exceptional set which may also remove the two short old
verticals used in the finite face atlas. They are target exceptions only:
the native sources, densities, H on good targets and its one sequence are unchanged. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot LowerEndpointGraph PhysicalPhaseAdapter
open OuterLog PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open LensCommonCollar RightStripBoundary RightStripGlobalGraph RightStripGlobalGraphEnds
open scoped Matrix Topology

noncomputable section
set_option autoImplicit false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem exists_actualD10_literalBoundaryReceiptsAway_with_oldVerticals
    (C E₀ : ℝ) (hE₀ : 0≤E₀) :
    ∃ rCircle>0, ∀ (P : PhaseParameterVector) (Xr : ℝ),
      P∈saddleParamDomain C E₀ → RightAnchor C E₀ Xr →
    ∀ (G : D10ActualStoppedContour),
      (∀ tip, (G.E tip).chart.tip=d8CircleCenter (P 0) (P 1) tip) →
      (∀ tip, (G.E tip).ρ≤rCircle) →
    ∀ (q p : ℕ) (t : ℝ) (hq : 0<q) (hX : 0<Real.pi*Real.exp (4*t))
      (ρ : ℝ) (Lchart : Bool→ℂ→ℂ) (dlo dhi : ℝ)
      (D : ∀ tip, PhysicalEndpointInverseCertificate (G.E tip).chart.tip
        (Lchart tip) G.Q.R G.Q.S dlo dhi G.Q.K),
      (∀ tip z, G.F tip z=Lchart tip (z-(G.E tip).chart.tip)) →
    ∀ (Y : Finset ℝ) (Xgeom δ Kmax cap L η B Gmax : ℝ) (U V T : Set ℂ),
      let a := P 0
      let b := P 1
      let u := P 2
      let h := P 3
      let R₀ := P 4
      let lam := P 5
      let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
      let d := 4*(q:ℝ)*ε
      let χ := closedZeroCoordinate a b u h R₀ lam (P 6) Xr
      let ell := upperVerticalGConstant a u h R₀ lam ε
      let J := d8ActualCompactInternalInterfaces G.E D G.Q.C₁ b χ
      let Vshort := d8ActualShortOriginalVerticals G.E
      let H := G.H q p a b u h R₀ lam d ε ρ χ ell
      lam=(p:ℝ)/(q:ℝ) → P 6=ε →
      0<u → 0<h → b^2=4*u*h → 0≤ρ → 0<d → 128≤d*a →
      (∀ y∈Icc (-b) b, χ (-y)=χ y) →
      (∀ tip, (G.E tip).chart.tip.re+max G.Q.R (G.E tip).ρ≤Xgeom) →
      (∀ y∈Icc (d8ActualStoppedLensSeam G.E G.Q false) (d8ActualStoppedLensSeam G.E G.Q true),
        d8ActualStoppedLensMiddleAbscissa G.E G.Q ρ χ true y≤Xgeom) →
      PhysicalCutTubeClearance a δ Kmax d ρ cap 128 (curvedCut b χ) →
      SzegoLocalTubeData a b Xr L η B Gmax χ (deriv χ) (weightLog d) U V T →
      Disjoint (G.E true).closedEnvelope (G.E false).closedEnvelope →
      0<dhi → 2*dhi≤G.Q.C₁ → (∀ tip, G.Q.C₁*(G.E tip).ρ≤G.Q.S) →
      (∀ bank, Disjoint (d8StoppedNativeBankCarrier G.E G.N bank) (curvedCut b χ)) →
      (∀ bank tip z, z∈d8StoppedNativeBankCarrier G.E G.N bank →
        (G.E tip).ρ≤‖z-(G.E tip).chart.tip‖) →
      (∀ c : Fin p→ℂ, c≠0 → D10LiteralMomentZero q p a b d ε χ c →
        ∃ β : ℝ, ∃ W : D10NativeBoundaryData G.E G.N G.R (q:ℝ) ρ β G.Sasm (H c),
          Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
            (scaledMellinWeight q t d)) ∧
          ∀ (k : Fin 2) z, z∉G.Sasm → z∉J ∪ Vshort → z.im∉Y →
            (H c z).ofLp k=(W.literalIntegral z).ofLp k) →
      ∃ Xcut : ℝ, Xgeom≤Xcut ∧
        let Bad := (J ∪ Vshort) ∪ cauchyHorizontalEventExceptions Y Xcut
        (∀ᶠ x : ℝ in atTop, (x:ℂ)∉Bad) ∧
        G.LiteralBoundaryReceiptsAway Bad q p a b u h R₀ lam d ε ρ χ ell := by
  obtain ⟨rCircle,hCircle,hN⟩ := exists_actualD10_normal_probes_miss_internal_and_events C E₀ hE₀
  refine ⟨rCircle,hCircle,?_⟩
  intro P Xr hP hXr G hTip hSmall q p t hq hX ρ Lchart dlo dhi D _hF Y Xgeom δ Kmax cap L η B Gmax U V T
    a b u h R₀ lam ε d χ ell J Vshort H _hLam _hEps hu hh hb₂ hρ hd hda hEven hCenter hRail HT HS
    hFrames hdhi hC hCut hLipCut hLipRad hReady
  have hχ : ContinuousOn χ (Icc (-b) b) := HS.graph.graph_cont
  have hJ : IsClosed J := (d8ActualCompactInternalInterfaces_isCompact G.E D hχ hCut).isClosed
  have hV : IsClosed Vshort := (d8ActualShortOriginalVerticals_isCompact G.E).isClosed
  have hPar : (⋃ i, (d10StoppedSource G.E G.N G.R i).closedSource) =
      ⋃ j, (d8StoppedContourSource G.E G.N j).closedSource :=
    CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents G.E G.N G.R)
  have hSasmEq : G.Sasm=⋃ i, (d10StoppedSource G.E G.N G.R i).closedSource :=
    G.hSasm.trans ((d8StoppedContour_closedSources_eq G.E G.N G.Lip G.hLip).symm.trans hPar.symm)
  obtain ⟨Xcut,hXcut,hRestore⟩ := d10ActualStoppedH_representation_restore_farRight_events_uniform_coefficients
    (p:=p) (R₀:=R₀) (lam:=lam) G.E G.Q G.F hq t hX hu hh hb₂ hρ hEven
    Xgeom hCenter hRail G.N G.R G.Sasm hSasmEq (J ∪ Vshort) (hJ.union hV) Y hd hda HT HS
  have hTail : ∀ᶠ x : ℝ in atTop, (x:ℂ)∉
      (J ∪ Vshort) ∪ cauchyHorizontalEventExceptions Y Xcut := by
    filter_upwards [d8ActualInternalAndEventExceptions_eventually_real_exterior G.E D hχ hCut Y Xcut,
      d8ActualShortOriginalVerticals_eventually_real_exterior G.E] with x hx hv
    rintro ((hj|hvs)|he)
    · exact hx (Or.inl hj)
    · exact hv hvs
    · exact hx (Or.inr he)
  refine ⟨Xcut,hXcut,hTail,?_⟩
  intro c hc hMom
  obtain ⟨β,W,hInt,hRep⟩ := hReady c hc hMom
  refine ⟨β,W,?_,hRestore c ell β W hInt hRep⟩
  intro i
  have hI := hN P Xr hP hXr G.E hTip G.hOut hSmall G.N G.R (q:ℝ) ρ β G.Sasm (H c)
    W Lchart G.Q.R G.Q.S dlo dhi G.Q.K G.Q.C₁ D hχ hFrames hdhi hC hCut hLipCut hLipRad Y Xcut i
  have hVs := W.normal_probes_miss_closed_internal_of_finite_contacts hV
    (d8ActualShortOriginalVerticals_native_contacts_finite G.E G.N G.R hFrames hLipRad) i
  filter_upwards [hI,hVs] with s hs hv
  intro τ hτ
  filter_upwards [hs τ hτ,hv τ hτ] with n hn hnv
  rintro ((hj|hvs)|he)
  · exact hn (Or.inl hj)
  · exact hnv hvs
  · exact hn (Or.inr he)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.exists_actualD10_literalBoundaryReceiptsAway_with_oldVerticals
