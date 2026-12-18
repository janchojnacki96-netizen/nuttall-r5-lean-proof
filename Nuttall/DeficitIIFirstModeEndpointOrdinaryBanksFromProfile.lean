import Nuttall.DeficitIIFirstModeEndpointSortedOrdinaryExists
import Nuttall.DeficitIActualEndpointProfileOrdinaryNeighborhood

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI CurvedRoot
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
open PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Both ordinary endpoint banks on the genuine angular profile. Local angular
continuity and both threshold incidences come from the physical refined atlas,
not additional assumptions about the sorted sides. -/
theorem firstMode_endpoint_sorted_ordinary_banks_of_profile_of_raw_analytic
    (G : D10ActualStoppedContour)
    (F₁ F₂ : Bool→ℂ→ℂ)
    (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ) (tip : Bool)
    {L : Bool→ℂ→ℂ} {dlo dhi : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (G.E tip).chart.tip (L tip) G.Q.R G.Q.S (dlo tip) (dhi tip) G.Q.K)
    (C : Chart G.Q (G.E tip).chart.tip (G.F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (sideSign tip))
    (hF : ∀ z, G.F tip z=L tip (z-(G.E tip).chart.tip))
    (hOrder : d8ActualStoppedLensSeam G.E G.Q false≤d8ActualStoppedLensSeam G.E G.Q true)
    {l : ℂ} (hl : ‖l‖<G.Q.S)
    (hBand : if tip then d8ActualStoppedLensSeam G.E G.Q true<((D tip).Z l).im
             else ((D tip).Z l).im<d8ActualStoppedLensSeam G.E G.Q false)
    (hOut : ∀ e, (G.E e).ρ<‖(D tip).Z l-(G.E e).chart.tip‖)
    {m : ℕ} (X : Fin m→ℝ→ℝ) (i : Fin m) {lo hi : ℝ}
    (hY : ((D tip).Z l).im∈Ioo lo hi)
    (hX : ((D tip).Z l).re=X i ((D tip).Z l).im)
    (hCont : ∀ j, ContinuousOn (X j) (Ioo lo hi))
    (hOrd : ∀ t∈Ioo lo hi, StrictMono (fun j => X j t))
    (hZ : (D tip).Z = (G.E tip).chart.Z)
    (hρ : ρ ∈ Ioc 0 G.Q.ρmax) (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁) (hdhi : 0 < dhi tip)
    (hRad : (G.E tip).ρ = ρ)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier G.E false bank ∪ d8StoppedCollarCarrier G.E true bank) ∪
        ⋃ j, (G.N bank j).closedSource))
    (hAxis : ∀ t ∈ Icc 0 G.Q.S, (G.E tip).chart.Z (-(t:ℂ)) ∈ CurvedRoot.curvedCut b χ)
    (stop : Bool → Bool → ℝ)
    (hStop : ∀ right, let s := stop tip right
      2*(G.Q.C₁*ρ) ≤ s ∧ s ≤ G.Q.S ∧
      ((D tip).Z (lensHorizontal (G.Q.c₁*ρ) (endpointLensUpper tip right) s)).im =
        d8ActualStoppedLensSeam G.E G.Q tip)
    (hCollar : ∀ t right, ((G.E t).collar (endpointLensUpper t right)).stop = G.Q.C₁*ρ)
    (hEntrance : ∀ right, let s := ((G.E tip).collar (endpointLensUpper tip right)).start
      0 ≤ s ∧ s ≤ G.Q.C₁*ρ ∧
      ‖(D tip).Z (lensRay (endpointLensUpper tip right) s)-(G.E tip).chart.tip‖ = ρ)
    (gL cMid gU : Bool → ℝ → ℝ) (lL rL u₀ u₁ : Bool → ℝ)
    (N : ∀ right, D8StoppedLipLabelCarriers (G.N right) (G.E false).chart.Z (G.E true).chart.Z
      ρ G.Q.c₁ G.Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (cMid right) (gU right) (lL right) (rL right) (u₀ right) (u₁ right))
    (midData : ∀ right, D8LipMiddleData (gL right) (cMid right) (gU right)
      (lL right) (rL right) (u₀ right) (u₁ right))
    (hCore : ‖G.F tip ((D tip).Z l)‖ ≠ G.Q.C₁*ρ)
    (hEnd : ‖G.F tip ((D tip).Z l)‖ ≠ 2*(G.Q.C₁*ρ))
    (hOff : ∀ᶠ z in 𝓝 ((D tip).Z l), z ∉ curvedCut b χ)
    (hRaw : ∀ (region : Option Bool) (k : Fin 2),
      AnalyticAt ℂ (fun z =>
        (firstModeLipRawRow n p a b u h R lam d ε χ c ell region z).ofLp k) ((D tip).Z l)) :
    let w := (D tip).Z l
    let carrier := ⋃ z, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ z
    let side := fun west : Bool => {z : ℂ | if west then z.re<X i z.im else X i z.im<z.re}
    let H := firstModeStoppedH G n p a b u h R lam d ε ρ χ c ell
    (∀ z∈carrier, z.im∈Ioo lo hi → ∃ j, z.re=X j z.im) →
    ∀ west : Bool, ∃ B₀ : D8Row, ∀ k : Fin 2,
      Tendsto (fun z => (H z).ofLp k) (𝓝[side west] w) (𝓝 (B₀.ofLp k)) := by
  intro w carrier side H hFib
  have hl' : l ∈ closedBall (0:ℂ) G.Q.S := by
    simpa only [mem_closedBall,dist_zero_right] using hl.le
  obtain ⟨hBall,hInv⟩ := (D tip).right l hl'
  have hModel : G.F tip w = l := (hF w).trans hInv
  have hChart : d8ActualStoppedEndpointChartRegion G.E G.Q G.F tip w := by
    refine ⟨?_, ?_⟩
    · simpa only [mem_ball,dist_eq_norm] using hBall
    · rw [hModel]
      exact hl
  have hDisk : ρ < ‖w-(G.E tip).chart.tip‖ := by rw [← hRad]; exact hOut tip
  obtain ⟨V,hV,hContAng,hZero⟩ := actual_endpoint_profile_ordinary_neighborhood
    G.E G.Q G.F G.N G.R tip Lip hLip (D tip) C hF hZ hρ hSmall hdhi hAxis stop
    hStop hCollar hEntrance gL cMid gU lL rL u₀ u₁ N midData hChart hDisk hBand hCore hEnd hOff
  have hCarrier (z : ℂ) :
      z∈⋃ j, (CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R) j).closedSource →
      z∈carrier := by
    intro hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact mem_iUnion_of_mem (Sum.inl j) hj
  exact firstMode_endpoint_sorted_exists_ordinary_bank_of_chart_of_raw_analytic
    G F₁ F₂ n p a b u h R lam d ε ρ χ c ell tip D C hF hOrder hl hBand hOut X i hY hX hCont hOrd
    V hV hRaw hFib hContAng
    (fun z hz right he => hCarrier z (hZero z hz right he))

/-- Compatibility with the original short-model tube hypotheses. -/
theorem firstMode_endpoint_sorted_ordinary_banks_of_profile
    (G : D10ActualStoppedContour)
    (F₁ F₂ : Bool→ℂ→ℂ)
    (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ) (tip : Bool)
    {L : Bool→ℂ→ℂ} {dlo dhi : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (G.E tip).chart.tip (L tip) G.Q.R G.Q.S (dlo tip) (dhi tip) G.Q.K)
    (C : Chart G.Q (G.E tip).chart.tip (G.F tip) (F₁ tip) (F₂ tip) (D tip).Z (D tip).Z₁ (sideSign tip))
    (hF : ∀ z, G.F tip z=L tip (z-(G.E tip).chart.tip))
    (hOrder : d8ActualStoppedLensSeam G.E G.Q false≤d8ActualStoppedLensSeam G.E G.Q true)
    {l : ℂ} (hl : ‖l‖<G.Q.S)
    (hBand : if tip then d8ActualStoppedLensSeam G.E G.Q true<((D tip).Z l).im
             else ((D tip).Z l).im<d8ActualStoppedLensSeam G.E G.Q false)
    (hOut : ∀ e, (G.E e).ρ<‖(D tip).Z l-(G.E e).chart.tip‖)
    {m : ℕ} (X : Fin m→ℝ→ℝ) (i : Fin m) {lo hi : ℝ}
    (hY : ((D tip).Z l).im∈Ioo lo hi)
    (hX : ((D tip).Z l).re=X i ((D tip).Z l).im)
    (hCont : ∀ j, ContinuousOn (X j) (Ioo lo hi))
    (hOrd : ∀ t∈Ioo lo hi, StrictMono (fun j => X j t))
    (hZ : (D tip).Z = (G.E tip).chart.Z)
    (hρ : ρ ∈ Ioc 0 G.Q.ρmax) (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁) (hdhi : 0 < dhi tip)
    (hRad : (G.E tip).ρ = ρ)
    (Lip : Bool → Set ℂ)
    (hLip : ∀ bank, Lip bank =
      ((d8StoppedCollarCarrier G.E false bank ∪ d8StoppedCollarCarrier G.E true bank) ∪
        ⋃ j, (G.N bank j).closedSource))
    (hAxis : ∀ t ∈ Icc 0 G.Q.S, (G.E tip).chart.Z (-(t:ℂ)) ∈ CurvedRoot.curvedCut b χ)
    (stop : Bool → Bool → ℝ)
    (hStop : ∀ right, let s := stop tip right
      2*(G.Q.C₁*ρ) ≤ s ∧ s ≤ G.Q.S ∧
      ((D tip).Z (lensHorizontal (G.Q.c₁*ρ) (endpointLensUpper tip right) s)).im =
        d8ActualStoppedLensSeam G.E G.Q tip)
    (hCollar : ∀ t right, ((G.E t).collar (endpointLensUpper t right)).stop = G.Q.C₁*ρ)
    (hEntrance : ∀ right, let s := ((G.E tip).collar (endpointLensUpper tip right)).start
      0 ≤ s ∧ s ≤ G.Q.C₁*ρ ∧
      ‖(D tip).Z (lensRay (endpointLensUpper tip right) s)-(G.E tip).chart.tip‖ = ρ)
    (gL cMid gU : Bool → ℝ → ℝ) (lL rL u₀ u₁ : Bool → ℝ)
    (N : ∀ right, D8StoppedLipLabelCarriers (G.N right) (G.E false).chart.Z (G.E true).chart.Z
      ρ G.Q.c₁ G.Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right)
      (gL right) (cMid right) (gU right) (lL right) (rL right) (u₀ right) (u₁ right))
    (midData : ∀ right, D8LipMiddleData (gL right) (cMid right) (gU right)
      (lL right) (rL right) (u₀ right) (u₁ right))
    (hCore : ‖G.F tip ((D tip).Z l)‖ ≠ G.Q.C₁*ρ)
    (hEnd : ‖G.F tip ((D tip).Z l)‖ ≠ 2*(G.Q.C₁*ρ))
    (hOff : ∀ᶠ z in 𝓝 ((D tip).Z l), z ∉ curvedCut b χ)
    {M Xr L₀ η B K : ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L₀ η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hCenter : (G.E tip).chart.tip ∈ curvedCut b χ)
    (hRadius : G.Q.V*‖l‖ < M*ρ)
    (hCut : (D tip).Z l ∉ curvedCut b χ)
    (hRay : (D tip).Z l ∉ physicalUpwardRayCarrier a b)
    (hIm : ((D tip).Z l).im ≠ 0)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity n p a b d ε χ c)) :
    let w := (D tip).Z l
    let carrier := ⋃ z, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ z
    let side := fun west : Bool => {z : ℂ | if west then z.re<X i z.im else X i z.im<z.re}
    let H := firstModeStoppedH G n p a b u h R lam d ε ρ χ c ell
    (∀ z∈carrier, z.im∈Ioo lo hi → ∃ j, z.re=X j z.im) →
    ∀ west : Bool, ∃ B₀ : D8Row, ∀ k : Fin 2,
      Tendsto (fun z => (H z).ofLp k) (𝓝[side west] w) (𝓝 (B₀.ofLp k)) := by
  apply firstMode_endpoint_sorted_ordinary_banks_of_profile_of_raw_analytic G F₁ F₂ n p a b u h R lam d ε ρ χ c ell tip D C hF hOrder
    hl hBand hOut X i hY hX hCont hOrd hZ hρ hSmall hdhi hRad Lip hLip hAxis stop
    hStop hCollar hEntrance gL cMid gU lL rL u₀ u₁ N midData hCore hEnd hOff
  intro region k
  have hl' : l ∈ closedBall (0:ℂ) G.Q.S := by
    simpa only [mem_closedBall,dist_zero_right] using hl.le
  exact firstMode_endpoint_inverse_model_all_raw_branches_analytic
    (q:=n) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
    (D tip) C HS hCenter hl' hRadius hCut hRay hIm hd hu c ell hI region k

end
end Nuttall.DeficitII
