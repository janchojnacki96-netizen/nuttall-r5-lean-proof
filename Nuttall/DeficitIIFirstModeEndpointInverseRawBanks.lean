import Nuttall.DeficitIIFirstModeEndpointOrdinaryAnalytic
import Nuttall.DeficitIActualStoppedEndpointSortedBothOrdinaryBanks

namespace Nuttall.DeficitII
open Complex Set Filter Metric Nuttall.DeficitI
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensEndpointActualExit LensHorizontalOverlap
open PhysicalPhaseAdapter
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
theorem firstModeStoppedH_eventually_eq_endpointRaw_of_inverseModel
    (G : D10ActualStoppedContour)
    (G.F₁ G.F₂ : Bool → ℂ→ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ) (tip : Bool)
    {Lc : ℂ→ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (G.E tip).chart.tip Lc G.Q.R G.Q.S dlo dhi G.Q.K)
    (C : Chart G.Q (G.E tip).chart.tip (G.F tip) (G.F₁ tip) (G.F₂ tip) D.Z D.Z₁ (sideSign tip))
    (hF : ∀ z, G.F tip z=Lc (z-(G.E tip).chart.tip))
    (hOrder : d8ActualStoppedLensSeam G.E G.Q false≤d8ActualStoppedLensSeam G.E G.Q true)
    {l : ℂ} (hl : ‖l‖<G.Q.S)
    (hBand : if tip then d8ActualStoppedLensSeam G.E G.Q true<(D.Z l).im
             else (D.Z l).im<d8ActualStoppedLensSeam G.E G.Q false)
    (hOut : ∀ e, (G.E e).ρ<‖D.Z l-(G.E e).chart.tip‖) :
    firstModeStoppedH G n p a b u h R lam d ε ρ χ c ell =ᶠ[𝓝 (D.Z l)]
      (fun z => firstModeLipRawRow n p a b u h R lam d ε χ c ell
        (endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ G.Q.c₁ G.Q.C₁) (G.F tip z)) z) := by
  let v := D.Z l
  have hL : l∈closedBall (0:ℂ) G.Q.S := by
    simpa only [mem_closedBall,dist_zero_right] using hl.le
  obtain ⟨hB,hInverse⟩ := D.right l hL
  have hMetric : ‖v-(G.E tip).chart.tip‖<G.Q.R := by
    simpa only [mem_ball,dist_eq_norm] using hB
  have hModel : G.F tip v=l := (hF v).trans hInverse
  have hContF : ContinuousAt (G.F tip) v := ((C.forward v (ball_subset_closedBall hB)).1).continuousAt
  have hFS : ∀ᶠ z in 𝓝 v, ‖G.F tip z‖<G.Q.S :=
    hContF.norm.tendsto.eventually (Iio_mem_nhds (hModel.symm ▸ hl))
  have hRcont (e : Bool) : Continuous (fun z : ℂ => ‖z-(G.E e).chart.tip‖) :=
    (continuous_id.sub continuous_const).norm
  have hRB : ∀ᶠ z in 𝓝 v, ‖z-(G.E tip).chart.tip‖<G.Q.R :=
    (hRcont tip).continuousAt.tendsto.eventually (Iio_mem_nhds hMetric)
  have hBeyond (e : Bool) : ∀ᶠ z in 𝓝 v, (G.E e).ρ<‖z-(G.E e).chart.tip‖ :=
    (hRcont e).continuousAt.tendsto.eventually (Ioi_mem_nhds (hOut e))
  have hBandN : ∀ᶠ z : ℂ in 𝓝 v,
      if tip then d8ActualStoppedLensSeam G.E G.Q true<z.im
      else z.im<d8ActualStoppedLensSeam G.E G.Q false := by
    cases tip
    · exact Complex.continuous_im.continuousAt.tendsto.eventually (Iio_mem_nhds hBand)
    · exact Complex.continuous_im.continuousAt.tendsto.eventually (Ioi_mem_nhds hBand)
  filter_upwards [hBeyond false,hBeyond true,hBandN,hRB,hFS] with z hzL hzU hzB hzR hzS
  have hzOut (e : Bool) : (G.E e).ρ≤‖z-(G.E e).chart.tip‖ := by
    cases e
    · exact hzL.le
    · exact hzU.le
  rw [firstModeStoppedH_outer G n p a b u h R lam d ε ρ χ c ell hzOut,
    d8ActualStoppedOuterLensLabel_endpoint G.E G.Q G.F ρ χ tip hOrder hzB ⟨hzR,hzS⟩]

/-- Transport the exact endpoint angular banks to the first-mode stopped row
on the same sorted graph. No equality to a fixed branch on a whole side is
assumed: the ordinary side follows from the actual angular probes. -/
theorem firstMode_actual_stopped_endpoint_sorted_both_ordinary_banks
    (G : D10ActualStoppedContour)
    (G.F₁ G.F₂ : Bool→ℂ→ℂ)
    (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ) (tip : Bool)
    {L : Bool→ℂ→ℂ} {dlo dhi : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (G.E tip).chart.tip (L tip) G.Q.R G.Q.S (dlo tip) (dhi tip) G.Q.K)
    (C : Chart G.Q (G.E tip).chart.tip (G.F tip) (G.F₁ tip) (G.F₂ tip) (D tip).Z (D tip).Z₁ (sideSign tip))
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
    (U : Set ℂ) (hU : U∈𝓝 ((D tip).Z l))
    (normal : Bool→ℝ→ℂ) (label : Bool→Option Bool) :
    let w := (D tip).Z l
    let θ := lensTurnAngleAtSq ρ G.Q.c₁ G.Q.C₁
    let carrier := ⋃ z, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ z
    let side := fun west : Bool => {z : ℂ | if west then z.re<X i z.im else X i z.im<z.re}
    let H := firstModeStoppedH G n p a b u h R lam d ε ρ χ c ell
    let Raw := fun k => firstModeLipRawRow n p a b u h R lam d ε χ c ell (label k)
    (∀ z∈carrier, z.im∈Ioo lo hi → ∃ j, z.re=X j z.im) →
    (∀ z∈U, ContinuousAt (fun v => (G.F tip v).arg) z ∧
            ContinuousAt (fun v => θ (‖G.F tip v‖^2)) z) →
    (∀ z∈U, ∀ right : Bool,
      (G.F tip z).arg=endpointSignedLipAngle tip right θ (‖G.F tip z‖^2) → z∈carrier) →
    (∀ k : Bool, Tendsto (normal k) (𝓝[>] (0:ℝ)) (𝓝[side k] w)) →
    (∀ k : Bool, ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      endpointTwoLipAngularRegion tip θ (G.F tip (normal k t))=label k) →
    (∀ k : Bool, ∀ j : Fin 2, ContinuousAt (fun z => (Raw k z).ofLp j) w) →
    ∀ k : Bool, ∀ j : Fin 2, Tendsto (fun z => (H z).ofLp j)
      (𝓝[side k] w) (𝓝 ((Raw k w).ofLp j)) := by
  intro w θ carrier side H Raw hFib hAna hZero hN hLabel hRaw k j
  have hActual := d8ActualStoppedH_eventually_eq_endpointRaw_of_inverseModel G.E G.Q G.F G.F₁ G.F₂
    n p a b u h R lam d ε ρ χ c ell tip (D tip) C hF hOrder hl hBand hOut
  have hLabelS := actual_stopped_endpoint_angular_label_on_strict_sorted_side
    G.E G.Q G.F G.N G.R D G.Q.C₁ b ρ χ tip k X i hY hX hCont hOrd U hU (normal k) (label k)
    hFib hAna hZero (hN k) (hLabel k)
  have hEq : (fun z => (Raw k z).ofLp j) =ᶠ[𝓝[side k] w] (fun z => (H z).ofLp j) := by
    filter_upwards [hActual.filter_mono (nhdsWithin_le_nhds (s:=side k)),hLabelS] with z hz hzL
    change H z = firstModeLipRawRow n p a b u h R lam d ε χ c ell
      (endpointTwoLipAngularRegion tip θ (G.F tip z)) z at hz
    rw [hzL] at hz
    exact (congrArg (fun v : D8Row => v.ofLp j) hz).symm
  exact ((hRaw k j).tendsto.mono_left nhdsWithin_le_nhds).congr' hEq

end
end Nuttall.DeficitII
