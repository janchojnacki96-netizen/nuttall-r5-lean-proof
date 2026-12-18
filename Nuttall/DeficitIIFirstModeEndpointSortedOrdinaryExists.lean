import Nuttall.DeficitIIFirstModeEndpointInverseRawBanks
import Nuttall.DeficitIIFirstModeEndpointInverseRawAnalytic

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI CurvedRoot
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
open PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Each ordinary side of a regular actual endpoint chart has a bank limit.
The exact signed label is not needed for this existence claim; no particular
normal samples or assumed raw continuity are needed. -/
theorem firstMode_endpoint_sorted_exists_ordinary_bank_of_chart_of_raw_analytic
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
    (U : Set ℂ) (hU : U∈𝓝 ((D tip).Z l))
    (hRaw : ∀ (region : Option Bool) (k : Fin 2),
      AnalyticAt ℂ (fun z =>
        (firstModeLipRawRow n p a b u h R lam d ε χ c ell region z).ofLp k) ((D tip).Z l)) :
    let w := (D tip).Z l
    let θ := lensTurnAngleAtSq ρ G.Q.c₁ G.Q.C₁
    let carrier := ⋃ z, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ z
    let side := fun west : Bool => {z : ℂ | if west then z.re<X i z.im else X i z.im<z.re}
    let H := firstModeStoppedH G n p a b u h R lam d ε ρ χ c ell
    (∀ z∈carrier, z.im∈Ioo lo hi → ∃ j, z.re=X j z.im) →
    (∀ z∈U, ContinuousAt (fun v => (G.F tip v).arg) z ∧
            ContinuousAt (fun v => θ (‖G.F tip v‖^2)) z) →
    (∀ z∈U, ∀ right : Bool,
      (G.F tip z).arg=endpointSignedLipAngle tip right θ (‖G.F tip z‖^2) → z∈carrier) →
    ∀ west : Bool, ∃ B₀ : D8Row, ∀ k : Fin 2,
      Tendsto (fun z => (H z).ofLp k) (𝓝[side west] w) (𝓝 (B₀.ofLp k)) := by
  intro w θ carrier side H hFib hContAngle hZero west
  obtain ⟨region,hLabel⟩ := actual_stopped_endpoint_angular_label_exists_on_strict_sorted_side
    G.E G.Q G.F G.N G.R D G.Q.C₁ b ρ χ tip west X i hY hX hCont hOrd U hU hFib hContAngle hZero
  have hActual := firstModeStoppedH_eventually_eq_endpointRaw_of_inverseModel G F₁ F₂
    n p a b u h R lam d ε ρ χ c ell tip (D tip) C hF hOrder hl hBand hOut
  let Raw := firstModeLipRawRow n p a b u h R lam d ε χ c ell region
  refine ⟨Raw w,?_⟩
  intro k
  have hA := hRaw region k
  have hEq : (fun z => (Raw z).ofLp k) =ᶠ[𝓝[side west] w] (fun z => (H z).ofLp k) := by
    filter_upwards [hActual.filter_mono (nhdsWithin_le_nhds (s:=side west)),hLabel] with z hz hzL
    change H z = firstModeLipRawRow n p a b u h R lam d ε χ c ell
      (endpointTwoLipAngularRegion tip θ (G.F tip z)) z at hz
    rw [hzL] at hz
    exact (congrArg (fun v : D8Row => v.ofLp k) hz).symm
  exact (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq

/-- The previous short-model tube version is a specialization. -/
theorem firstMode_endpoint_sorted_exists_ordinary_bank_of_chart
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
    (U : Set ℂ) (hU : U∈𝓝 ((D tip).Z l))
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
    let θ := lensTurnAngleAtSq ρ G.Q.c₁ G.Q.C₁
    let carrier := ⋃ z, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ z
    let side := fun west : Bool => {z : ℂ | if west then z.re<X i z.im else X i z.im<z.re}
    let H := firstModeStoppedH G n p a b u h R lam d ε ρ χ c ell
    (∀ z∈carrier, z.im∈Ioo lo hi → ∃ j, z.re=X j z.im) →
    (∀ z∈U, ContinuousAt (fun v => (G.F tip v).arg) z ∧
            ContinuousAt (fun v => θ (‖G.F tip v‖^2)) z) →
    (∀ z∈U, ∀ right : Bool,
      (G.F tip z).arg=endpointSignedLipAngle tip right θ (‖G.F tip z‖^2) → z∈carrier) →
    ∀ west : Bool, ∃ B₀ : D8Row, ∀ k : Fin 2,
      Tendsto (fun z => (H z).ofLp k) (𝓝[side west] w) (𝓝 (B₀.ofLp k)) := by
  apply firstMode_endpoint_sorted_exists_ordinary_bank_of_chart_of_raw_analytic G F₁ F₂ n p a b u h R lam d ε ρ χ c ell tip D C hF hOrder
    hl hBand hOut X i hY hX hCont hOrd U hU
  intro region k
  have hl' : l ∈ closedBall (0:ℂ) G.Q.S := by
    simpa only [mem_closedBall,dist_zero_right] using hl.le
  exact firstMode_endpoint_inverse_model_all_raw_branches_analytic
    (q:=n) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
    (D tip) C HS hCenter hl' hRadius hCut hRay hIm hd hu c ell hI region k

end
end Nuttall.DeficitII
