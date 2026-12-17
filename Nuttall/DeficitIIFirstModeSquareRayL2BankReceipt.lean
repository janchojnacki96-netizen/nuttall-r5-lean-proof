import Nuttall.DeficitIIFirstModeSquareRayLocalProbeReceipt
import Nuttall.DeficitIIFirstModeD9PhysicalRayL2WholeLimits

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.JumpAlgebra

open scoped Topology Matrix Interval Interval BigOperators

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 3200000 in
/-- The actual ray whole-bank functions from D9 deliver the square-trim
receipt for the same points and oriented probes, with no assumed bank limits.
The normalized row decay also gives L² for that exact pair of banks. -/
theorem firstMode_square_ray_L2_local_probe_receipt_of_normalization
    {ν : Type*} {lProbe : Filter ν} [lProbe.NeBot]
    (probe : Bool→ν→ℝ) (hProbe : ∀ t, Tendsto (probe t) lProbe (𝓝[>] (0:ℝ)))
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K δ Kmax : ℝ}
    {χ : ℝ → ℝ} {U W : Set ℂ}
    {Lc F₁ F₂ : Bool → ℂ → ℂ}
    {dlo dhi : Bool → ℝ}
    (D : ∀ e,
      PhysicalEndpointInverseCertificate
        (G.E e).chart.tip (Lc e)
        G.Q.R G.Q.S (dlo e) (dhi e) G.Q.K)
    (C : ∀ e,
      Chart G.Q (G.E e).chart.tip
        (G.F e) (F₁ e) (F₂ e)
        (D e).Z (D e).Z₁ (sideSign e))
    (hZ : ∀ e, (G.E e).chart.Z=(D e).Z)
    (hTip : ∀ e,
      (G.E e).chart.tip=
        cartPoint a (if e then b else -b))
    (hRad : ∀ e, (G.E e).ρ=ε^8)
    (hOut : ∀ e, (G.E e).o=if e then I else -I)
    (hρ : ε^8∈Ioc 0 G.Q.ρmax)
    (hSmall : 2*G.Q.c₁≤G.Q.C₁)
    (hPad :
      G.Q.V*(G.Q.c₁*ε^8)≤d8AxisFixedWidth G.Q)
    (hWidth : G.Q.c₁*ε^8≤(G.Q.t₁-G.Q.t₀)/2)
    (hOrder :
      d8ActualStoppedLensSeam G.E G.Q false≤
      d8ActualStoppedLensSeam G.E G.Q true)
    (c : Fin p → ℂ)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U
      (firstModeLogDomain d) W)
    (hu : 0<u) (hh : 0<h) (hd : 0<d)
    (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hR : 2/R=1+ε*(Real.log u+1-
      (9/4-2*Real.log 2)))
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (tip : Bool)
    (src : D8StoppedArcIndex G.E G.N G.R)
    (hParent :
      src.1=Sum.inl (tip,Sum.inr none))
    (circle : Bool → ℝ)
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (hAxis : ∀ (tip : Bool) t,
      t ∈ Icc 0 G.Q.S →
        (G.E tip).chart.Z (-(t:ℂ)) ∈
          curvedCut b χ)
    (HK : PhysicalCutGeometry
      a δ Kmax (curvedCut b χ))
    (hMid :
      ∀ y ∈ Icc
        (d8ActualStoppedLensSeam G.E G.Q false)
        (d8ActualStoppedLensSeam G.E G.Q true),
        y ∈ Icc (-b) b ∧
        ∀ bank : Bool,
          |d8ActualStoppedLensMiddleAbscissa
            G.E G.Q (ε^8) χ bank y-χ y| ≤
              (max (G.Q.c₁/G.Q.m) 1)*ε^8)
    (hNormalized :
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ᶠ z : ℂ in cocompact ℂ,
          z ∉ range (physicalMomentPoint a b χ) →
          ‖(firstModeNormalizedRow
            q p a b u h R lam d ε χ c (upperVerticalGConstant a u h R lam ε) z).1‖
              ≤ C₀/‖z‖ ∧
          ‖(firstModeNormalizedRow
            q p a b u h R lam d ε χ c (upperVerticalGConstant a u h R lam ε) z).2‖
              ≤ C₀/‖z‖)
    {n : ℕ} (Y : Fin (n+2) → ℝ) (T : ℝ)
    (P : D8StoppedSquareBandCoordinates G.E G.N G.R Y T
      (⋃ j, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ j))
    (bands : Set (ℝ×ℝ)) (bandOf : Fin (n+1) ≃ bands)
    (hBand : ∀ i, (bandOf i).1 = (Y i.castSucc,Y i.succ))
    (rows : ∀ e : bands, ∀ j : D8AugmentedHeightParent G.E G.N G.R,
      D8HeightBandArcRows (d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ j) e.1.1 e.1.2)
    (ord : ∀ i, Fin (P.m i) ≃ Sigma (fun j => Fin (rows (bandOf i) j).count))
    (hLabels : ∀ i e, P.label i e = (ord i e).1)
    (hCoords : ∀ i e t, P.X i e.castSucc.succ t = (rows (bandOf i) (ord i e).1).X (ord i e).2 t)
    (band : Fin (n+1)) (edge : Fin (P.m band))
    (hLabel : P.label band edge = Sum.inl src)
    (hSort : StrictMono Y)
    (marks : Finset ℝ) (hCalendar : Set.range Y = ({-T,T}:Set ℝ) ∪ (marks : Set ℝ))
    (hRay : ((G.E tip).outRay 0).im ∈ marks) :
    let A :=
      CauchyPhysicalNativeCells.physicalSource
        (d8StoppedArcParents G.E G.N G.R) src

    let orient :=
      d8StoppedContourOrientation circle
        (fun _ => d8StoppedLipParent_direction)
        src.1

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let H := firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell

    let mid := edge.castSucc.succ

    ∀ (inv : ℝ → ℝ) {l r α β : ℝ},
    Y band.castSucc < α → α ≤ β → β < Y band.succ →
    (StrictMonoOn (fun s => (A.point s).im) (Icc l r) ∨
      StrictAntiOn (fun s => (A.point s).im) (Icc l r)) →
    (∀ y ∈ Ioo (Y band.castSucc) (Y band.succ),
      inv y ∈ Ioo l r ∧ (A.point (inv y)).im = y ∧
      A.point (inv y) = cartPoint (P.X band mid y) y ∧ inv y ∈ A.support) →
    let Δ := fun s => firstModeVerticalDelta (q:ℝ) a b u h R lam d ε
      (sideSign tip) χ (ε^8+s)
    let plus := fun s v => H (openedLipPhysicalNormal (A.point s) (A.tangent s) orient (probe true v))
    let minus := fun s v => H (openedLipPhysicalNormal (A.point s) (A.tangent s) (-orient) (probe false v))
    let S₀ := uIoc (min (inv α) (inv β)) (max (inv α) (inv β))
    let μ := (volume : Measure ℝ).restrict A.support
    AEStronglyMeasurable Δ μ ∧ ∃ Bp Bm : ℝ → D8Row,
      MemLp Bp 2 μ ∧ MemLp Bm 2 μ ∧
      (∀ s : ℝ, 0 < s →
        Bp s = d8RowMul (Bm s) (1 + Δ s) ∧
        Tendsto (plus s) lProbe (𝓝 (Bp s)) ∧ Tendsto (minus s) lProbe (𝓝 (Bm s))) ∧
      orient ≠ 0 ∧
      (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S₀ →
        Bp s = d8RowMul (Bm s) (1 + Δ s)) ∧
      (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S₀ → ∀ k : Fin 2,
        Tendsto (fun v => (plus s v).ofLp k) lProbe (𝓝 ((Bp s).ofLp k)) ∧
        Tendsto (fun v => (minus s v).ofLp k) lProbe (𝓝 ((Bm s).ofLp k))) := by
  intro A orient ell H mid inv l r α β hα hαβ hβ hMono hInv Δ plus minus S₀ μ
  let j := c61RayIndex G tip
  have hj : j.1 = src.1 := (show j.1 = Sum.inl (tip,Sum.inr none) from rfl).trans hParent.symm
  have hA : A = (G.E tip).analyticSource (Sum.inr none) := by
    change CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents G.E G.N G.R) src = _
    rcases src with ⟨parent,child⟩
    change parent = Sum.inl (tip,Sum.inr none) at hParent
    subst parent
    rfl
  have hCan : d10StoppedSource G.E G.N G.R j = A :=
    (show d10StoppedSource G.E G.N G.R j = (G.E tip).analyticSource (Sum.inr none) from rfl).trans hA.symm
  have hOri : d8StoppedContourOrientation circle
      (fun _ => d8StoppedLipParent_direction) j.1 = orient :=
    congrArg (d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction)) hj
  have hμ : (volume : Measure ℝ).restrict (firstModeNativeSource G j).support = μ := by
    change (volume : Measure ℝ).restrict (d10StoppedSource G.E G.N G.R j).support = _
    rw [hCan]
  obtain ⟨hΔ,Bp,Bm,hBp,hBm,hWhole⟩ := firstMode_native_ray_L2_whole_banks_of_normalized_row_decay (q:=q) (h:=h) (R:=R) (lam:=lam)
    G D C hZ hTip hRad hOut hρ hSmall hPad hWidth hOrder c HS hu hh hd ha hb₂
    hDegree hR hI tip circle κ hκ hAxis HK hMid hNormalized
  change AEStronglyMeasurable Δ ((volume : Measure ℝ).restrict (firstModeNativeSource G j).support) at hΔ
  change MemLp Bp 2 ((volume : Measure ℝ).restrict (firstModeNativeSource G j).support) at hBp
  change MemLp Bm 2 ((volume : Measure ℝ).restrict (firstModeNativeSource G j).support) at hBm
  rw [hμ] at hΔ hBp hBm
  have hBanks (s : ℝ) (hs : 0 < s) :
      Bp s = d8RowMul (Bm s) (1 + Δ s) ∧
      Tendsto (plus s) lProbe (𝓝 (Bp s)) ∧ Tendsto (minus s) lProbe (𝓝 (Bm s)) := by
    obtain ⟨hJump,hP,hM⟩ := hWhole s hs
    refine ⟨hJump,?_,?_⟩
    · change Tendsto (fun v => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
        1 v j s)) (𝓝[>] (0:ℝ)) (𝓝 (Bp s)) at hP
      simpa only [plus,d10StoppedProbe,d10StoppedOrientation,hCan,hOri,
        openedLipPhysicalNormal,mul_one,Function.comp_def] using hP.comp (hProbe true)
    · change Tendsto (fun v => H (d10StoppedProbe circle (fun _ => d8StoppedLipParent_direction)
        (-1) v j s)) (𝓝[>] (0:ℝ)) (𝓝 (Bm s)) at hM
      simpa only [minus,d10StoppedProbe,d10StoppedOrientation,hCan,hOri,
        openedLipPhysicalNormal,mul_neg_one,Function.comp_def] using hM.comp (hProbe false)
  have hSelected (y : ℝ) (hy : y ∈ Ioo (Y band.castSucc) (Y band.succ)) :
      Tendsto (plus (inv y)) lProbe (𝓝 (Bp (inv y))) ∧
      Tendsto (minus (inv y)) lProbe (𝓝 (Bm (inv y))) := by
    obtain ⟨_,hY,_,hS⟩ := hInv y hy
    have hS' : inv y ∈ (G.E tip).support (Sum.inr none) :=
      (G.E tip).analyticSource_support (Sum.inr none) ▸ (hA ▸ hS)
    change 0 < inv y at hS'
    exact (hBanks (inv y) hS').2
  exact ⟨hΔ,Bp,Bm,hBp,hBm,hBanks,firstMode_square_ray_local_probe_receipt_of_selected_banks
    (q:=q) (h:=h) (R:=R) (lam:=lam) probe hProbe
    G D C hZ hTip hRad hOut hρ hSmall hPad hWidth hOrder c HS hu hh hd ha hb₂
    hDegree hR hI tip src hParent circle Y T P bands bandOf hBand rows ord hLabels hCoords band edge
    hLabel hSort marks hCalendar hRay inv Bp Bm hα hαβ hβ hMono hInv hSelected⟩

end
end Nuttall.DeficitII
