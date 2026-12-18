import Nuttall.DeficitIIFirstModeEndpointOrdinaryBanksFromProfile
import Nuttall.DeficitIActualStoppedHGrowingPhysicalHeightAtlases

namespace Nuttall.DeficitII
open Complex Set Filter Metric MeasureTheory Nuttall.DeficitI CurvedRoot TruncatedDeformation
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensHorizontalOverlap
open PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

/-- Ordinary banks on the actual sorted edge of the square. The wider transverse model tube can provide the logarithm admission directly, without bounding the full endpoint displacement. -/
theorem firstMode_endpoint_ordinary_banks_on_square_from_log_domain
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
    {nBand : ℕ} {Y : Fin (nBand+2) → ℝ} {T y : ℝ}
    (P : D8StoppedSquareBandCoordinates G.E G.N G.R Y T
      (⋃ z, d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b χ z))
    (band : Fin (nBand+1)) (edge : Fin (P.m band))
    (hy : y ∈ Ioo (Y band.castSucc) (Y band.succ))
    (hPoint : (D tip).Z l = cartPoint (P.X band edge.castSucc.succ y) y)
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
    (hDom : (D tip).Z l ∈ firstModeLogDomain d)
    (hSource : (D tip).Z l ∉ range (physicalMomentPoint a b χ))
    (hIm : ((D tip).Z l).im ≠ 0)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity n p a b d ε χ c)) :
    let w := cartPoint (P.X band edge.castSucc.succ y) y
    let H := firstModeStoppedH G n p a b u h R lam d ε ρ χ c ell
    ∀ k : Fin 2, ∃ west east : ℂ,
      Tendsto (fun z => (H z).ofLp k)
        (𝓝[{z : ℂ | z.re < P.X band edge.castSucc.succ z.im}] w) (𝓝 west) ∧
      Tendsto (fun z => (H z).ofLp k)
        (𝓝[{z : ℂ | P.X band edge.castSucc.succ z.im < z.re}] w) (𝓝 east) := by
  intro w H k
  have hY : ((D tip).Z l).im ∈ Ioo (Y band.castSucc) (Y band.succ) := by
    rw [hPoint,cartPoint_im]
    exact hy
  have hX : ((D tip).Z l).re = P.X band edge.castSucc.succ ((D tip).Z l).im := by
    rw [hPoint,cartPoint_re,cartPoint_im]
  have hCont (j : Fin (P.m band+2)) : ContinuousOn (P.X band j) (Ioo (Y band.castSucc) (Y band.succ)) :=
    fun t ht => (P.jets band j t ht).1.continuousAt.continuousWithinAt
  have hRaw (region : Option Bool) (k₀ : Fin 2) :
      AnalyticAt ℂ (fun z => (firstModeLipRawRow n p a b u h R lam d ε χ c ell region z).ofLp k₀)
        ((D tip).Z l) :=
    firstModeLipRawRow_analyticAt_signed (q:=n) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      HS hd hu c ell region hI hSource hIm (Or.inr hDom) k₀
  have hBoth := firstMode_endpoint_sorted_ordinary_banks_of_profile_of_raw_analytic
    G F₁ F₂ n p a b u h R lam d ε ρ χ c ell tip D C hF hOrder
    hl hBand hOut (P.X band) edge.castSucc.succ hY hX hCont (P.strict band)
    hZ hρ hSmall hdhi hRad Lip hLip hAxis stop hStop hCollar hEntrance
    gL cMid gU lL rL u₀ u₁ N midData hCore hEnd hOff hRaw (P.fibres band)
  obtain ⟨west,hw⟩ := hBoth true
  obtain ⟨east,he⟩ := hBoth false
  refine ⟨west.ofLp k,east.ofLp k,?_,?_⟩
  · simpa [hPoint,w,H] using hw k
  · simpa [hPoint,w,H] using he k

end
end Nuttall.DeficitII
