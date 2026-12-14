import Nuttall.DeficitIIFirstModeSignedKBankGauges
import Nuttall.DeficitIIFirstModeExteriorKLabels
import Nuttall.DeficitIIFirstModeOldKOuterCancellation

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot CurvedQuarterRoot
open Complex Set Filter MeasureTheory
open SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter HomogeneousRow
open scoped Topology
noncomputable section

set_option maxHeartbeats 2600000 in
/-- Actual common exterior banks of the same stopped row at an ordinary
old-cut point independently of a sorted band. In particular y may be
zero, provided it is not a seam height. -/
theorem firstMode_stopped_exterior_K_ordinary_banks
    (stop : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε Xr L η B K : ℝ}
    {χ χ₂ : ℝ → ℝ} {U V W : Set ℂ}
    {Lc F₁ F₂ : Bool → ℂ → ℂ} {dlo dhi : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate
      (stop.E tip).chart.tip (Lc tip) stop.Q.R stop.Q.S (dlo tip) (dhi tip) stop.Q.K)
    (C : ∀ tip, Chart stop.Q (stop.E tip).chart.tip (stop.F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (LensHorizontalOverlap.sideSign tip))
    (hZ : ∀ tip, (stop.E tip).chart.Z = (D tip).Z)
    (hTip : ∀ tip, (stop.E tip).chart.tip.im = LensHorizontalOverlap.sideSign tip*b)
    (hAxis : ∀ tip r, r ∈ Icc 0 stop.Q.S → (D tip).Z (-(r:ℂ)) ∈ curvedCut b χ)
    (c : Fin p → ℂ) (hu : 0 < u) (hh : 0 < h) (hd : 0 < d)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (hR : 2/R = 1+ε*(Real.log u+1-(9/4-2*Real.log 2)))
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U (firstModeLogDomain d) W)
    (hDX : ∀ s ∈ Ioo (-b) b, HasDerivAt χ (deriv χ s) s)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ s ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ₂ s) s)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hρ : 0 < ε^8) (hWidth : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hSeam : d8ActualStoppedLensSeam stop.E stop.Q false ≤ d8ActualStoppedLensSeam stop.E stop.Q true)
    {y : ℝ} (hy : y ∈ Ioo (-b) b)
    (hYL : y ≠ d8ActualStoppedLensSeam stop.E stop.Q false)
    (hYU : y ≠ d8ActualStoppedLensSeam stop.E stop.Q true) :
    let k := cartPoint (χ y) y
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH stop q p a b u h R lam d ε (ε^8) χ c ell
    let rail := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q (ε^8) χ
    (∀ tip : Bool, (stop.E tip).ρ < ‖k-(stop.E tip).chart.tip‖) →
    (y ∈ Ioo (d8ActualStoppedLensSeam stop.E stop.Q false) (d8ActualStoppedLensSeam stop.E stop.Q true) →
      ContinuousAt (rail false) y ∧ ContinuousAt (rail true) y ∧ rail false y < χ y ∧ χ y < rail true y) →
    ∃ v : Fin 2 → ℂ,
      Tendsto (fun z => (H z).ofLp) (𝓝[betweenCuts a b χ] k) (𝓝 v) ∧
      Tendsto (fun z => (H z).ofLp) (𝓝[rightPatch a b χ] k) (𝓝 v) := by
  intro k ell H rail hDisk hMid
  obtain ⟨hLW,hLE⟩ :=
    firstMode_exterior_K_outer_labels (a:=a) (ρ:=ε^8)
      stop D C hZ hTip hAxis HS.graph.graph_cont hρ hWidth hSeam hy hYL hYU hMid
  have hOpened := firstMode_K_opened_row_ordinary_core_jump
    (q:=q) (ε:=ε) (V:=firstModeLogDomain d) c HS hu hh hd ha hb₂
    hDegree hR hDX hDC hD₂ hI hy
  have hRaw := firstMode_K_outer_raw_common_banks
    (q:=q) (ε:=ε) (V:=firstModeLogDomain d) c ell HS hy hOpened
  exact firstMode_stopped_exterior_K_common_banks_of_labels (q:=q) (y:=y) (ε:=ε)
    stop c ell hDisk hLW hLE hRaw

end
end Nuttall.DeficitII
