import Nuttall.DeficitIIFirstModeExteriorKOrdinaryBanks
import Nuttall.DeficitIIFirstModeExteriorKSeamLabels

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar CurvedRoot CurvedQuarterRoot LensHorizontalOverlap
open Complex Set Filter MeasureTheory
open SzegoLocalTubeBound LowerEndpointGraph PhysicalPhaseAdapter HomogeneousRow
open scoped Topology
noncomputable section

set_option maxHeartbeats 3200000 in
/-- The actual literal exterior row has common banks on the old cut
also at either splice height. The analytic cancellation is the
original raw-bank identity; only the selector on the splice is new. -/
theorem firstMode_stopped_exterior_K_all_banks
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
    (hρ : ε^8 ∈ Ioc 0 stop.Q.ρmax) (hWidth : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hTiny : stop.Q.V*(2*(stop.Q.C₁*ε^8)) < stop.Q.my*stop.Q.t₀)
    (hOffset : stop.Q.V*(stop.Q.c₁*ε^8)+stop.Q.V*((stop.Q.V*(stop.Q.c₁*ε^8))/stop.Q.my) ≤ stop.Q.η)
    (hCentral :
      ((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im+4*d8AxisFixedWidth stop.Q <
        -((d8ConjugateChartFn (stop.E true).chart.Z) (-(stop.Q.t₀:ℂ))).im-4*d8AxisFixedWidth stop.Q)
    (hSeam : d8ActualStoppedLensSeam stop.E stop.Q false < d8ActualStoppedLensSeam stop.E stop.Q true)
    {y : ℝ} (hy : y ∈ Ioo (-b) b) :
    let k := cartPoint (χ y) y
    let ell := upperVerticalGConstant a u h R lam ε
    let H := firstModeStoppedH stop q p a b u h R lam d ε (ε^8) χ c ell
    let rail := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q (ε^8) χ
    (∀ tip : Bool, (stop.E tip).ρ < ‖k-(stop.E tip).chart.tip‖) →
    (y ∈ Icc (d8ActualStoppedLensSeam stop.E stop.Q false) (d8ActualStoppedLensSeam stop.E stop.Q true) →
      ContinuousAt (rail false) y ∧ ContinuousAt (rail true) y ∧ rail false y < χ y ∧ χ y < rail true y) →
    ∃ v : Fin 2 → ℂ,
      Tendsto (fun z => (H z).ofLp) (𝓝[betweenCuts a b χ] k) (𝓝 v) ∧
      Tendsto (fun z => (H z).ofLp) (𝓝[rightPatch a b χ] k) (𝓝 v) := by
  intro k ell H rail hDisk hMid
  have axes (t : Bool) (v : ℝ) (hv : v ∈ Icc stop.Q.t₀ stop.Q.t₁) :
      graphPoint χ ((stop.E t).chart.Z (-(v:ℂ))).im = (stop.E t).chart.Z (-(v:ℂ)) := by
    have hk := hAxis t v ⟨stop.Q.t₀_pos.le.trans hv.1,hv.2.trans stop.Q.t₁_lt_S.le⟩
    rw [← hZ t] at hk
    change ((stop.E t).chart.Z (-(v:ℂ))).im ∈ Icc (-b) b ∧
      ((stop.E t).chart.Z (-(v:ℂ))).re = χ ((stop.E t).chart.Z (-(v:ℂ))).im at hk
    apply Complex.ext
    · simp [graphPoint,cartPoint_re,hk.2]
    · simp [graphPoint,cartPoint_im]
  have C' (t : Bool) : Chart stop.Q (stop.E t).chart.tip (stop.F t) (F₁ t) (F₂ t)
      (stop.E t).chart.Z ((D t).Z₁) (sideSign t) := by
    rw [hZ t]
    exact C t
  have atSeam (t : Bool) (ht : y = d8ActualStoppedLensSeam stop.E stop.Q t)
      (hyS : y ∈ Icc (d8ActualStoppedLensSeam stop.E stop.Q false)
        (d8ActualStoppedLensSeam stop.E stop.Q true)) :
      ∃ v : Fin 2 → ℂ,
        Tendsto (fun z => (H z).ofLp) (𝓝[betweenCuts a b χ] k) (𝓝 v) ∧
        Tendsto (fun z => (H z).ofLp) (𝓝[rightPatch a b χ] k) (𝓝 v) := by
    obtain ⟨h0,h1,h2,h3⟩ := hMid hyS
    obtain ⟨hw,he⟩ :=
      firstMode_exterior_K_seam_outer_labels (a:=a) (b:=b) (ρ:=ε^8)
        stop F₁ F₂ (fun t => (D t).Z₁) t ht C' axes hρ hWidth hTiny hOffset hCentral hSeam h0 h1 h2 h3
    have hOpened := firstMode_K_opened_row_ordinary_core_jump
      (q:=q) (ε:=ε) (V:=firstModeLogDomain d) c HS hu hh hd ha hb₂
      hDegree hR hDX hDC hD₂ hI hy
    have hRaw := firstMode_K_outer_raw_common_banks
      (q:=q) (ε:=ε) (V:=firstModeLogDomain d) c ell HS hy hOpened
    exact firstMode_stopped_exterior_K_common_banks_of_labels (q:=q) (y:=y) (ε:=ε)
      stop c ell hDisk hw he hRaw
  by_cases hL : y = d8ActualStoppedLensSeam stop.E stop.Q false
  · exact atSeam false hL (by rw [hL]; exact ⟨le_rfl,hSeam.le⟩)
  by_cases hU : y = d8ActualStoppedLensSeam stop.E stop.Q true
  · exact atSeam true hU (by rw [hU]; exact ⟨hSeam.le,le_rfl⟩)
  exact firstMode_stopped_exterior_K_ordinary_banks (V:=firstModeLogDomain d) stop D C hZ hTip hAxis c hu hh hd ha hb₂
    hDegree hR HS hDX hDC hD₂ hI hρ.1 hWidth hSeam.le hy hL hU hDisk (fun hy' => hMid (Ioo_subset_Icc_self hy'))

end
end Nuttall.DeficitII
