import Nuttall.DeficitIIFirstModeMiddleAnalytic
import Nuttall.DeficitICauchyActualStoppedHRealMiddleBand
import Mathlib.Tactic

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensCommonCollar LensPhysicalOrientation CurvedRoot
open Complex Set Filter MeasureTheory Metric
open SzegoLocalTubeBound LowerEndpointGraph PhysicalCutClearance PhysicalPhaseAdapter HomogeneousRow
open scoped Topology
noncomputable section

set_option maxHeartbeats 3200000 in
/-- Pointwise analyticity through height zero, not just continuity of
the integrated horizontal flux. The original source and the actual
opened rails are excluded, with the same positive central panel. -/
theorem firstMode_stopped_H_analyticAt_real_off_middle_cuts
    (stop : D10ActualStoppedContour)
    {q p : ℕ} (c : Fin p → ℂ)
    {a b u h R lam d ε Xr ρ L η B Gcap S : ℝ} {χ : ℝ → ℝ} {W : Set ℂ}
    {FU₁ FU₂ ZU₁ FL₁ FL₂ ZL₁ : ℂ → ℂ}
    (DU : Chart stop.Q (stop.E true).chart.tip (stop.F true) FU₁ FU₂ (stop.E true).chart.Z ZU₁ 1)
    (DL : Chart stop.Q (stop.E false).chart.tip (stop.F false) FL₁ FL₂ (stop.E false).chart.Z ZL₁ (-1))
    (hCenter : ∀ tip, (stop.E tip).chart.tip.im = if tip then b else -b)
    (hRadius : ∀ tip, (stop.E tip).ρ = ρ)
    (hDepth : stop.Q.V*stop.Q.S ≤ b) (hρb : ρ < b) (hρ : 0 < ρ) (hS : ρ < S)
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (hCross : 0 < χ 0-ρ)
    (ha : a = u-h) (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (hLeft : a < χ 0-ρ)
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ)
      (firstModeLog d) (physicalCutTube (curvedCut b χ) S) (firstModeLogDomain d) W)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    {w : ℂ} (hw : w.im = 0)
    (hOff : w ∉ range (physicalMomentPoint a b χ))
    (hLo : w.re ≠ χ 0-ρ) (hHi : w.re ≠ χ 0+ρ) (ell : ℂ) (j : Fin 2) :
    AnalyticAt ℂ (fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  have hb : 0 < b := hρ.trans hρb
  have hχ0 := (HS.graph.graph_cont 0 ⟨(neg_lt_zero.mpr hb).le,hb.le⟩).continuousAt
    (Icc_mem_nhds (neg_lt_zero.mpr hb) hb)
  obtain ⟨e,he,hBand,_,_,_⟩ := d8ActualStoppedH_exists_real_middle_flux_band
    (b:=b) (p:=I) (frameL:=χ 0-ρ-1) (frameR:=χ 0+ρ+1)
    stop.E stop.Q DU DL (hCenter true) (hCenter false) hDepth hρb
    hχ0 hLeft (by linarith) (by linarith) (by simp)
  have he0 : (0:ℝ) ∈ Icc (-e) e := ⟨(neg_nonpos.mpr he.le),he.le⟩
  have hb0 := hBand he0
  have hwidth := (d8AxisFixedWidth_admissible stop.Q).1
  have hMid : w.im ∈ Ioo (d8ActualStoppedLensSeam stop.E stop.Q false)
      (d8ActualStoppedLensSeam stop.E stop.Q true) := by
    rw [hw]
    obtain ⟨h0,h1⟩ := hb0
    constructor
    · change ((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im+d8AxisFixedWidth stop.Q < 0
      linarith only [h0,hwidth]
    · change 0 < -((d8ConjugateChartFn (stop.E true).chart.Z) (-(stop.Q.t₀:ℂ))).im-d8AxisFixedWidth stop.Q
      linarith only [h1,hwidth]
  let G := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ
  have hEq (bank : Bool) : ∀ᶠ y : ℝ in 𝓝 0,
      G bank y = χ y+LensHorizontalOverlap.sideSign bank*ρ := by
    have hMem : ∀ᶠ y : ℝ in 𝓝 0, y ∈ Icc (-e) e := Icc_mem_nhds (neg_lt_zero.mpr he) he
    exact hMem.mono fun y hy =>
      (d8ActualStoppedH_centralHeight_data stop.E stop.Q ρ χ (hBand hy)).2 bank
  have hG (bank : Bool) : ContinuousAt (G bank) w.im := by
    rw [hw]
    have hEq' : G bank =ᶠ[𝓝 (0:ℝ)] (fun y => χ y+LensHorizontalOverlap.sideSign bank*ρ) := hEq bank
    exact (hχ0.add continuousAt_const).congr hEq'.symm
  have hRailL : G false w.im = χ 0-ρ := by
    rw [hw]
    simpa [LensHorizontalOverlap.sideSign,sub_eq_add_neg] using
      (d8ActualStoppedH_centralHeight_data stop.E stop.Q ρ χ hb0).2 false
  have hRailR : G true w.im = χ 0+ρ := by
    rw [hw]
    simpa [LensHorizontalOverlap.sideSign] using
      (d8ActualStoppedH_centralHeight_data stop.E stop.Q ρ χ hb0).2 true
  let k := cartPoint (χ 0) 0
  have hk : k ∈ curvedCut b χ := by
    change k.im ∈ Icc (-b) b ∧ k.re=χ k.im
    simp only [k,cartPoint_re,cartPoint_im]
    exact ⟨⟨(neg_nonpos.mpr hb.le),hb.le⟩,True.intro⟩
  have hK : w.re ≠ χ w.im := by
    rw [hw]
    intro h
    have e : w=k := by apply Complex.ext <;> simp only [k,cartPoint_re,cartPoint_im,h,hw]
    apply hOff
    rw [e,physicalMomentPoint_range_eq ⟨HS.graph.left_end,HS.graph.right_end⟩]
    exact Or.inl hk
  have hDisk (tip : Bool) : (stop.E tip).ρ < ‖w-(stop.E tip).chart.tip‖ := by
    rw [hRadius]
    apply hρb.trans_le
    have h := Complex.abs_im_le_norm (w-(stop.E tip).chart.tip)
    cases tip
    · simpa [Complex.sub_im,hw,hCenter,abs_of_nonneg hb.le] using h
    · simpa [Complex.sub_im,hw,hCenter,abs_of_nonneg hb.le] using h
  have hSpan (htag : openedGraphLipRegion (G false) (G true) χ w ≠ none) :
      χ 0-ρ ≤ w.re ∧ w.re ≤ χ 0+ρ := by
    unfold openedGraphLipRegion at htag
    rw [hRailL,hRailR,hw] at htag
    have h : ¬ (w.re < χ 0-ρ ∨ χ 0+ρ < w.re) := by
      intro hOut
      exact htag (if_pos hOut)
    exact ⟨le_of_not_gt (fun h' => h (Or.inl h')),le_of_not_gt (fun h' => h (Or.inr h'))⟩
  apply firstMode_stopped_H_middle_analyticAt stop hu hh hd (fun _ => by linarith only [hCross,hρ])
    ha hb₂ hDegree HS c ell hI hOff hDisk hMid j (hG false) (hG true)
    (by simpa only [hw] using hχ0)
    (by change w.re ≠ G false w.im; rw [hRailL]; exact hLo) hK
    (by change w.re ≠ G true w.im; rw [hRailR]; exact hHi)
  · intro hn
    obtain ⟨hlo,hhi⟩ := hSpan hn
    have hEq' : w-k = ((w.re-χ 0:ℝ):ℂ) := by
      apply Complex.ext <;> simp [k,hw,Complex.sub_re,Complex.sub_im,cartPoint_re,cartPoint_im]
    have hdist := infDist_le_dist_of_mem (x:=w) hk
    rw [dist_eq_norm,hEq',Complex.norm_real,Real.norm_eq_abs] at hdist
    exact HS.tube_subset (show w ∈ physicalCutTube (curvedCut b χ) S from
      (hdist.trans (abs_le.mpr ⟨by linarith only [hlo],by linarith only [hhi]⟩)).trans_lt hS)
  · intro hn _
    exact hCross.trans_le (hSpan hn).1

end
end Nuttall.DeficitII
