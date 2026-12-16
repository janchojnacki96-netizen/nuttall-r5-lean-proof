import Nuttall.DeficitIActualStoppedHSeamOrdinaryRawBank
import Nuttall.DeficitIIFirstModeMiddleFixedRaw
import Nuttall.DeficitIIFirstModeExteriorAnalytic
import Nuttall.DeficitIIFirstModePhysicalSeamSelectors

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation LensHorizontalOverlap LensCommonCollar LensPhysicalOrientation
open Complex Set Filter MeasureTheory CurvedRoot PhysicalPhaseAdapter HomogeneousRow SzegoLocalTubeBound
open scoped Topology
noncomputable section

/-- Across a physical splice, transfer the exact shifted label to the literal first-mode row. The three abscissae are excluded before lifting the label to a whole neighborhood. -/
theorem firstMode_stopped_H_seam_analyticAt_nonreal
    (stop : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε ρ Xr L η B Gcap : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (hu : 0 < u) (hd : 0 < d) (hIm : w.im ≠ 0)
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (firstModeLog d) U V W)
    (c : Fin p → ℂ) (ell : ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hoff : w ∉ range (physicalMomentPoint a b χ))
    (hDisk : ∀ tip : Bool, (stop.E tip).ρ < ‖w-(stop.E tip).chart.tip‖)
    (j : Fin 2) :
    let G := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ
    let tag := openedGraphLipRegion (G false) (G true) χ w
    ContinuousAt (G false) w.im → ContinuousAt (G true) w.im → ContinuousAt χ w.im →
    w.re ≠ G false w.im → w.re ≠ χ w.im → w.re ≠ G true w.im →
    (∀ᶠ y in 𝓝 w.im, ∃ l r : ℝ, l < 0 ∧ 0 < r ∧
      G false y = χ y+l ∧ G true y = χ y+r ∧
      ∀ e : ℝ, e ≠ l → e ≠ 0 → e ≠ r → let z := shiftedPoint χ y e
        (∀ tip : Bool, (stop.E tip).ρ ≤ ‖z-(stop.E tip).chart.tip‖) →
        d8ActualStoppedOuterLensLabel stop.E stop.Q ρ stop.F χ z =
          openedGraphLipRegion (G false) (G true) χ z) →
    (tag ≠ none → w ∈ firstModeLogDomain d) →
    AnalyticAt ℂ (fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  intro G tag hL hR hχ h₀ h₁ h₂ hSeam hDomain
  have hLabel := d8ActualStoppedOuterLensLabel_eventually_fixed_seam
    stop.E stop.Q stop.F ρ χ hDisk hL hR hχ h₀ h₁ h₂ hSeam
  have hD (t : Bool) : ∀ᶠ z : ℂ in 𝓝 w, (stop.E t).ρ < ‖z-(stop.E t).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually
      (Ioi_mem_nhds (hDisk t))
  have hEq : ∀ᶠ z : ℂ in 𝓝 w, firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z =
      firstModeLipRawRow q p a b u h R lam d ε χ c ell tag z := by
    filter_upwards [hLabel,hD false,hD true] with z hz h0 h1
    have hDz (t : Bool) : (stop.E t).ρ ≤ ‖z-(stop.E t).chart.tip‖ := by
      cases t
      · exact h0.le
      · exact h1.le
    rw [firstModeStoppedH_outer stop q p a b u h R lam d ε ρ χ c ell hDz,hz]
  have hRaw : AnalyticAt ℂ (fun z => (firstModeLipRawRow q p a b u h R lam d ε χ c ell tag z).ofLp j) w := by
    have hD : tag = none ∨ w ∈ firstModeLogDomain d := by
      by_cases hn : tag = none
      · exact Or.inl hn
      · exact Or.inr (hDomain hn)
    exact firstModeLipRawRow_analyticAt_signed (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      HS hd hu c ell tag hI hoff hIm hD j
  apply hRaw.congr
  exact hEq.mono fun z hz => congrArg (fun y => y.ofLp j) hz.symm


/-- At either exact physical splice, produce the shifted selector from the same endpoint charts rather than assuming it. -/
theorem firstMode_stopped_H_physical_seam_analyticAt_nonreal
    (stop : D10ActualStoppedContour) (F₁ F₂ Z₁ : Bool → ℂ → ℂ) (tip : Bool)
    {q p : ℕ} {a b u h R lam d ε ρ Xr L η B Gcap : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    {U V W : Set ℂ}
    (hu : 0 < u) (hd : 0 < d) (hIm : w.im ≠ 0)
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (firstModeLog d) U V W)
    (c : Fin p → ℂ) (ell : ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hoff : w ∉ range (physicalMomentPoint a b χ))
    (hDisk : ∀ tip : Bool, (stop.E tip).ρ < ‖w-(stop.E tip).chart.tip‖)
    (hAt : w.im = d8ActualStoppedLensSeam stop.E stop.Q tip)
    (DU : Chart stop.Q (stop.E true).chart.tip (stop.F true) (F₁ true) (F₂ true)
      (stop.E true).chart.Z (Z₁ true) 1)
    (DL : Chart stop.Q (stop.E false).chart.tip (stop.F false) (F₁ false) (F₂ false)
      (stop.E false).chart.Z (Z₁ false) (-1))
    (hAxis : ∀ t : Bool, ∀ v ∈ Icc stop.Q.t₀ stop.Q.t₁,
      graphPoint χ ((stop.E t).chart.Z (-(v:ℂ))).im = (stop.E t).chart.Z (-(v:ℂ)))
    (hρ : ρ ∈ Ioc 0 stop.Q.ρmax) (hSmall : 2*stop.Q.c₁ ≤ stop.Q.C₁)
    (hTiny : stop.Q.V*(2*(stop.Q.C₁*ρ)) < stop.Q.my*stop.Q.t₀)
    (hOffset : stop.Q.V*(stop.Q.c₁*ρ)+stop.Q.V*((stop.Q.V*(stop.Q.c₁*ρ))/stop.Q.my) ≤ stop.Q.η)
    (hCentral :
      ((stop.E false).chart.Z (-(stop.Q.t₀:ℂ))).im+4*d8AxisFixedWidth stop.Q <
        -((d8ConjugateChartFn (stop.E true).chart.Z) (-(stop.Q.t₀:ℂ))).im-4*d8AxisFixedWidth stop.Q)
    (hOrder : d8ActualStoppedLensSeam stop.E stop.Q false < d8ActualStoppedLensSeam stop.E stop.Q true)
    (j : Fin 2) :
    let G := d8ActualStoppedLensMiddleAbscissa stop.E stop.Q ρ χ
    let tag := openedGraphLipRegion (G false) (G true) χ w
    ContinuousAt (G false) w.im → ContinuousAt (G true) w.im → ContinuousAt χ w.im →
    w.re ≠ G false w.im → w.re ≠ χ w.im → w.re ≠ G true w.im →
    (tag ≠ none → w ∈ firstModeLogDomain d) →
    AnalyticAt ℂ (fun z => (firstModeStoppedH stop q p a b u h R lam d ε ρ χ c ell z).ofLp j) w := by
  intro G tag hL hR hχ h₀ h₁ h₂ hDomain
  apply firstMode_stopped_H_seam_analyticAt_nonreal (h:=h) (R:=R) (lam:=lam) stop hu hd hIm HS c ell hI hoff hDisk j
    hL hR hχ h₀ h₁ h₂ ?_ hDomain
  rw [hAt]
  have hPhysical : ∀ᶠ y in 𝓝 (d8ActualStoppedLensSeam stop.E stop.Q tip),
      ∃ l r : ℝ, l < 0 ∧ 0 < r ∧ G false y = χ y+l ∧ G true y = χ y+r ∧
        ∀ e : ℝ, e ≠ l → e ≠ 0 → e ≠ r → let z := shiftedPoint χ y e
          d8ActualStoppedOuterLensLabel stop.E stop.Q ρ stop.F χ z =
            openedGraphLipRegion (G false) (G true) χ z := by
    cases tip
    · exact firstMode_lowerSeam_outerLabel_eq_middle stop.E stop.Q stop.F F₁ F₂ Z₁ χ
        DL (hAxis false) hρ hSmall hTiny hOffset hOrder
    · exact firstMode_upperSeam_outerLabel_eq_middle stop.E stop.Q stop.F F₁ F₂ Z₁ χ
        DU (hAxis true) hρ hSmall hTiny hOffset hCentral hOrder
  filter_upwards [hPhysical] with y hy
  obtain ⟨l,r,hl,hr,hgl,hgr,H⟩ := hy
  exact ⟨l,r,hl,hr,hgl,hgr,fun e heL he₀ heR _ => H e heL he₀ heR⟩

end
end Nuttall.DeficitII
