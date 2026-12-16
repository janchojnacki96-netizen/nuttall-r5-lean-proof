import Nuttall.DeficitIIFirstModeOuterSquareOfExteriorLimit
import Nuttall.DeficitIIFirstModeFarStoppedRowContinuity

namespace Nuttall.DeficitII
open Complex Set Filter Metric Bornology MeasureTheory Nuttall.DeficitI
open TruncatedDeformation CurvedRoot LensCommonCollar LensHorizontalOverlap
open PhysicalCutClearance SzegoLocalTubeBound
open scoped Topology Matrix Interval
noncomputable section

set_option maxHeartbeats 2600000 in
/-- Outer-square conditions for the homogeneous candidate. The limit
is zero by the B11/D7 normalized decay, without any monic polynomial
or assumption of nonvanishing moment determinants. -/
theorem firstMode_homogeneous_outer_square_conditions
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K δ Kmax : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (c : Fin p → ℂ) (ell : ℂ)
    (F₁ F₂ Z₁ : Bool → ℂ → ℂ)
    (C : ∀ tip : Bool,
      Chart G.Q (G.E tip).chart.tip
        (G.F tip) (F₁ tip) (F₂ tip)
        (G.E tip).chart.Z (Z₁ tip)
        (sideSign tip))
    (hρ : 0 < ε^8)
    (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁)
    (hAxis : ∀ (tip : Bool) t,
      t ∈ Icc 0 G.Q.S →
        (G.E tip).chart.Z (-(t:ℂ)) ∈
          curvedCut b χ)
    (HK : PhysicalCutGeometry
      a δ Kmax (curvedCut b χ))
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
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
            q p a b u h R lam d ε χ c ell z).1‖
              ≤ C₀/‖z‖ ∧
          ‖(firstModeNormalizedRow
            q p a b u h R lam d ε χ c ell z).2‖
              ≤ C₀/‖z‖)
    (hu : 0 < u) (hd : 0 < d)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hEnds : χ (-b)=a ∧ χ b=a) (pole : ℂ) (j : Fin 2) :
    let H := fun z => (firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell z).ofLp j
    let k := fun z : ℂ => H z/(z-pole)
    Tendsto (c113SquareFlux H pole) atTop (𝓝 0) ∧
    (∀ᶠ T : ℝ in atTop,
      IntervalIntegrable (fun x => k (cartPoint x (-T))) volume (-T) T ∧
      IntervalIntegrable (fun y => k (cartPoint T y)*I) volume (-T) T ∧
      IntervalIntegrable (fun x => k (cartPoint x T)) volume (-T) T ∧
      IntervalIntegrable (fun y => k (cartPoint (-T) y)*I) volume (-T) T) := by
  intro H k
  obtain ⟨C₀,hC₀,hD⟩ :=
    firstModeStoppedH_decay_cocompact G c ell F₁ F₂ Z₁ C hρ hSmall hAxis HK HS hMid hNormalized
  have hLim : Tendsto H (cocompact ℂ ⊓ 𝓟 ((range (physicalMomentPoint a b χ))ᶜ)) (𝓝 0) := by
    let F := cocompact ℂ ⊓ 𝓟 ((range (physicalMomentPoint a b χ))ᶜ)
    have hF : F ≤ cocompact ℂ := inf_le_left
    have hOff : ∀ᶠ z in F, z ∉ range (physicalMomentPoint a b χ) :=
      (eventually_mem_principal ((range (physicalMomentPoint a b χ))ᶜ)).filter_mono
        (show F ≤ 𝓟 ((range (physicalMomentPoint a b χ))ᶜ) from inf_le_right)
    have hn : Tendsto (fun z : ℂ => ‖z‖) F atTop := tendsto_norm_cocompact_atTop.mono_left hF
    apply Metric.tendsto_nhds.2
    intro B hB
    filter_upwards [hD.filter_mono hF,hOff,hn.eventually (eventually_ge_atTop ((C₀+1)/B))] with z hz hs hnz
    have hC : 0 < (C₀+1)/B := div_pos (by linarith only [hC₀]) hB
    have hNZ := hC.trans_le hnz
    have hBig := (div_le_iff₀ hB).1 hnz
    rw [dist_zero_right]
    exact (hz hs j).trans_lt ((div_lt_iff₀ hNZ).2 (by nlinarith only [hBig]))
  have hFar := firstMode_stopped_far_continuous_off_source (h:=h) (R:=R) (lam:=lam) (ρ:=ε^8)
    G HS hu hd c ell hI (fun z hz => (HK.pointwise z hz).2.2) hMid j
  simpa only [sub_zero] using firstMode_outer_square_conditions_of_exterior_limit H 0 pole HK hEnds hFar hLim

end
end Nuttall.DeficitII
