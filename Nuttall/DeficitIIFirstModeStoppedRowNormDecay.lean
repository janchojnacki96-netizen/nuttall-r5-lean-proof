import Nuttall.DeficitIIFirstModeGrowingSquareDecay

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation LensCommonCollar PhysicalCutClearance CurvedRoot LensHorizontalOverlap LowerEndpointGraph SzegoLocalTubeBound
open scoped Topology Matrix BigOperators
noncomputable section

/-- Turn the existing coordinate far-field estimate into the estimate
in the actual Hilbert row norm used by the native operator. -/
theorem firstModeStoppedH_row_norm_decay_cocompact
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
              ≤ C₀/‖z‖) :
    ∃ C₀ ≥ 0,
      ∀ᶠ z : ℂ in cocompact ℂ,
        z ∉ range (physicalMomentPoint a b χ) →
        ‖firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell z‖ ≤ C₀/‖z‖ := by
  obtain ⟨C₀,hC,hDecay⟩ :=
    firstModeStoppedH_decay_cocompact G c ell F₁ F₂ Z₁ C hρ hSmall hAxis HK HS hMid hNormalized
  refine ⟨2*C₀, by positivity, ?_⟩
  filter_upwards [hDecay] with z hz hOff
  let v := firstModeStoppedH G q p a b u h R lam d ε (ε^8) χ c ell z
  let t := C₀/‖z‖
  have ht : 0 ≤ t := div_nonneg hC (norm_nonneg _)
  have hk (j : Fin 2) : ‖v j‖ ≤ t := hz hOff j
  have hsq (j : Fin 2) : ‖v j‖^2 ≤ t^2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) (hk j) 2
  have hs : ‖v (0:Fin 2)‖^2 + ‖v (1:Fin 2)‖^2 ≤ (2*t)^2 := by
    nlinarith only [hsq 0,hsq 1,sq_nonneg t]
  have h := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq (by positivity : 0 ≤ 2*t)] at h
  change ‖v‖ ≤ (2*C₀)/‖z‖
  rw [PiLp.norm_eq_of_L2,Fin.sum_univ_two]
  convert h using 1
  dsimp [t]
  ring

end
end Nuttall.DeficitII
