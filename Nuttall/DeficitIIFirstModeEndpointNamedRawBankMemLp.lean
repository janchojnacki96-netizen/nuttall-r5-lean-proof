import Nuttall.DeficitIIFirstModeEndpointActualRawBankMemLp
import Nuttall.DeficitIIFirstModeEndpointNativeFiniteMeasure

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open CurvedRoot PhysicalCutClearance SzegoLocalTubeBound
open LensActualEndpointSupport LensEndpointAngles LensHorizontalOverlap LensPhysicalOrientation
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Either literal endpoint bank is square integrable on the full native
arclength support. No bound on displaced probes is assumed. -/
theorem firstMode_refined_endpoint_named_raw_banks_memLp
    (G : D10ActualStoppedContour)
    (tip right : Bool) (piece : Option Bool) (ρ : ℝ) (stop : Bool → Bool → ℝ)
    {gL cm gU : ℝ→ℝ} {lL rL u₀ u₁ : ℝ}
    (N : D8StoppedLipLabelCarriers (G.N right) (G.E false).chart.Z (G.E true).chart.Z
      ρ G.Q.c₁ G.Q.C₁ (stop false right) (stop true right)
      (endpointLensUpper false right) (endpointLensUpper true right) gL cm gU lL rL u₀ u₁)
    (hCollar : ((G.E tip).collar (endpointLensUpper tip right)).stop = G.Q.C₁*ρ)
    (j : D8StoppedArcIndex G.E G.N G.R)
    (hParent : j.1 = actualEndpointProfileParent tip right piece)
    {Lc F₁ F₂ : ℂ → ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (G.E tip).chart.tip Lc G.Q.R G.Q.S dlo dhi G.Q.K)
    (C : Chart G.Q (G.E tip).chart.tip (G.F tip) F₁ F₂ D.Z D.Z₁ (if tip then 1 else -1))
    (hZ : (G.E tip).chart.Z = D.Z)
    {q p : ℕ} {a b u h R lam d ε M Xr L η B K : ℝ} {χ : ℝ → ℝ} {W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (firstModeLogDomain d) W)
    (hAxis : ∀ t ∈ Icc 0 G.Q.S, D.Z (-(t:ℂ)) ∈ curvedCut b χ)
    (hρ : ρ ∈ Ioc 0 (min G.Q.ρmax (G.Q.my*(G.Q.S-G.Q.t₁)/(8*G.Q.V*(G.Q.C₁+1)))))
    (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁)
    (hEnd : stop tip right ∈ Icc G.Q.lower G.Q.upper)
    (hTube : G.Q.V*(2*G.Q.C₁) < M)
    (hA : (G.E tip).chart.tip = cartPoint a (if tip then b else -b))
    (hb : 0 < b) (hDepth : G.Q.V*G.Q.S ≤ b) (hEnds : χ (-b)=a ∧ χ b=a)
    (c : Fin p → ℂ) (ell : ℂ) (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (hLiteral : ∀ parallel : Bool, (G.R right (.inl (tip,parallel))).StoppedRadialLiteral
      D (endpointLensUpper tip right) parallel ρ G.Q.c₁ G.Q.C₁ (stop tip right)) :
    let A := d10StoppedSource G.E G.N G.R j
    let Hp := fun s => firstModeLipRawRow q p a b u h R lam d ε χ c ell
      (if right then some false else none) (A.point s)
    let Hm := fun s => firstModeLipRawRow q p a b u h R lam d ε χ c ell
      (if right then none else some true) (A.point s)
    let μ := (volume : Measure ℝ).restrict A.support
    MemLp Hp 2 μ ∧ MemLp Hm 2 μ := by
  intro A Hp Hm μ
  have hFinite : (volume : Measure ℝ) A.support < ⊤ := by
    change (volume : Measure ℝ) (d10StoppedSource G.E G.N G.R j).support < ⊤
    rcases j with ⟨parent,i⟩
    change parent = actualEndpointProfileParent tip right piece at hParent
    subst parent
    cases piece with
    | none => exact firstMode_refined_collar_source_measure_lt_top G tip right i
    | some parallel =>
      exact firstMode_refined_radial_source_measure_lt_top G tip right parallel D (hLiteral parallel) i
  constructor
  · exact firstMode_refined_endpoint_raw_bank_memLp G tip right piece ρ stop N
      hCollar j hParent D C hZ HS hAxis hρ hSmall hEnd hTube hA hb hDepth hEnds c ell hd hu hI _ hFinite
  · exact firstMode_refined_endpoint_raw_bank_memLp G tip right piece ρ stop N
      hCollar j hParent D C hZ HS hAxis hρ hSmall hEnd hTube hA hb hDepth hEnds c ell hd hu hI _ hFinite

end
end Nuttall.DeficitII
