import Nuttall.DeficitIIFirstModeMiddleRawBankTrimL2
import Nuttall.DeficitIIFirstModeNativeMiddleNormalProbes

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance LowerEndpointGraph SzegoLocalTubeBound
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false

/-- On a compact arclength trim of the literal middle or splice cell,
both fixed physical banks are L². Pull back continuity from the
height graph, then use its uniform bound on the arclength interval;
no equality between height measure and arclength measure is used. -/
theorem firstMode_native_middle_raw_bank_memLp_on_arclength_trim
    (G : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε Xr L η B K α β l r : ℝ} {χ g : ℝ → ℝ}
    {U W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U (firstModeLogDomain d) W)
    (hd : 0 < d) (hu : 0 < u) (c : Fin p → ℂ)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (right : Bool) (splice : Option Bool)
    (child : Fin (G.R right (Sum.inr splice)).cells.count)
    (hg : ContinuousOn g (Icc α β))
    (hHeight : ∀ y∈Icc α β, y∈Ioo (-b) b ∧ y≠0)
    (hRail : ∀ y∈Icc α β, χ y≠g y)
    (hTube : ∀ y∈Icc α β, cartPoint (g y) y∈U) :
    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr splice),child⟩
    let A := d10StoppedSource G.E G.N G.R i
    let bank := fun (tag : Option Bool) s => firstModeLipRawRow q p a b u h R lam d ε χ c
      (upperVerticalGConstant a u h R lam ε) tag (A.point s)
    (∀ s∈Icc l r, HasDerivAt A.point (A.tangent s) s) →
    (∀ s∈Icc l r, (A.point s).im∈Icc α β ∧
      A.point s=cartPoint (g (A.point s).im) (A.point s).im) →
    ∀ tag, ContinuousOn (bank tag) (Icc l r) ∧ MemLp (bank tag) 2 (volume.restrict (Icc l r)) := by
  classical
  intro i A bank hJet hGraph tag
  let Z := fun s => (A.point s).im
  let B₀ := fun y => firstModeLipRawRow q p a b u h R lam d ε χ c
    (upperVerticalGConstant a u h R lam ε) tag (cartPoint (g y) y)
  have hc : ContinuousOn B₀ (Icc α β) :=
    (firstMode_middle_raw_row_memLp_on_regular_height_trim HS hd hu c hI tag hg hHeight hRail hTube).1
  have hA : ContinuousOn A.point (Icc l r) :=
    fun s hs => (hJet s hs).continuousAt.continuousWithinAt
  have hZ : ContinuousOn Z (Icc l r) :=
    Complex.continuous_im.comp_continuousOn hA
  have hComp : ContinuousOn (B₀ ∘ Z) (Icc l r) :=
    hc.comp hZ (fun s hs => (hGraph s hs).1)
  have hB : ContinuousOn (bank tag) (Icc l r) := by
    refine hComp.congr ?_
    intro s hs
    change firstModeLipRawRow q p a b u h R lam d ε χ c
      (upperVerticalGConstant a u h R lam ε) tag (A.point s) =
      firstModeLipRawRow q p a b u h R lam d ε χ c
      (upperVerticalGConstant a u h R lam ε) tag (cartPoint (g (A.point s).im) (A.point s).im)
    rw [← (hGraph s hs).2]
  refine ⟨hB,?_⟩
  let J : Set ℝ := Icc l r
  let μ : Measure ℝ := volume.restrict J
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let B₁ := J.piecewise (bank tag) (fun _ => 0)
  have hm : Measurable B₁ := hB.measurable_piecewise continuousOn_const measurableSet_Icc
  have hAE : ∀ᵐ s ∂μ, s∈J := ae_restrict_mem measurableSet_Icc
  have he : B₁ =ᵐ[μ] bank tag := by
    filter_upwards [hAE] with s hs
    exact Set.piecewise_eq_of_mem J (bank tag) (fun _ => 0) hs
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  apply MemLp.of_bound (hm.aestronglyMeasurable.congr he) C
  filter_upwards [hAE] with s hs
  exact hC s hs

end
end Nuttall.DeficitII
