import Nuttall.DeficitIIFirstModeRealUnopenedRawBank
import Nuttall.DeficitIIFirstModeMiddleRawBankArclengthL2

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot
open LensCommonCollar PhysicalCutClearance LowerEndpointGraph SzegoLocalTubeBound
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Both fixed bank tags have an arclength L² bound on a compact native
middle or splice interval that may cross the real level. Only an opened
bank at the crossing needs positive real part, and there is no inverse
height or height-measure hypothesis. Source clearance and domain are
stated on the literal interval, including its endpoints. -/
theorem firstMode_native_middle_raw_bank_memLp_through_real
    (G : D10ActualStoppedContour)
    {q p : ℕ} {a b u h R lam d ε Xr L η B K l r : ℝ} {χ : ℝ → ℝ}
    {U W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U (firstModeLogDomain d) W)
    (hu : 0 < u) (hh : 0 < h) (hd : 0 < d) (hCross : 0 < χ 0)
    (haPhys : a = u-h) (hb₂ : b^2 = 4*u*h) (hDegree : (q:ℝ)*lam = (p:ℝ))
    (c : Fin p → ℂ) (hI : Integrable (firstModeSourceDensity q p a b d ε χ c))
    (right : Bool) (splice : Option Bool)
    (child : Fin (G.R right (Sum.inr splice)).cells.count)
    (tag : Option Bool) :
    let i : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr splice),child⟩
    let A := d10StoppedSource G.E G.N G.R i
    let bank := fun s => firstModeLipRawRow q p a b u h R lam d ε χ c
      (upperVerticalGConstant a u h R lam ε) tag (A.point s)
    ContinuousOn A.point (Icc l r) →
    (∀ s∈Icc l r, A.point s ∉ range (physicalMomentPoint a b χ)) →
    (∀ s∈Icc l r, ((A.point s).im ≠ 0 ∨ tag ≠ none) →
      A.point s ∈ firstModeLogDomain d) →
    (∀ s∈Icc l r, (A.point s).im = 0 → tag ≠ none → 0 < (A.point s).re) →
    ContinuousOn bank (Icc l r) ∧ MemLp bank 2 (volume.restrict (Icc l r)) := by
  classical
  intro i A bank hA hOff hDom hPos
  let ell := upperVerticalGConstant a u h R lam ε
  let Raw := firstModeLipRawRow q p a b u h R lam d ε χ c ell tag
  have hB : ContinuousOn bank (Icc l r) := by
    intro s hs
    have hc (j : Fin 2) : ContinuousAt (fun z => (Raw z).ofLp j) (A.point s) := by
      by_cases he : (A.point s).im = 0
      · cases tag with
        | none =>
          exact (firstMode_lipRawRow_none_analyticAt_real (h:=h) (R:=R) (lam:=lam) (ε:=ε)
            hu hh hCross haPhys hb₂ hDegree HS c ell hI he (hOff s hs) j).continuousAt
        | some side =>
          have hn : some side ≠ none := by simp
          exact (firstMode_lipRawRow_open_analyticAt_real (h:=h) (R:=R) (lam:=lam) (ε:=ε)
            hu hh hd hCross haPhys hb₂ hDegree HS c ell hI he (hOff s hs)
            (hPos s hs he hn) (hDom s hs (Or.inr hn)) side j).continuousAt
      · exact (firstModeLipRawRow_analyticAt_signed (q:=q) (h:=h) (R:=R) (lam:=lam)
          (ε:=ε) (V:=firstModeLogDomain d) HS hd hu c ell tag hI (hOff s hs)
          he (Or.inr (hDom s hs (Or.inl he))) j).continuousAt
    have hP : Tendsto (fun z => (Raw z).ofLp) (𝓝 (A.point s)) (𝓝 ((Raw (A.point s)).ofLp)) :=
      tendsto_pi_nhds.mpr (fun j => (hc j).tendsto)
    have hR : ContinuousAt Raw (A.point s) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp hP
    exact hR.comp_continuousWithinAt (hA s hs)
  refine ⟨hB,?_⟩
  let J : Set ℝ := Icc l r
  let μ : Measure ℝ := volume.restrict J
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let B₁ := J.piecewise bank (fun _ => 0)
  have hm : Measurable B₁ := hB.measurable_piecewise continuousOn_const measurableSet_Icc
  have hAE : ∀ᵐ s ∂μ, s∈J := ae_restrict_mem measurableSet_Icc
  have he : B₁ =ᵐ[μ] bank := by
    filter_upwards [hAE] with s hs
    exact Set.piecewise_eq_of_mem J bank (fun _ => 0) hs
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  apply MemLp.of_bound (hm.aestronglyMeasurable.congr he) C
  filter_upwards [hAE] with s hs
  exact hC s hs

end
end Nuttall.DeficitII
