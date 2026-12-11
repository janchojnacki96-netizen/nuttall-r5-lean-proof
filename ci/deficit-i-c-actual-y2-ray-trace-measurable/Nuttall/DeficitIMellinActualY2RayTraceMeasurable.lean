import Nuttall.DeficitIMellinActualY2RayTrace

/-! The canonical same-ray L² representative and the nonsingular
actual source have a measurable sum on the true ray. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.OuterLog
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- The positive normal sequence of the actual scalar Y₂ has a
measurable limit without an additional trace-data assumption.
The representative is the same canonical diagonal v plus the
actual holomorphic off-ray term, in the same arclength measure. -/
theorem actual_mellin_Y₂_ae_normal_sequence_with_measurable_limit
    {q : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b Xr δ L M σ τ : ℝ} {p : ℕ} {χ : ℝ→ℝ} (c : Fin p → ℂ)
    (hσ : σ=1 ∨ σ= -1) (hτ : τ=1 ∨ τ= -1) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    let S := physicalMellinOffRayHeights b σ
    let H := physicalMellinY₂HeightPart q p a b d ε χ c S
    ∃ v : CauchyArcL2, ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] (0:ℝ)) ∧
      AEStronglyMeasurable (fun s : ℝ => v s+H (physicalMellinTailPoint a b σ 0 s))
        (volume.restrict (Ioi (0:ℝ))) ∧
      ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))),
        Tendsto (fun n => physicalMellinY₂ q p a b d ε χ c
          (physicalMellinTailPoint a b σ (-τ*h n) s))
          atTop (𝓝 (v s+H (physicalMellinTailPoint a b σ 0 s))) := by
  intro ε d ρ Kmax U HT HS S H
  obtain ⟨v,k,hk,hLim⟩ :=
    actual_mellin_Y₂_ae_normal_sequence (a:=a) (b:=b) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M)
      hq t hX c hσ hτ HT HS
  obtain ⟨hHol,_,_⟩ :=
    actual_mellin_offRay_analytic_split_and_limit (a:=a) (b:=b) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M)
      hq t hX c hσ HT HS
  let Z := physicalMellinTailPoint a b σ 0
  have hZ : Continuous Z := by unfold Z physicalMellinTailPoint cartPoint; fun_prop
  have hZin : MapsTo Z (Ioi (0:ℝ)) {w : ℂ | b<σ*w.im} := by
    intro s hs
    have hs₀ : 0<s := hs
    change b<σ*(physicalMellinTailPoint a b σ 0 s).im
    rw [physicalMellinTailPoint,cartPoint_im]
    rcases hσ with hσ|hσ <;> rw [hσ] <;> norm_num <;> linarith only [hs₀]
  have hHZ : ContinuousOn (fun s => H (Z s)) (Ioi (0:ℝ)) :=
    hHol.continuousOn.comp hZ.continuousOn hZin
  have hv : AEStronglyMeasurable (fun s : ℝ => v s) (volume.restrict (Ioi (0:ℝ))) :=
    (Lp.aestronglyMeasurable v).mono_measure Measure.restrict_le_self
  have hMeas := hv.add (hHZ.aestronglyMeasurable measurableSet_Ioi)
  exact ⟨v,k,hk,hMeas,hLim⟩

end

#print axioms Nuttall.DeficitI.actual_mellin_Y₂_ae_normal_sequence_with_measurable_limit

end Nuttall.DeficitI
