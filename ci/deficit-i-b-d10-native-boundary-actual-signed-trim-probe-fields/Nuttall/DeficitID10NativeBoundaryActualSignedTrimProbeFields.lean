import Nuttall.DeficitID10NativeBoundaryData
import Nuttall.DeficitIOpenedLipGraphNormalSides

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory
open scoped Topology Interval Matrix

set_option maxHeartbeats 1800000 in
/-- The actual W sequence is the exact signed sequence used in the
finite-face change of variables for any strict native arclength
trim. Both limits are restricted from W's true support, the jump
is the same H₋Δ, and the native orientation has the original sign. -/
theorem d10NativeBoundaryData.actual_signed_trim_probe_fields
    {E : Bool→CauchyLensEndpointAssemblyData} {M : D10NativeParentFamily}
    {R : D8StoppedArcRefinement M} {q ρ β : ℝ} {Sasm : Set ℂ} {H : ℂ→D8Row}
    (W : D10NativeBoundaryData E M R q ρ β Sasm H)
    (j : D8StoppedArcIndex E M R) (l r : ℝ) :
    let A := d10StoppedSource E M R j
    let σ := d10StoppedOrientation W.circle W.kind j
    uIoc l r⊆A.support →
    σ≠0 ∧
    (∀ᵐ s ∂(volume : Measure ℝ), s∈uIoc l r → W.Hplus j s=d8RowMul (W.Hminus j s) (1+W.Δ j s)) ∧
    (∀ᵐ s ∂(volume : Measure ℝ), s∈uIoc l r → ∀ k : Fin 2,
      Tendsto (fun n => (H (openedLipPhysicalNormal (A.point s) (A.tangent s) σ (W.κ n))).ofLp k)
        atTop (𝓝 ((W.Hplus j s).ofLp k)) ∧
      Tendsto (fun n => (H (openedLipPhysicalNormal (A.point s) (A.tangent s) (-σ) (W.κ n))).ofLp k)
        atTop (𝓝 ((W.Hminus j s).ofLp k))) := by
  intro A σ hSub
  have hσ : σ≠0 := by
    rcases d8StoppedContourOrientation_sign W.circle W.kind W.hCircle j.1 with h|h
    · rw [show σ=1 from h]
      norm_num
    · rw [show σ=-1 from h]
      norm_num
  have hJump : ∀ᵐ s ∂(volume : Measure ℝ), s∈uIoc l r →
      W.Hplus j s=d8RowMul (W.Hminus j s) (1+W.Δ j s) :=
    (W.hJump j).mono (fun _ hs ht => hs (hSub ht))
  have hP := Filter.eventually_all.2 (fun k : Fin 2 =>
    (ae_restrict_iff' A.support_measurable).1 (W.hPlus j k))
  have hM := Filter.eventually_all.2 (fun k : Fin 2 =>
    (ae_restrict_iff' A.support_measurable).1 (W.hMinus j k))
  refine ⟨hσ,hJump,?_⟩
  filter_upwards [hP,hM] with s hp hm
  intro hs k
  have hP' := hp k (hSub hs)
  have hM' := hm k (hSub hs)
  constructor
  · simpa only [d10StoppedProbe,openedLipPhysicalNormal,σ,A,mul_one] using hP'
  · simpa only [d10StoppedProbe,openedLipPhysicalNormal,σ,A,mul_neg,neg_mul,mul_one] using hM'

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d10NativeBoundaryData.actual_signed_trim_probe_fields
