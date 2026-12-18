import Nuttall.DeficitIIFirstModeExactTrimReceiptFromSelectedBanks

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open scoped Topology Interval
noncomputable section
set_option autoImplicit false

/-- Identify the explicit local bank pair with the banks already selected
on the same native source by a positive probe sequence. The local limits
are unrestricted right limits, so the resulting pair also works for any
other admissible probe, without an arclength reparametrization. -/
theorem native_trim_receipt_of_common_right_limits_and_selected_sequence
    {ν : Type*} {lProbe : Filter ν}
    (probe : Bool → ν → ℝ) (hProbe : ∀ b, Tendsto (probe b) lProbe (𝓝[>] (0:ℝ)))
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (H : ℂ → D8Row) (point tangent : ℝ → ℂ) (o start stop : ℝ)
    (U V Hp Hm : ℝ → D8Row)
    (localΔ Δ : ℝ → D8JumpMatrix) :
    let S := uIoc start stop
    let pos := fun s t => H (openedLipPhysicalNormal (point s) (tangent s) o t)
    let neg := fun s t => H (openedLipPhysicalNormal (point s) (tangent s) (-o) t)
    o ≠ 0 →
    (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S → U s = d8RowMul (V s) (1 + localΔ s)) →
    (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S → ∀ k : Fin 2,
      Tendsto (fun t => (pos s t).ofLp k) (𝓝[>] (0:ℝ)) (𝓝 ((U s).ofLp k)) ∧
      Tendsto (fun t => (neg s t).ofLp k) (𝓝[>] (0:ℝ)) (𝓝 ((V s).ofLp k))) →
    (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S → localΔ s = Δ s) →
    (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S →
      Tendsto (fun n => pos s (κ n)) atTop (𝓝 (Hp s)) ∧
      Tendsto (fun n => neg s (κ n)) atTop (𝓝 (Hm s))) →
    o ≠ 0 ∧
    (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S → Hp s = d8RowMul (Hm s) (1 + Δ s)) ∧
    (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S → ∀ k : Fin 2,
      Tendsto (fun v => (pos s (probe true v)).ofLp k) lProbe (𝓝 ((Hp s).ofLp k)) ∧
      Tendsto (fun v => (neg s (probe false v)).ofLp k) lProbe (𝓝 ((Hm s).ofLp k))) := by
  intro S pos neg ho hJump hLim hDelta hSel
  have hc (k : Fin 2) : Continuous (fun w : D8Row => w.ofLp k) :=
    (continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℂ))
  have hEq : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ S → Hp s = U s ∧ Hm s = V s := by
    filter_upwards [hLim,hSel] with s hL hS hs
    obtain ⟨hp,hm⟩ := hS hs
    constructor
    · apply PiLp.ext
      intro k
      exact tendsto_nhds_unique ((hc k).continuousAt.tendsto.comp hp) ((hL hs k).1.comp hκ)
    · apply PiLp.ext
      intro k
      exact tendsto_nhds_unique ((hc k).continuousAt.tendsto.comp hm) ((hL hs k).2.comp hκ)
  refine ⟨ho,?_,?_⟩
  · filter_upwards [hEq,hJump,hDelta] with s hE hJ hD hs
    rw [(hE hs).1,(hE hs).2,←hD hs]
    exact hJ hs
  · filter_upwards [hEq,hLim] with s hE hL hs k
    rw [(hE hs).1,(hE hs).2]
    exact ⟨(hL hs k).1.comp (hProbe true),(hL hs k).2.comp (hProbe false)⟩

end
end Nuttall.DeficitII
