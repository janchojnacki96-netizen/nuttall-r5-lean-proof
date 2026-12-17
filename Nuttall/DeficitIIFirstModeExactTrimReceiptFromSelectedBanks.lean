import Nuttall.DeficitIIFirstModeExactTrimReceiptFromHeight

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open scoped Topology Interval
noncomputable section
set_option autoImplicit false

/-- Identify the two local signed banks with the prescribed banks on the same
nontrivial probe filter before passing to the exact trim. In particular the
resulting jump is between the prescribed rows, not newly chosen witnesses. -/
theorem native_trim_local_probe_receipt_of_selected_height_banks
    {ν : Type*} {lProbe : Filter ν} [lProbe.NeBot]
    (probe : Bool → ν → ℝ) (H : ℂ → D8Row)
    (point tangent : ℝ → ℂ) (X inv : ℝ → ℝ) (support : Set ℝ)
    (Hp Hm : ℝ → D8Row) (Δ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    {l r lo hi α β o : ℝ}
    (hα : lo < α) (hαβ : α ≤ β) (hβ : β < hi) (ho : o ≠ 0)
    (hMono : StrictMonoOn (fun s => (point s).im) (Icc l r) ∨
      StrictAntiOn (fun s => (point s).im) (Icc l r))
    (hInv : ∀ t ∈ Ioo lo hi, inv t ∈ Ioo l r ∧ (point (inv t)).im = t ∧
      point (inv t) = cartPoint (X t) t ∧ inv t ∈ support) :
    let plus := fun s v => H (openedLipPhysicalNormal (point s) (tangent s) o (probe true v))
    let minus := fun s v => H (openedLipPhysicalNormal (point s) (tangent s) (-o) (probe false v))
    (∀ y ∈ Ioo lo hi, Tendsto (plus (inv y)) lProbe (𝓝 (Hp (inv y))) ∧
      Tendsto (minus (inv y)) lProbe (𝓝 (Hm (inv y)))) →
    (∀ y ∈ Ioo lo hi, ∃ U V : D8Row,
      U = d8RowMul V (1 + Δ (inv y)) ∧ ∀ k : Fin 2,
      Tendsto (fun v => (plus (inv y) v).ofLp k) lProbe (𝓝 (U.ofLp k)) ∧
      Tendsto (fun v => (minus (inv y) v).ofLp k) lProbe (𝓝 (V.ofLp k))) →
    let S := uIoc (min (inv α) (inv β)) (max (inv α) (inv β))
    o ≠ 0 ∧
    (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S →
      Hp s = d8RowMul (Hm s) (1 + Δ s)) ∧
    (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S → ∀ k : Fin 2,
      Tendsto (fun v => (plus s v).ofLp k) lProbe (𝓝 ((Hp s).ofLp k)) ∧
      Tendsto (fun v => (minus s v).ofLp k) lProbe (𝓝 ((Hm s).ofLp k))) := by
  intro plus minus hSelected hExists
  apply native_trim_local_probe_receipt_of_height_banks probe H point tangent X inv support
    Hp Hm Δ hα hαβ hβ ho hMono hInv
  intro y hy
  obtain ⟨hP,hM⟩ := hSelected y hy
  obtain ⟨U,V,hJump,hBank⟩ := hExists y hy
  have hc (k : Fin 2) : Continuous (fun v : D8Row => v.ofLp k) :=
    (continuous_apply k).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℂ))
  have hU : Hp (inv y) = U := by
    apply PiLp.ext
    intro k
    exact tendsto_nhds_unique ((hc k).continuousAt.tendsto.comp hP) (hBank k).1
  have hV : Hm (inv y) = V := by
    apply PiLp.ext
    intro k
    exact tendsto_nhds_unique ((hc k).continuousAt.tendsto.comp hM) (hBank k).2
  rw [hU,hV]
  exact ⟨hJump,hBank⟩

end
end Nuttall.DeficitII
