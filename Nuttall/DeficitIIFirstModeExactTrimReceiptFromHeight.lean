import Nuttall.DeficitIIFirstModeTrimInverseGraphRoundtrip
import Nuttall.DeficitIActualStoppedNativeSortedNormalSideFilter
import Nuttall.DeficitIIFirstModeSquareBandReceipts

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open scoped Topology Interval
noncomputable section
set_option autoImplicit false

/-- A signed height-parametrized bank identity supplies the local probe receipt
on the exact native trim, without introducing a second parameter or a new row. -/
theorem native_trim_local_probe_receipt_of_height_banks
    {ν : Type*} {lProbe : Filter ν}
    (probe : Bool → ν → ℝ) (H : ℂ → D8Row)
    (point tangent : ℝ → ℂ) (X inv : ℝ → ℝ) (support : Set ℝ)
    (Hp Hm : ℝ → D8Row) (Δ : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    {l r lo hi α β o : ℝ}
    (hα : lo < α) (hαβ : α ≤ β) (hβ : β < hi) (ho : o ≠ 0)
    (hMono : StrictMonoOn (fun s => (point s).im) (Icc l r) ∨
      StrictAntiOn (fun s => (point s).im) (Icc l r))
    (hInv : ∀ t ∈ Ioo lo hi, inv t ∈ Ioo l r ∧ (point (inv t)).im = t ∧
      point (inv t) = cartPoint (X t) t ∧ inv t ∈ support)
    (hPoint : ∀ y ∈ Ioo lo hi,
      Hp (inv y) = d8RowMul (Hm (inv y)) (1 + Δ (inv y)) ∧ ∀ k : Fin 2,
      Tendsto (fun v => (H (openedLipPhysicalNormal (point (inv y))
        (tangent (inv y)) o (probe true v))).ofLp k)
        lProbe (𝓝 ((Hp (inv y)).ofLp k)) ∧
      Tendsto (fun v => (H (openedLipPhysicalNormal (point (inv y))
        (tangent (inv y)) (-o) (probe false v))).ofLp k)
        lProbe (𝓝 ((Hm (inv y)).ofLp k))) :
    let S := uIoc (min (inv α) (inv β)) (max (inv α) (inv β))
    o ≠ 0 ∧
    (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S →
      Hp s = d8RowMul (Hm s) (1 + Δ s)) ∧
    (∀ᵐ s ∂(volume : Measure ℝ), s ∈ S → ∀ k : Fin 2,
      Tendsto (fun v => (H (openedLipPhysicalNormal (point s) (tangent s)
        o (probe true v))).ofLp k) lProbe (𝓝 ((Hp s).ofLp k)) ∧
      Tendsto (fun v => (H (openedLipPhysicalNormal (point s) (tangent s)
        (-o) (probe false v))).ofLp k) lProbe (𝓝 ((Hm s).ofLp k))) := by
  intro S
  have hBack (s : ℝ) (hs : s ∈ S) :
      (point s).im ∈ Ioo lo hi ∧ inv (point s).im = s := by
    change s ∈ uIoc (min (inv α) (inv β)) (max (inv α) (inv β)) at hs
    rw [uIoc_of_le (min_le_max)] at hs
    have hs' : s ∈ uIcc (inv α) (inv β) := ⟨hs.1.le, hs.2⟩
    obtain ⟨hy, hRound, _, _⟩ :=
      native_trim_inverse_roundtrip_on_sorted_graph point X inv support
        hα hαβ hβ hMono hInv s hs'
    exact ⟨⟨hα.trans_le hy.1, hy.2.trans_lt hβ⟩, hRound⟩
  refine ⟨ho, Filter.Eventually.of_forall ?_, Filter.Eventually.of_forall ?_⟩
  · intro s hs
    obtain ⟨hy, hRound⟩ := hBack s hs
    simpa only [hRound] using (hPoint (point s).im hy).1
  · intro s hs
    obtain ⟨hy, hRound⟩ := hBack s hs
    simpa only [hRound] using (hPoint (point s).im hy).2

end
end Nuttall.DeficitII
