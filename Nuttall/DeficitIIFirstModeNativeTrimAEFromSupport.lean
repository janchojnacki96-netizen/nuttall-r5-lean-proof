import Nuttall.DeficitIIFirstModeTrimInverseGraphRoundtrip
import Mathlib.MeasureTheory.Measure.Restrict

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
noncomputable section
set_option autoImplicit false

/-- A bank statement on the actual source measure supplies the a.e. statement
on the exact Cauchy trim, even if the global representative is arbitrary off
the support. This applies to both the trace and the prescribed jump. -/
theorem native_trim_ae_of_supported_inverse
    {l r lo hi α β start stop : ℝ} (point : ℝ → ℂ) (X inv : ℝ → ℝ) (support : Set ℝ)
    (hMeas : MeasurableSet support) (pred : ℝ → Prop)
    (hα : lo < α) (hαβ : α ≤ β) (hβ : β < hi)
    (hStart : start = min (inv α) (inv β)) (hStop : stop = max (inv α) (inv β))
    (hMono : StrictMonoOn (fun s => (point s).im) (Icc l r) ∨
      StrictAntiOn (fun s => (point s).im) (Icc l r))
    (hInv : ∀ t ∈ Ioo lo hi, inv t ∈ Ioo l r ∧ (point (inv t)).im = t ∧
      point (inv t) = cartPoint (X t) t ∧ inv t ∈ support)
    (hBank : ∀ᵐ s ∂(volume : Measure ℝ).restrict support, pred s) :
    ∀ᵐ s ∂(volume : Measure ℝ), s ∈ uIoc start stop → pred s := by
  have hBank₀ : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ support → pred s :=
    (ae_restrict_iff' hMeas).mp hBank
  filter_upwards [hBank₀] with s hs hTrim
  rw [hStart,hStop,uIoc_of_le min_le_max] at hTrim
  have hs' : s ∈ uIcc (inv α) (inv β) := ⟨hTrim.1.le,hTrim.2⟩
  exact hs (native_trim_inverse_roundtrip_on_sorted_graph point X inv support
    hα hαβ hβ hMono hInv s hs').2.2.2

end
end Nuttall.DeficitII
