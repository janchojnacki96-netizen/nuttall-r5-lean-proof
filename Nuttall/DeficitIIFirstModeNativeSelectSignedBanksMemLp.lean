import Nuttall.DeficitIIFirstModeD9NativeBankMajorant

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- Select the two actual native banks once, on the full physical source.
The same pair carries the exact prescribed jump and the two L² bounds
from the probed row majorants. No new choice is made at the square edge. -/
theorem firstMode_native_select_signed_banks_memLp_of_good_probes
    (G : D10ActualStoppedContour)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (i : FirstModeArc G) (κ : ℕ → ℝ) (H : ℂ → D8Row)
    (Δ : ℝ → D8JumpMatrix) (good : Set ℂ)
    (hGood : MeasurableSet good) (hH : ContinuousOn H good)
    (gp gm : ℝ → ℝ) :
    let μ := (volume : Measure ℝ).restrict (firstModeNativeSource G i).support
    let pos := fun (n : ℕ) (s : ℝ) => d10StoppedProbe circle kind 1 (κ n) i s
    let neg := fun (n : ℕ) (s : ℝ) => d10StoppedProbe circle kind (-1) (κ n) i s
    (∀ᵐ s ∂μ, ∃ U V : D8Row, U = d8RowMul V (1+Δ s) ∧
      (∀ k : Fin 2, Tendsto (fun n => (H (pos n s)).ofLp k) atTop (𝓝 (U.ofLp k)) ∧
        Tendsto (fun n => (H (neg n s)).ofLp k) atTop (𝓝 (V.ofLp k)))) →
    (∀ᵐ s ∂μ, ∀ᶠ n in atTop, pos n s ∈ good ∧ neg n s ∈ good) →
    MemLp gp 2 μ → MemLp gm 2 μ →
    (∀ᵐ s ∂μ, ∀ᶠ n in atTop, ‖H (pos n s)‖ ≤ ‖gp s‖ ∧ ‖H (neg n s)‖ ≤ ‖gm s‖) →
    ∃ Bp Bm : ℝ → D8Row, MemLp Bp 2 μ ∧ MemLp Bm 2 μ ∧
      ∀ᵐ s ∂μ, Bp s = d8RowMul (Bm s) (1+Δ s) ∧
        Tendsto (fun n => H (pos n s)) atTop (𝓝 (Bp s)) ∧
        Tendsto (fun n => H (neg n s)) atTop (𝓝 (Bm s)) := by
  classical
  intro μ pos neg hEx hMiss hGP hGM hBound
  let property (s : ℝ) (z : D8Row × D8Row) : Prop :=
    z.1 = d8RowMul z.2 (1+Δ s) ∧ ∀ k : Fin 2,
      Tendsto (fun n => (H (pos n s)).ofLp k) atTop (𝓝 (z.1.ofLp k)) ∧
      Tendsto (fun n => (H (neg n s)).ofLp k) atTop (𝓝 (z.2.ofLp k))
  let banks (s : ℝ) : D8Row × D8Row :=
    if h : ∃ z, property s z then Classical.choose h else (0,0)
  have he : ∀ᵐ s ∂μ, property s (banks s) := by
    filter_upwards [hEx] with s hs
    obtain ⟨U,V,hJ,hL⟩ := hs
    have hex : ∃ z, property s z := ⟨(U,V),hJ,hL⟩
    simpa only [banks,dif_pos hex] using Classical.choose_spec hex
  let Bp := fun s => (banks s).1
  let Bm := fun s => (banks s).2
  have turn (f : ℕ → D8Row) (z : D8Row)
      (hf : ∀ k : Fin 2, Tendsto (fun n => (f n).ofLp k) atTop (𝓝 (z.ofLp k))) :
      Tendsto f atTop (𝓝 z) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hf)
  refine ⟨Bp,Bm,?_,?_,?_⟩
  · exact firstMode_native_bank_memLp_of_good_probes_and_majorant G circle kind i 1 κ H Bp good hGood hH gp
      (hMiss.mono fun _ h => h.mono fun _ ht => ht.1)
      (fun k => he.mono fun _ h => (h.2 k).1) hGP
      (hBound.mono fun _ h => h.mono fun _ ht => ht.1)
  · exact firstMode_native_bank_memLp_of_good_probes_and_majorant G circle kind i (-1) κ H Bm good hGood hH gm
      (hMiss.mono fun _ h => h.mono fun _ ht => ht.2)
      (fun k => he.mono fun _ h => (h.2 k).2) hGM
      (hBound.mono fun _ h => h.mono fun _ ht => ht.2)
  · filter_upwards [he] with s hs
    exact ⟨hs.1, turn _ _ (fun k => (hs.2 k).1), turn _ _ (fun k => (hs.2 k).2)⟩

end
end Nuttall.DeficitII
