import Nuttall.DeficitIIFirstModeD9NativeProbeFarBound
import Nuttall.DeficitIIFirstModeD9NativeRayMajorant

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI
open scoped Topology
noncomputable section

/-- One pointwise majorant for the same samples, combining a compact
bound and cocompact decay on the actual ray. -/
theorem firstMode_native_ray_majorant_of_local_bound_and_far_decay
    (G : D10ActualStoppedContour) (tip : Bool) {a C : ℝ} (hC : 0 ≤ C)
    (hTip : (G.E tip).chart.tip.re = a)
    (hOut : (G.E tip).o = if tip then I else -I)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (τ : ℝ) (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (H : ℂ → D8Row) (good : Set ℂ)
   
    (hFar : ∀ᶠ z : ℂ in cocompact ℂ, z ∈ good → ‖H z‖ ≤ C/‖z‖) :
    let i := c61RayIndex G tip
    let A := firstModeNativeSource G i
    let μ := (volume : Measure ℝ).restrict A.support
    let P := fun (n : ℕ) (s : ℝ) => d10StoppedProbe circle kind τ (κ n) i s
    (∀ᵐ s ∂μ, ∀ᶠ n in atTop, P n s∈good) →
    (∀ L : ℝ, 0<L → ∃ M : ℝ, 0≤M ∧
      ∀ᵐ s ∂μ, ‖A.point s‖ < L → ∀ᶠ n in atTop, ‖H (P n s)‖ ≤ M) →
    ∃ g : ℝ → ℝ, MemLp g 2 μ ∧
      ∀ᵐ s ∂μ, ∀ᶠ n in atTop, ‖H (P n s)‖ ≤ ‖g s‖ := by
  intro i A μ P hMiss hNear
  have far' : ∀ᶠ z : ℂ in cocompact ℂ, z ∉ goodᶜ → ‖H z‖ ≤ C/‖z‖ :=
    hFar.mono (fun _ hz h => hz (by simpa only [mem_compl_iff,not_not] using h))
  obtain ⟨R,hR,hF⟩ :=
    firstMode_native_probe_far_bound_of_cocompact_decay G circle kind i τ κ hκ H goodᶜ hC far'
  let w : ℂ := ((a+1:ℝ):ℂ)
  let L : ℝ := max R ‖w‖
  have hL : 0 < L := hR.trans_le (le_max_left _ _)
  obtain ⟨M,hM,hMNear⟩ := hNear L hL
  let c := C + M*(L+‖w‖)
  have hc : C≤c := le_add_of_nonneg_right (by positivity)
  have hcp : 0≤c := hC.trans hc
  obtain ⟨hLp,hDom⟩ := firstMode_native_ray_reciprocal_majorant G tip hcp hTip hOut
  let g : ℝ → ℝ := fun s => (4*c)*‖(A.point s-w)⁻¹‖
  have hLp' : MemLp g 2 μ := hLp
  refine ⟨g,hLp',?_⟩
  have hS : ∀ᵐ s ∂μ, s∈A.support := ae_restrict_mem A.support_measurable
  filter_upwards [hS,hMiss,hMNear] with s hs hms hNearS
  by_cases hn : ‖A.point s‖ < L
  · have hw : w.re = a+1 := Complex.ofReal_re _
    have hShift : (1:ℝ) ≤ w.re-a := by rw [hw]; linarith
    have hGap : 1 ≤ ‖A.point s-w‖ :=
      c101_native_ray_closed_source_gap G tip w hTip hOut hShift (A.point s)
        (subset_closure ⟨s,hs,rfl⟩)
    have hPos : 0 < ‖A.point s-w‖ := zero_lt_one.trans_le hGap
    have hSize : ‖A.point s-w‖ ≤ L+‖w‖ :=
      (norm_sub_le _ _).trans (add_le_add_left hn.le _)
    have hMg : M ≤ g s := by
      have hh := mul_le_mul_of_nonneg_left hSize hM
      have hNon : 0 ≤ M*(L+‖w‖) := by positivity
      have hMul : M*‖A.point s-w‖ ≤ 4*c := by
        dsimp [c]
        linarith only [hh,hC,hNon]
      change M ≤ (4*c) * ‖(A.point s-w)⁻¹‖
      rw [norm_inv,←div_eq_mul_inv]
      exact (le_div_iff₀ hPos).mpr hMul
    have hGn : 0≤g s := hM.trans hMg
    exact (hNearS hn).mono (fun n h => (h.trans hMg).trans_eq (Real.norm_of_nonneg hGn).symm)
  · have hn' := le_of_not_gt hn
    have hPs : 0 < ‖A.point s‖ := hL.trans_le hn'
    have hR' : R ≤ ‖A.point s‖ := (le_max_left _ _).trans hn'
    have hW : ‖w‖ ≤ ‖A.point s‖ := (le_max_right _ _).trans hn'
    have hAvoid : ∀ᶠ n in atTop, P n s ∉ goodᶜ :=
      hms.mono (fun _ z => by simpa only [mem_compl_iff,not_not] using z)
    have hGs : (2*c)/‖A.point s‖ ≤ g s := hDom s hs hW hPs
    have hGn : 0≤g s := (by positivity : 0≤(2*c)/‖A.point s‖).trans hGs
    exact (hF s hR' hAvoid).mono (fun n h => calc
      ‖H (P n s)‖ ≤ (2*C)/‖A.point s‖ := h
      _ ≤ (2*c)/‖A.point s‖ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hPs.le
      _ ≤ ‖g s‖ := by rw [Real.norm_of_nonneg hGn]; exact hGs)

/-- On either literal vertical ray, one reciprocal kernel handles both
the far field and the bounded-height part. Only the latter needs a
local bound, which can depend on its cutoff. No finite-measure claim is
made for the ray and no auxiliary bank or contour is used. -/
theorem firstMode_native_ray_bank_memLp_of_local_bound_and_far_decay
    (G : D10ActualStoppedContour) (tip : Bool) {a C : ℝ} (hC : 0 ≤ C)
    (hTip : (G.E tip).chart.tip.re = a)
    (hOut : (G.E tip).o = if tip then I else -I)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (τ : ℝ) (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (H : ℂ → D8Row) (B : ℝ → D8Row) (good : Set ℂ)
    (hGood : MeasurableSet good) (hH : ContinuousOn H good)
    (hFar : ∀ᶠ z : ℂ in cocompact ℂ, z ∈ good → ‖H z‖ ≤ C/‖z‖) :
    let i := c61RayIndex G tip
    let A := firstModeNativeSource G i
    let μ := (volume : Measure ℝ).restrict A.support
    let P := fun (n : ℕ) (s : ℝ) => d10StoppedProbe circle kind τ (κ n) i s
    (∀ᵐ s ∂μ, ∀ᶠ n in atTop, P n s∈good) →
    (∀ k : Fin 2, ∀ᵐ s ∂μ,
      Tendsto (fun n => (H (P n s)).ofLp k) atTop (𝓝 ((B s).ofLp k))) →
    (∀ L : ℝ, 0<L → ∃ M : ℝ, 0≤M ∧
      ∀ᵐ s ∂μ, ‖A.point s‖ < L → ∀ᶠ n in atTop, ‖H (P n s)‖ ≤ M) →
    MemLp B 2 μ := by
  intro i A μ P hMiss hCoord hNear
  obtain ⟨g,hg,hNorm⟩ := firstMode_native_ray_majorant_of_local_bound_and_far_decay
    G tip hC hTip hOut circle kind τ κ hκ H good hFar hMiss hNear
  exact firstMode_native_bank_memLp_of_good_probes_and_majorant
    G circle kind i τ κ H B good hGood hH g hMiss hCoord hg hNorm

/-- If the bank is already measurable, no ambient continuity or
measurability of the stopped row is needed. -/
theorem firstMode_native_ray_measurable_bank_memLp_of_local_bound_and_far_decay
    (G : D10ActualStoppedContour) (tip : Bool) {a C : ℝ} (hC : 0 ≤ C)
    (hTip : (G.E tip).chart.tip.re = a)
    (hOut : (G.E tip).o = if tip then I else -I)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (τ : ℝ) (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (H : ℂ → D8Row) (B : ℝ → D8Row) (good : Set ℂ)
   
    (hFar : ∀ᶠ z : ℂ in cocompact ℂ, z ∈ good → ‖H z‖ ≤ C/‖z‖) :
    let i := c61RayIndex G tip
    let A := firstModeNativeSource G i
    let μ := (volume : Measure ℝ).restrict A.support
    let P := fun (n : ℕ) (s : ℝ) => d10StoppedProbe circle kind τ (κ n) i s
    AEStronglyMeasurable B μ →
    (∀ᵐ s ∂μ, ∀ᶠ n in atTop, P n s∈good) →
    (∀ k : Fin 2, ∀ᵐ s ∂μ,
      Tendsto (fun n => (H (P n s)).ofLp k) atTop (𝓝 ((B s).ofLp k))) →
    (∀ L : ℝ, 0<L → ∃ M : ℝ, 0≤M ∧
      ∀ᵐ s ∂μ, ‖A.point s‖ < L → ∀ᶠ n in atTop, ‖H (P n s)‖ ≤ M) →
    MemLp B 2 μ := by
  intro i A μ P hB hMiss hCoord hNear
  obtain ⟨g,hg,hBound⟩ := firstMode_native_ray_majorant_of_local_bound_and_far_decay
    G tip hC hTip hOut circle kind τ κ hκ H good hFar hMiss hNear
  have hAll := ae_all_iff.mpr hCoord
  apply hg.of_le hB
  filter_upwards [hAll,hBound] with s hCoords hNorm
  have hProd : Tendsto (fun n => (H (P n s)).ofLp) atTop (𝓝 ((B s).ofLp)) :=
    tendsto_pi_nhds.mpr hCoords
  have hLim : Tendsto (fun n => H (P n s)) atTop (𝓝 (B s)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).continuousAt.tendsto.comp hProd
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hLim) hNorm

end
end Nuttall.DeficitII
