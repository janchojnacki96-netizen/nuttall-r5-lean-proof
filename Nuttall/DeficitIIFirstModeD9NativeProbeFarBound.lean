import Nuttall.DeficitIIFirstModeD9NativeBankMajorant
import Mathlib.Topology.MetricSpace.Bounded

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI
open scoped Topology
noncomputable section

/-- At a fixed point of an exact native source, the signed probe tends
to that very point. No restriction on direction or on the support of
the source is needed for this identity. -/
theorem firstMode_stopped_probe_tendsto
    (G : D10ActualStoppedContour)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (i : FirstModeArc G) (τ s : ℝ) :
    Tendsto (fun v => d10StoppedProbe circle kind τ v i s)
      (𝓝[>] (0:ℝ)) (𝓝 ((firstModeNativeSource G i).point s)) := by
  let P := fun v : ℝ => d10StoppedProbe circle kind τ v i s
  have hc : Continuous P := by unfold P d10StoppedProbe; fun_prop
  have hz : P 0 = (firstModeNativeSource G i).point s := by
    simp [P,d10StoppedProbe]
  rw [←hz]
  exact hc.continuousAt.continuousWithinAt

/-- Transfer a far-field reciprocal norm bound to the exact sampled
probes on the far part of either native ray (or any other native
source). The center value itself need not lie off the source. -/
theorem firstMode_native_probe_far_bound_of_cocompact_decay
    {V : Type*} [NormedAddCommGroup V]
    (G : D10ActualStoppedContour)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (i : FirstModeArc G) (τ : ℝ) (κ : ℕ → ℝ)
    (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ)))
    (H : ℂ → V) (bad : Set ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hFar : ∀ᶠ z : ℂ in cocompact ℂ, z ∉ bad → ‖H z‖ ≤ C/‖z‖) :
    let A := firstModeNativeSource G i
    ∃ R : ℝ, 0 < R ∧ ∀ s : ℝ, R ≤ ‖A.point s‖ →
      (∀ᶠ n in atTop, d10StoppedProbe circle kind τ (κ n) i s ∉ bad) →
      ∀ᶠ n in atTop, ‖H (d10StoppedProbe circle kind τ (κ n) i s)‖ ≤
        (2*C)/‖A.point s‖ := by
  intro A
  rw [← Metric.cobounded_eq_cocompact] at hFar
  obtain ⟨r,_,hF⟩ :=
    (Metric.hasBasis_cobounded_compl_ball (0:ℂ)).eventually_iff.mp hFar
  refine ⟨2*(max r 0+1),by positivity,?_⟩
  intro s hs hMiss
  let P := fun n => d10StoppedProbe circle kind τ (κ n) i s
  have hP : Tendsto P atTop (𝓝 (A.point s)) :=
    (firstMode_stopped_probe_tendsto G circle kind i τ s).comp hκ
  have hPos : 0 < ‖A.point s‖ := by
    have hm : 0 ≤ max r 0 := le_max_right _ _
    linarith only [hm,hs]
  have hm : ∀ᶠ n in atTop, ‖A.point s‖/2 < ‖P n‖ :=
    (continuous_norm.continuousAt.tendsto.comp hP).eventually
      (Ioi_mem_nhds (half_lt_self hPos))
  filter_upwards [hm,hMiss] with n hn hb
  have hPr : r ≤ ‖P n‖ := by
    have hr := le_max_left r (0:ℝ)
    linarith only [hr,hs,hn]
  have hFb : P n ∈ (ball (0:ℂ) r)ᶜ := by
    rwa [mem_compl_iff,mem_ball,dist_zero_right,not_lt]
  calc
    ‖H (P n)‖ ≤ C/‖P n‖ := hF hFb hb
    _ ≤ C/(‖A.point s‖/2) := div_le_div_of_nonneg_left hC (half_pos hPos) hn.le
    _ = (2*C)/‖A.point s‖ := by ring

end
end Nuttall.DeficitII
