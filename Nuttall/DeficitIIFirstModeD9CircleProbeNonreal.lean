import Nuttall.DeficitIIFirstModeD9NativeCircleHUniformBound

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Metric Nuttall.DeficitI TruncatedDeformation
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- On an actual endpoint cell, every center is nonreal when the radius
is smaller than the endpoint height. The exact normal probes eventually
remain nonreal. Thus passing to the nonreal signed atlas requires no
further transversality or new exclusions on this cell. -/
theorem firstMode_native_circle_probes_eventually_nonreal
    (G : D10ActualStoppedContour)
    {a b : ℝ} (tip : Bool) (cell : Fin 24)
    (child : Fin (d8StoppedArcParents G.E G.N G.R (Sum.inl (tip,.inl cell))).count)
    (hTip : (G.E tip).chart.tip=cartPoint a (if tip then b else -b))
    (hρb : (G.E tip).ρ<b)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (τ : ℝ) :
    let i : FirstModeArc G := ⟨Sum.inl (tip,.inl cell),child⟩
    let A := firstModeNativeSource G i
    ∀ s∈A.support, ∀ᶠ v in 𝓝[>] (0:ℝ),
      (d10StoppedProbe circle kind τ v i s).im≠0 := by
  intro i A s hs
  have hp : A.point s ∈ ((G.E tip).analyticSource (.inl cell)).closedSource :=
    (d8StoppedArcParents G.E G.N G.R i.1).source_subset_parent i.2 hs
  have hr := (G.E tip).nativeCircle_closedSource_subset_sphere cell hp
  have he : ‖A.point s-cartPoint a (if tip then b else -b)‖=(G.E tip).ρ := by
    simpa only [Set.mem_setOf_eq,hTip] using hr
  have ha := Complex.abs_im_le_norm (A.point s-cartPoint a (if tip then b else -b))
  rw [Complex.sub_im,he] at ha
  have him : (A.point s).im≠0 := by
    cases tip
    · simp only [Bool.false_eq_true,if_false,cartPoint_im] at ha
      exact ne_of_lt (by linarith only [(abs_le.mp ha).2,hρb])
    · simp only [if_true,cartPoint_im] at ha
      exact ne_of_gt (by linarith only [(abs_le.mp ha).1,hρb])
  have ho : IsOpen {w : ℂ | w.im≠0} :=
    (isClosed_eq Complex.continuous_im continuous_const).isOpen_compl
  exact (firstMode_stopped_probe_tendsto G circle kind i τ s).eventually (ho.mem_nhds him)

end
end Nuttall.DeficitII
