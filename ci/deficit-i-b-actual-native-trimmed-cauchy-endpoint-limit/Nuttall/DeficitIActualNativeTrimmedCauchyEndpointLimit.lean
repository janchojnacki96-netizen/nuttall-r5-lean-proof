import Nuttall.DeficitICauchyNativeCentralMiddlePaneJump
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory
open scoped Interval Topology
noncomputable section

set_option maxHeartbeats 1000000 in
/-- Remove strict endpoint trimming on the unchanged literal native D9
jump integral. The limit is taken in the native variable using only
its integrability; no bounded derivative of the height graph at an
endpoint (in particular at a turn) is needed. -/
theorem actual_native_trimmed_Cauchy_jump_integral_tendsto
    {ι K : Type*} {l : Filter K} (E : Bool→CauchyLensEndpointAssemblyData)
    (M : Bool→ι→CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool→ℝ) (kind : Bool→ι→D8StoppedContinuationDirection)
    (j : D8StoppedArcIndex E M R) (Hminus : ℝ→D8Row) (Δ : ℝ→D8JumpMatrix)
    (z : ℂ) (k : Fin 2) {a b : ℝ} (hab : a ≤ b)
    (u v : K→ℝ) (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b))
    (hBox : ∀ᶠ i in l, u i∈Icc a b ∧ v i∈Icc a b) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let ε := d8StoppedContourOrientation circle kind j.1
    let G := fun s => cauchyArcCauchyScale (ε:ℂ) *
      (A.tangent s/(A.point s-z)) * (d8RowMul (Hminus s) (Δ s)).ofLp k
    IntervalIntegrable G volume a b →
    Tendsto (fun i => ∫ s in u i..v i, G s) l (𝓝 (∫ s in a..b, G s)) := by
  intro A ε G hInt
  let J := Icc a b
  let F := fun x : ℝ => ∫ s in a..x, G s
  have hPrim (x : ℝ) : ContinuousWithinAt F J x := by
    apply intervalIntegral.continuousWithinAt_primitive (measure_singleton x)
    simpa only [min_self,max_eq_right hab] using hInt
  have hu' : Tendsto u l (𝓝[J] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu,hBox.mono (fun _ h => h.1)⟩
  have hv' : Tendsto v l (𝓝[J] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv,hBox.mono (fun _ h => h.2)⟩
  have hLim := ((hPrim b).tendsto.comp hv').sub ((hPrim a).tendsto.comp hu')
  have he : (fun i => F (v i)-F (u i)) =ᶠ[l] fun i => ∫ s in u i..v i, G s := by
    filter_upwards [hBox] with i hi
    have hA (x : ℝ) (hx : x∈J) : IntervalIntegrable G volume a x :=
      hInt.mono_set (by rw [uIcc_of_le hx.1,uIcc_of_le hab]; exact Icc_subset_Icc_right hx.2)
    have hB : IntervalIntegrable G volume (u i) (v i) :=
      (hA _ hi.1).symm.trans (hA _ hi.2)
    change (∫ s in a..v i, G s)-(∫ s in a..u i, G s) = ∫ s in u i..v i, G s
    rw [← intervalIntegral.integral_add_adjacent_intervals (hA _ hi.1) hB]
    abel
  have hFa : F a=0 := intervalIntegral.integral_same
  have hFb : F b=∫ s in a..b, G s := rfl
  rw [hFa,hFb,sub_zero] at hLim
  exact hLim.congr' he

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_trimmed_Cauchy_jump_integral_tendsto
