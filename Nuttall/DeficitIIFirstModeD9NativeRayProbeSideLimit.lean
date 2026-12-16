import Nuttall.DeficitIIFirstModeD9NativeRayExactProbe

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation CurvedRoot
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- The actual native sample sequence approaches its exact ray point
through the correct full half-plane, for either normalized orientation. -/
theorem firstMode_native_ray_probe_tendsto_actual_side
    (G : D10ActualStoppedContour)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (tip : Bool) {a b ρ s τ : ℝ} (hs : 0<s) (hτ : τ≠0)
    (hTip : (G.E tip).chart.tip=cartPoint a (if tip then b else -b))
    (hRad : (G.E tip).ρ=ρ)
    (hOut : (G.E tip).o=if tip then I else -I)
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ))) :
    let k := cartPoint a (if tip then b+(ρ+s) else -b-(ρ+s))
    let U : Set ℂ := if 0<τ then {z | z.re<a} else {z | a<z.re}
    Tendsto (fun n => d10StoppedProbe circle kind τ (κ n) (c61RayIndex G tip) s)
      atTop (𝓝[U] k) := by
  intro k U
  let y := if tip then b+(ρ+s) else -b-(ρ+s)
  let w := fun v : ℝ => cartPoint (a-τ*v) y
  have he : (fun n => d10StoppedProbe circle kind τ (κ n) (c61RayIndex G tip) s) =
      fun n => w (κ n) := by
    funext n
    exact firstMode_native_ray_probe_cartPoint G circle kind tip hs hTip hRad hOut τ (κ n)
  rw [he]
  have hc : Continuous w := by unfold w cartPoint; fun_prop
  have hw : w 0=k := by simp [w,k,y]
  have ht : Tendsto (fun n => w (κ n)) atTop (𝓝 k) := by
    rw [←hw]
    exact (hc.continuousAt (x:=(0:ℝ))).tendsto.comp (hκ.mono_right nhdsWithin_le_nhds)
  have hePos : ∀ᶠ n in atTop, 0<κ n := hκ.eventually self_mem_nhdsWithin
  have hm : ∀ᶠ n in atTop, w (κ n)∈U := by
    filter_upwards [hePos] with n hn
    by_cases h : 0<τ
    · simp only [U,if_pos h,Set.mem_setOf_eq,w,cartPoint_re]
      linarith only [mul_pos h hn]
    · have hneg : τ<0 := lt_of_le_of_ne (le_of_not_gt h) hτ
      simp only [U,if_neg h,Set.mem_setOf_eq,w,cartPoint_re]
      linarith only [mul_neg_of_neg_of_pos hneg hn]
  exact tendsto_nhdsWithin_iff.mpr ⟨ht,hm⟩

end
end Nuttall.DeficitII
