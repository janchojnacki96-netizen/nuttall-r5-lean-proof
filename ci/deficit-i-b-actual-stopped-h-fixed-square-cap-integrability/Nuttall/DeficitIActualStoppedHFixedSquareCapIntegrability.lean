import Nuttall.DeficitIActualStoppedHSortedSquareExhaustion
import Mathlib.Order.Filter.Finite

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation LensCommonCollar
open scoped Topology Interval
noncomputable section

/-- Actual event neighborhoods yield one shared trim on which both
literal weighted horizontal caps of every finite square slab are
interval integrable. The zero level can use its exact real-middle
result; only the individual event neighborhoods are consumed here. -/
theorem actual_stopped_H_fixed_square_caps_eventually_intervalIntegrable
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ)
    (z : ℂ) (k : Fin 2) (T : ℝ) {n : ℕ} (Y : Fin (n+2) → ℝ) :
    let W := fun w => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell w).ofLp k/(w-z)
    (∀ i : Fin (n+2), ∀ᶠ t : ℝ in 𝓝 (Y i),
      IntervalIntegrable (fun x : ℝ => W (cartPoint x t)) volume (-T) T) →
    ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i : Fin (n+1),
      ∀ t∈({Y i.castSucc+δ,Y i.succ-δ} : Set ℝ),
        IntervalIntegrable (fun x : ℝ => W (cartPoint x t)) volume (-T) T := by
  intro W hI
  apply Filter.eventually_all.2
  intro i
  have hL : Tendsto (fun δ : ℝ => Y i.castSucc+δ) (𝓝 (0 : ℝ)) (𝓝 (Y i.castSucc)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add
      (tendsto_id : Tendsto (fun δ : ℝ => δ) (𝓝 0) (𝓝 0)) :
      Tendsto (fun δ : ℝ => Y i.castSucc+δ) (𝓝 0) (𝓝 (Y i.castSucc+0)))
  have hR : Tendsto (fun δ : ℝ => Y i.succ-δ) (𝓝 (0 : ℝ)) (𝓝 (Y i.succ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub
      (tendsto_id : Tendsto (fun δ : ℝ => δ) (𝓝 0) (𝓝 0)) :
      Tendsto (fun δ : ℝ => Y i.succ-δ) (𝓝 0) (𝓝 (Y i.succ-0)))
  filter_upwards [(hL.mono_left nhdsWithin_le_nhds).eventually (hI i.castSucc),
    (hR.mono_left nhdsWithin_le_nhds).eventually (hI i.succ)] with δ hA hB
  intro t ht
  rcases Set.mem_insert_iff.mp ht with he|he
  · rw [he]
    exact hA
  · rw [Set.mem_singleton_iff.mp he]
    exact hB

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_fixed_square_caps_eventually_intervalIntegrable
