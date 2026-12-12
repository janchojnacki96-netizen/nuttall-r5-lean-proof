import Nuttall.DeficitIActualStoppedHGrowingSquareWalls
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation LensCommonCollar
open scoped Topology Interval BigOperators
noncomputable section

/-- Restore the full two vertical walls at fixed T after the common
trim shrinks. Exact finite additivity of the continuous primitives
is used, not point values at individual height events. -/
theorem actual_stopped_H_growing_square_vertical_trim_tendsto
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R₀ lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (z : ℂ) (k : Fin 2) (T : ℝ) {n : ℕ} (Y : Fin (n+2) → ℝ)
    (hBot : Y 0 = -T) (hTop : Y (Fin.last (n+1)) = T) :
    let H := fun w => (d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell w).ofLp k
    let W := fun w => H w/(w-z)
    let R := fun y => W (cartPoint T y)*I
    let L := fun y => W (cartPoint (-T) y)*I
    Continuous R → Continuous L →
    Tendsto (fun δ : ℝ => ∑ i : Fin (n+1),
      ∫ t in (Y i.castSucc+δ)..(Y i.succ-δ), R t-L t)
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t in (-T)..T, R t) - (∫ t in (-T)..T, L t))) := by
  intro H W R L hR hL
  let v := fun y => R y-L y
  have hV : Continuous v := hR.sub hL
  let P := fun s => ∫ t in (-T)..s, v t
  have hP : Continuous P :=
    intervalIntegral.continuous_primitive (fun a b => hV.intervalIntegrable a b) (-T)
  have hEq (a b : ℝ) : (∫ t in a..b, v t) = P b-P a := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hV.intervalIntegrable (-T) a) (hV.intervalIntegrable a b)
    change P a + (∫ t in a..b, v t) = P b at h
    linear_combination h
  have hLim (i : Fin (n+1)) :
      Tendsto (fun δ : ℝ => ∫ t in (Y i.castSucc+δ)..(Y i.succ-δ), v t)
        (𝓝[>] (0:ℝ)) (𝓝 (P (Y i.succ)-P (Y i.castSucc))) := by
    have hLo : Tendsto (fun δ : ℝ => Y i.castSucc+δ) (𝓝[>] (0:ℝ)) (𝓝 (Y i.castSucc)) := by
      have hC : ContinuousAt (fun δ : ℝ => Y i.castSucc+δ) 0 := continuousAt_const.add continuousAt_id
      simpa only [add_zero] using (hC.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ)))
    have hHi : Tendsto (fun δ : ℝ => Y i.succ-δ) (𝓝[>] (0:ℝ)) (𝓝 (Y i.succ)) := by
      have hC : ContinuousAt (fun δ : ℝ => Y i.succ-δ) 0 := continuousAt_const.sub continuousAt_id
      simpa only [sub_zero] using (hC.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ)))
    have h₀ : Tendsto (fun δ : ℝ => P (Y i.castSucc+δ)) _ _ :=
      ((show ContinuousAt P (Y i.castSucc) from hP.continuousAt).tendsto).comp hLo
    have h₁ : Tendsto (fun δ : ℝ => P (Y i.succ-δ)) _ _ :=
      ((show ContinuousAt P (Y i.succ) from hP.continuousAt).tendsto).comp hHi
    simpa only [hEq] using h₁.sub h₀
  have hTotal := tendsto_finsetSum (Finset.univ : Finset (Fin (n+1))) (fun i _ => hLim i)
  have hTel : (∑ i : Fin (n+1), (P (Y i.succ)-P (Y i.castSucc))) = P T-P (-T) := by
    rw [Finset.sum_sub_distrib]
    have hA := Fin.sum_univ_succ (fun i : Fin (n+2) => P (Y i))
    have hB := Fin.sum_univ_castSucc (fun i : Fin (n+2) => P (Y i))
    rw [hBot] at hA
    rw [hTop] at hB
    linear_combination hB - hA
  have hW : P T-P (-T) = (∫ t in (-T)..T, R t) - (∫ t in (-T)..T, L t) := by
    rw [←hEq]
    exact intervalIntegral.integral_sub (hR.intervalIntegrable _ _) (hL.intervalIntegrable _ _)
  rw [hTel,hW] at hTotal
  exact hTotal

end
end Nuttall.DeficitI
