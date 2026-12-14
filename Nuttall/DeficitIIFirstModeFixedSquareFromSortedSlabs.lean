import Nuttall.DeficitIActualNativeWindowedEventStripExhaustion
import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitICauchyFiniteFaceFlux

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation LensCommonCollar
open scoped Topology BigOperators Interval Matrix
noncomputable section

set_option maxHeartbeats 2000000 in
/-- At a fixed square, sum the genuine trimmed native slabs, then
remove the event strips. The two caps at each common physical
height converge to the same literal H integral; they are not evaluated
at the event's graph/sector contacts. True vertical frame walls survive. -/
theorem firstMode_fixed_square_from_sorted_slabs
    (H : ℂ → ℂ) (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix)
    (z : ℂ) (k : Fin 2) (T : ℝ) {n : ℕ} (Y : Fin (n+2) → ℝ)
    (hBot : Y 0 = -T) (hTop : Y (Fin.last (n+1)) = T)
    (target : Fin (n+1)) (Native : ℝ → Fin (n+1) → ℂ) :
    let W := fun w => H w/(w-z)
    let C := fun y => graphHorizontal W y (-T) T
    let V := fun y => W (cartPoint T y)*I-W (cartPoint (-T) y)*I
    let outer := (C (-T) + (∫ y in (-T)..T, W (cartPoint T y)*I)) -
      (C T + (∫ y in (-T)..T, W (cartPoint (-T) y)*I))
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let y := fun j s => ((A j).point s).im
    let G := fun j s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
        ((A j).tangent s/((A j).point s-z))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    let trim := fun j δ => ((A j).support ∩ {s : ℝ | ∀ v∈Set.range Y, δ≤|y j s-v|}) ∩ {s : ℝ | |y j s|≤T}
    (∀ j, ((A j).support ∩ y j ⁻¹' Set.range Y).Finite) →
    (∀ j, IntegrableOn (G j) (A j).support volume) →
    (∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∑ i, Native δ i = ∑ j, ∫ s in trim j δ, G j s) →
    (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => C (Y i.castSucc+δ)) (𝓝[>] (0:ℝ)) (𝓝 (C (Y i.castSucc)))) →
    (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => C (Y i.succ-δ)) (𝓝[>] (0:ℝ)) (𝓝 (C (Y i.succ)))) →
    Tendsto (fun δ : ℝ => ∑ i : Fin (n+1), ∫ t in (Y i.castSucc+δ)..(Y i.succ-δ), V t)
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t in (-T)..T, W (cartPoint T t)*I) -
        (∫ t in (-T)..T, W (cartPoint (-T) t)*I))) →
    (∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i : Fin (n+1),
      (if i=target then H z else 0) =
        cauchyArcCauchyScale 1 *
          (C (Y i.castSucc+δ)-C (Y i.succ-δ) +
            (∫ t in (Y i.castSucc+δ)..(Y i.succ-δ), V t)) + Native δ i) →
    H z = cauchyArcCauchyScale 1 * outer +
      ∑ j, ∫ s in (A j).support ∩ {s : ℝ | |y j s|≤T}, G j s := by
  intro W C V outer A y G trim hHits hInt hCover hLower hUpper hWall hSlabs
  classical
  have hEvent : (Set.range Y).Finite := Set.finite_range _
  have hNative : Tendsto (fun δ : ℝ => ∑ i, Native δ i) (𝓝[>] (0:ℝ))
      (𝓝 (∑ j, ∫ s in (A j).support ∩ {s : ℝ | |y j s|≤T}, G j s)) :=
    (actual_native_windowed_event_strips_exhaust_literal_Cauchy_integrals E M R
      circle kind Hminus Δ z k hEvent T hHits hInt).congr' (hCover.mono (fun _ h => h.symm))
  have hCaps : (∑ i : Fin (n+1), C (Y i.castSucc)) -
      (∑ i : Fin (n+1), C (Y i.succ)) = C (-T)-C T := by
    have hL := Fin.sum_univ_castSucc (fun e : Fin (n+2) => C (Y e))
    have hR := Fin.sum_univ_succ (fun e : Fin (n+2) => C (Y e))
    rw [hBot] at hR
    rw [hTop] at hL
    linear_combination hR - hL
  have hCT := (tendsto_finsetSum (Finset.univ : Finset (Fin (n+1))) (fun i _ => hLower i)).sub
    (tendsto_finsetSum (Finset.univ : Finset (Fin (n+1))) (fun i _ => hUpper i))
  rw [hCaps] at hCT
  have hLim := (((hCT.add hWall).const_mul (cauchyArcCauchyScale 1)).add hNative)
  have hOuter : C (-T)-C T +
      ((∫ t in (-T)..T, W (cartPoint T t)*I)-(∫ t in (-T)..T, W (cartPoint (-T) t)*I)) = outer := by
    dsimp only [outer]
    ring
  rw [hOuter] at hLim
  have hEq : (fun _ : ℝ => H z) =ᶠ[𝓝[>] (0:ℝ)]
      (fun δ : ℝ => cauchyArcCauchyScale 1 *
        (((∑ i : Fin (n+1), C (Y i.castSucc+δ)) -
          (∑ i : Fin (n+1), C (Y i.succ-δ))) +
          (∑ i : Fin (n+1), ∫ t in (Y i.castSucc+δ)..(Y i.succ-δ), V t)) + ∑ i, Native δ i) := by
    filter_upwards [hSlabs] with δ hSlab
    have hh := Finset.sum_congr (show (Finset.univ : Finset (Fin (n+1))) = Finset.univ from rfl)
      (fun i _ => hSlab i)
    simpa only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,← Finset.mul_sum] using hh
  exact tendsto_nhds_unique tendsto_const_nhds (hLim.congr' hEq.symm)


end
end Nuttall.DeficitII
