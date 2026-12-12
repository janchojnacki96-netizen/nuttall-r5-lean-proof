import Nuttall.DeficitIActualNativeWindowedEventStripExhaustion
import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitICauchyFiniteFaceFlux

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation LensCommonCollar
open scoped Topology BigOperators Interval Matrix
noncomputable section

set_option maxHeartbeats 2000000 in
/-- At a fixed square, sum the genuine trimmed native slabs, then
remove the event strips. The two caps at each common physical
height converge to the same literal H integral; they are not evaluated
at the event's graph/sector contacts. True vertical frame walls survive. -/
theorem actual_stopped_H_fixed_square_from_sorted_slabs
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R₀ lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix)
    (z : ℂ) (k : Fin 2) (T : ℝ) {n : ℕ} (Y : Fin (n+2) → ℝ)
    (hBot : Y 0 = -T) (hTop : Y (Fin.last (n+1)) = T)
    (target : Fin (n+1)) (Native : ℝ → Fin (n+1) → ℂ) :
    let H := fun w => (d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell w).ofLp k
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
  intro H W C V outer A y G trim hHits hInt hCover hLower hUpper hWall hSlabs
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

/-- The final physical exhaustion switches from fixed-square native
window to full arclength only after removing the event strips.
This uses exact integrability of the D9 density and the already
verified literal outer flux, not pointwise continuity at infinity. -/
theorem actual_stopped_H_hRep_of_fixed_square_formulas
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R₀ lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix) (z : ℂ) (k : Fin 2) :
    let H := fun w => (d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell w).ofLp k
    let W := fun w => H w/(w-z)
    let outer := fun T : ℝ =>
      ((∫ x in (-T)..T, W (cartPoint x (-T))) + (∫ y in (-T)..T, W (cartPoint T y)*I)) -
      ((∫ x in (-T)..T, W (cartPoint x T)) + (∫ y in (-T)..T, W (cartPoint (-T) y)*I))
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let y := fun j s => ((A j).point s).im
    let G := fun j s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
        ((A j).tangent s/((A j).point s-z))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    (∀ j, IntegrableOn (G j) (A j).support volume) →
    Tendsto outer atTop (𝓝 0) →
    (∀ᶠ T : ℝ in atTop, H z = cauchyArcCauchyScale 1 * outer T +
      ∑ j, ∫ s in (A j).support ∩ {s : ℝ | |y j s|≤T}, G j s) →
    H z = ∑ j, ∫ s in (A j).support, G j s := by
  intro H W outer A y G hInt hOuter hFixed
  have hNative (j : D8StoppedArcIndex E M R) :
    Tendsto (fun T : ℝ => ∫ s in (A j).support ∩ {s : ℝ | |y j s|≤T}, G j s)
      atTop (𝓝 (∫ s in (A j).support, G j s)) := by
    let μ := volume.restrict (A j).support
    let B := fun T : ℝ => {s : ℝ | |y j s|≤T}
    have hB (T : ℝ) : MeasurableSet (B T) :=
      measurableSet_le (Complex.continuous_im.measurable.comp (A j).point_measurable).abs measurable_const
    have hD : Tendsto (fun T : ℝ => ∫ s, (B T).indicator (G j) s ∂μ)
        atTop (𝓝 (∫ s, G j s ∂μ)) := by
      apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun s => ‖G j s‖)
      · exact Eventually.of_forall (fun T => (hInt j).aestronglyMeasurable.indicator (hB T))
      · exact Eventually.of_forall (fun T => Eventually.of_forall (fun s => by
          by_cases hs : s ∈ B T
          · rw [indicator_of_mem hs]
          · rw [indicator_of_notMem hs,norm_zero]
            exact norm_nonneg _))
      · exact (hInt j).norm
      · exact Eventually.of_forall (fun s =>
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => G j s) atTop (𝓝 (G j s))).congr'
            ((eventually_ge_atTop (|y j s|)).mono (fun T hT =>
              (indicator_of_mem (show s ∈ B T from hT) _).symm)))
    have hEq (T : ℝ) : (∫ s, (B T).indicator (G j) s ∂μ) =
        ∫ s in (A j).support ∩ B T, G j s := by
      rw [integral_indicator (hB T)]
      change (∫ s, G j s ∂((volume.restrict (A j).support).restrict (B T))) = _
      rw [Measure.restrict_restrict (hB T),inter_comm]
    simpa only [hEq] using hD
  have hL := (hOuter.const_mul (cauchyArcCauchyScale 1)).add
    (tendsto_finsetSum (Finset.univ : Finset (D8StoppedArcIndex E M R)) (fun j _ => hNative j))
  rw [mul_zero,zero_add] at hL
  exact tendsto_nhds_unique tendsto_const_nhds (hL.congr' (hFixed.mono (fun _ h => h.symm)))

end
end Nuttall.DeficitI
