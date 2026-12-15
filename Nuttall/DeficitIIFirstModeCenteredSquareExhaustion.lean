import Nuttall.DeficitIIFirstModeSquareConstantResidue
import Nuttall.DeficitIIGenericFixedSquareLimit

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation
open scoped Topology BigOperators Interval Matrix
noncomputable section

/-- Shift the residue, not the jump. The finite-square identities
are those of the original row, with the original native boundary
traces. Only the centered outer flux is required to tend to zero. -/
theorem c114_native_centered_rep_of_raw_squares
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M)
    (H : ℂ → D8Row) (V : D8Row)
    (circle : Bool → ℝ)
    (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix)
    (z : ℂ) (k : Fin 2) :
    let h := fun w => (H w).ofLp k
    let v := V.ofLp k
    let A := d10StoppedSource E M R
    let y := fun j s => ((A j).point s).im
    let G := fun j s =>
      (cauchyArcCauchyScale (d10StoppedOrientation circle kind j : ℂ) *
        ((A j).tangent s/((A j).point s-z))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    let W := fun w => h w/(w-z)
    (∀ j, IntegrableOn (G j) (A j).support volume) →
    Tendsto (c113SquareFlux (fun w => h w-v) z) atTop (𝓝 0) →
    (∀ᶠ T : ℝ in atTop,
      (-T < z.im ∧ z.im < T) ∧ (-T < z.re ∧ z.re < T) ∧
      IntervalIntegrable (fun x => W (cartPoint x (-T))) volume (-T) T ∧
      IntervalIntegrable (fun y => W (cartPoint T y)*I) volume (-T) T ∧
      IntervalIntegrable (fun x => W (cartPoint x T)) volume (-T) T ∧
      IntervalIntegrable (fun y => W (cartPoint (-T) y)*I) volume (-T) T ∧
      h z = cauchyArcCauchyScale 1 * c113SquareFlux h z T +
        ∑ j, ∫ s in (A j).support ∩ {s : ℝ | |y j s|≤T}, G j s) →
    h z = v + ∑ j, ∫ s in (A j).support, G j s := by
  intro h v A y G W hInt hLim hSq
  let Hc : ℂ → D8Row := fun w => WithLp.toLp 2 (fun i : Fin 2 => (H w).ofLp i-V.ofLp i)
  have he (w : ℂ) : (Hc w).ofLp k = h w-v := rfl
  have hc : cauchyArcCauchyScale 1 * (2*(Real.pi:ℂ)*I) = 1 := by
    have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    unfold cauchyArcCauchyScale
    push_cast
    field_simp [hπ,Complex.I_ne_zero]
  have hFin : ∀ᶠ T : ℝ in atTop, h z-v =
      cauchyArcCauchyScale 1 * c113SquareFlux (fun w => h w-v) z T +
        ∑ j, ∫ s in (A j).support ∩ {s : ℝ | |y j s|≤T}, G j s := by
    filter_upwards [hSq] with T ht
    obtain ⟨hZi,hZr,hB,hR,hU,hL,hFormula⟩ := ht
    rw [c113_square_flux_subtract_const h v z T hZi hZr hB hR hU hL,
      mul_sub, ←mul_assoc, hc, one_mul]
    rw [hFormula]
    ring
  have hRep :=
    native_row_hRep_of_fixed_square_formulas E M R Hc circle kind Hminus Δ z k
      hInt (by simpa only [he,c113SquareFlux] using hLim)
      (by simpa only [he,c113SquareFlux] using hFin)
  rw [he] at hRep
  linear_combination hRep

end
end Nuttall.DeficitII
