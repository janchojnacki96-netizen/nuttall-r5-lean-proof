import Nuttall.DeficitICauchyLensPhysicalTurn

/-!
A chord lower bound on the entire angular turn, in its existing
physical arclength. It uses monotone model radius, not monotone
physical imaginary part or a common projected tangent direction.
-/

namespace Nuttall.DeficitI

open Complex Set Metric MeasureTheory
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

/-- The arclength increment between two inverse indices is at most
the corresponding parameter increment times the existing speed cap. -/
theorem CauchyRegularCurveData.arclength_sub_le_inv_sub
    {γ v w : ℝ → ℂ} {lo a b hi m M V s t : ℝ}
    (T : CauchyRegularCurveData γ v w lo a b hi m M V)
    (hs : s ∈ Icc 0 (cauchyCurveArclength v a b))
    (ht : t ∈ Icc 0 (cauchyCurveArclength v a b)) (hst : s ≤ t) :
    t-s ≤ V*(cauchyCurveArclengthInv v a lo hi t -
      cauchyCurveArclengthInv v a lo hi s) := by
  let i := cauchyCurveArclengthInv v a lo hi s
  let j := cauchyCurveArclengthInv v a lo hi t
  have hi' : i ∈ Icc a b := T.inverse_mem hs
  have hj' : j ∈ Icc a b := T.inverse_mem ht
  have hij : i ≤ j := T.inverse_strictMonoOn.monotoneOn hs ht hst
  have hc₁ : ContinuousOn (fun x => ‖v x‖) (Icc a i) :=
    T.velocity_continuousOn.norm.mono fun _ hx => T.compact_subset ⟨hx.1, hx.2.trans hi'.2⟩
  have hc₂ : ContinuousOn (fun x => ‖v x‖) (Icc i j) :=
    T.velocity_continuousOn.norm.mono fun _ hx =>
      T.compact_subset ⟨hi'.1.trans hx.1, hx.2.trans hj'.2⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc₁.intervalIntegrable_of_Icc (μ := volume) hi'.1)
    (hc₂.intervalIntegrable_of_Icc (μ := volume) hij)
  change cauchyCurveArclength v a i + cauchyCurveArclength v i j =
    cauchyCurveArclength v a j at hadd
  have hs' : cauchyCurveArclength v a i = s := T.arclength_inverse hs
  have ht' : cauchyCurveArclength v a j = t := T.arclength_inverse ht
  rw [hs', ht'] at hadd
  change t-s ≤ V*(j-i)
  calc
    t-s = cauchyCurveArclength v i j := by linarith only [hadd]
    _ ≤ V*(j-i) := T.subinterval_length_upper hi'.1 hij hj'.2

/-- Uniform chord lower bound on the physical turn; both points use
the original chart and the original true-arclength inverse. -/
theorem PhysicalEndpointInverseCertificate.radial_arclength_chord_lower
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ a b lo μ M : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (side : Bool)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (ha : 0 ≤ a)
    (T : CauchyRegularCurveData (fun r => D.Z (lensTransition ρ c₁ C₁ side r))
      (d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side) (d8PhysicalLensTurnDD D.Z₁ D.Z₂ ρ c₁ C₁ side)
      lo a b S μ M (d8LensTurnSpeedCap dlo)) :
    let ψ := fun u => D.Z (lensTransition ρ c₁ C₁ side u)
    let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side
    let L := cauchyCurveArclength w a b
    let γ := cauchyCurveArclengthParam ψ w a lo S
    let B := ((10/9 : ℝ)*dhi)*d8LensTurnSpeedCap dlo
    ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, B⁻¹*|t-s| ≤ ‖γ t-γ s‖ := by
  intro ψ w L γ B
  let U := (10/9 : ℝ)*dhi
  let V := d8LensTurnSpeedCap dlo
  have hU : 0 < U := by unfold U; positivity
  have hV : 0 < V := by unfold V d8LensTurnSpeedCap; positivity
  have hOrdered (s : ℝ) (hs : s ∈ Icc 0 L) (t : ℝ) (ht : t ∈ Icc 0 L) (hst : s ≤ t) :
      (t-s)/B ≤ ‖γ t-γ s‖ := by
    let i := cauchyCurveArclengthInv w a lo S s
    let j := cauchyCurveArclengthInv w a lo S t
    let p := lensTransition ρ c₁ C₁ side i
    let q := lensTransition ρ c₁ C₁ side j
    have hi : i ∈ Icc a b := T.inverse_mem hs
    have hj : j ∈ Icc a b := T.inverse_mem ht
    have hpN : ‖p‖ = i := lensPoint_norm i side _ (ha.trans hi.1)
    have hqN : ‖q‖ = j := lensPoint_norm j side _ (ha.trans hj.1)
    have hp : p ∈ closedBall (0:ℂ) S := by
      simpa only [Metric.mem_closedBall, dist_zero_right, hpN] using hi.2.trans T.right_open.le
    have hq : q ∈ closedBall (0:ℂ) S := by
      simpa only [Metric.mem_closedBall, dist_zero_right, hqN] using hj.2.trans T.right_open.le
    have hr : (j-i)/U ≤ ‖γ t-γ s‖ := by
      change (j-i)/U ≤ ‖D.Z q-D.Z p‖
      simpa only [hpN, hqN, U] using D.model_radius_gap hdhi hp hq
    have htime : t-s ≤ V*(j-i) := T.arclength_sub_le_inv_sub hs ht hst
    calc
      (t-s)/B ≤ (V*(j-i))/(U*V) :=
        div_le_div_of_nonneg_right htime (mul_nonneg hU.le hV.le)
      _ = (j-i)/U := by field_simp [hU.ne', hV.ne'] <;> ring
      _ ≤ ‖γ t-γ s‖ := hr
  intro s hs t ht
  rw [← div_eq_inv_mul]
  rcases le_total s t with hst|hts
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using hOrdered s hs t ht hst
  · calc
      |t-s|/B = (s-t)/B := by rw [show t-s = -(s-t) by ring,
        abs_neg, abs_of_nonneg (sub_nonneg.mpr hts)]
      _ ≤ ‖γ s-γ t‖ := hOrdered t ht s hs hts
      _ = ‖γ t-γ s‖ := norm_sub_rev _ _

theorem PhysicalEndpointInverseCertificate.turn_arclength_chord_lower
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (side : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hCap : 2*(C₁*ρ) < S) :
    let d := C₁*ρ
    let ψ := fun u => D.Z (lensTransition ρ c₁ C₁ side u)
    let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side
    let L := cauchyCurveArclength w d (2*d)
    let γ := cauchyCurveArclengthParam ψ w d (d/2) S
    let B := ((10/9 : ℝ)*dhi)*d8LensTurnSpeedCap dlo
    ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, B⁻¹*|t-s| ≤ ‖γ t-γ s‖ := by
  exact D.radial_arclength_chord_lower side hdlo hdhi (mul_pos hC hρ).le
    (D.regular_lensTurn side hρ hc hC hsmall hdlo hdhi hCap)

end
end Nuttall.DeficitI
