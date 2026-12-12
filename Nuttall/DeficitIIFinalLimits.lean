import Nuttall.DeficitIIReciprocalConclusion

/-! Tempo.tex §10: the two first-order limits follow solely from (2)
and eventual positivity of the actual real deficit. -/
namespace Nuttall.DeficitII

open Filter
open scoped Topology

/-- The reciprocal residual (2) implies both advertised limits.
No sign-window, monotonicity or independent limit-two theorem is used. -/
theorem tendsto_tempo_limits_of_reciprocal
    (h2 : Tendsto (fun r : ℕ =>
      2*(r : ℝ)/tempoActualDeficit r-
        (tempoL (r : ℝ)+1))
      atTop (𝓝 0))
    (hpos : ∀ᶠ r : ℕ in atTop,
      0 < tempoActualDeficit r) :
    Tendsto (fun r : ℕ =>
      (2-((kernelIntegrationOrder r).toNat : ℝ)/(r : ℝ))*
        Real.log (r : ℝ)) atTop (𝓝 2) ∧
    Tendsto (fun r : ℕ =>
      ((kernelIntegrationOrder r).toNat : ℝ)/(r : ℝ))
      atTop (𝓝 2) := by
  let ell (r : ℕ) := Real.log (r : ℝ)
  let d := tempoActualDeficit
  let E (r : ℕ) :=
    2*(r : ℝ)/d r-(tempoL (r : ℝ)+1)

  have hLog : Tendsto ell atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

  have hE : Tendsto E atTop (𝓝 0) := h2

  have hLL :
      Tendsto (fun r : ℕ => Real.log (ell r)/ell r)
        atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      hLog

  have hC :
      Tendsto (fun r : ℕ => (1-Real.log Real.pi)/ell r)
        atTop (𝓝 0) :=
    (tendsto_const_nhds
      (x := (1-Real.log Real.pi))).div_atTop hLog

  have hEDiv :
      Tendsto (fun r : ℕ => E r/ell r) atTop (𝓝 0) :=
    hE.div_atTop hLog

  have hnormalized : Tendsto (fun r : ℕ =>
      (2*(r : ℝ)/d r)/ell r) atTop (𝓝 1) := by
    have H₀ := (tendsto_const_nhds (x := (1 : ℝ))).sub hLL
    have H₁ := H₀.add hC
    have H := H₁.add hEDiv
    simp only [sub_zero,add_zero] at H
    refine H.congr' ?_
    filter_upwards [
      hLog.eventually (eventually_gt_atTop (0 : ℝ))]
      with r hl
    have hl0 : 0 < ell r := hl
    change 1-Real.log (ell r)/ell r+
      (1-Real.log Real.pi)/ell r+
      E r/ell r = (2*(r : ℝ)/d r)/ell r
    apply (eq_div_iff hl0.ne').2
    simp only [
      add_mul,sub_mul,one_mul,
      div_mul_cancel₀ _ hl0.ne']
    dsimp only [
      E,ell,tempoL,
      Nuttall.DeficitI.secondOrderWindowDenom]
    ring

  have hscaled :
      Tendsto (fun r : ℕ => (d r/(r : ℝ))*ell r)
        atTop (𝓝 2) := by
    have H :=
      (tendsto_const_nhds (x := (2 : ℝ))).div
        hnormalized one_ne_zero
    simp only [div_one] at H
    refine H.congr' ?_
    filter_upwards [
      hpos,
      hLog.eventually (eventually_gt_atTop (0 : ℝ)),
      eventually_gt_atTop (0 : ℕ)] with r hd hl hr

    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    have hd0 : 0 < d r := hd
    have hl0 : 0 < ell r := hl

    have hden : 0 < (2*(r : ℝ)/d r)/ell r :=
      div_pos
        (div_pos (mul_pos (by norm_num) hrR) hd0)
        hl0

    change 2/((2*(r : ℝ)/d r)/ell r) =
      (d r/(r : ℝ))*ell r

    apply (div_eq_iff hden.ne').2
    field_simp [hrR.ne',hd0.ne',hl0.ne'] <;> ring

  have hfrac :
      Tendsto (fun r : ℕ => d r/(r : ℝ))
        atTop (𝓝 0) := by
    refine (hscaled.div_atTop hLog).congr' ?_
    filter_upwards [
      hLog.eventually (eventually_gt_atTop (0 : ℝ))]
      with r hl
    have hl0 : 0 < ell r := hl
    change ((d r/(r : ℝ))*ell r)/ell r =
      d r/(r : ℝ)
    exact mul_div_cancel_right₀ _ hl0.ne'

  have hdef (r : ℕ) (hr : 0 < r) :
      d r/(r : ℝ) =
        2-((kernelIntegrationOrder r).toNat : ℝ)/(r : ℝ) := by
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    change
      (2*(r : ℝ)-((kernelIntegrationOrder r).toNat : ℝ))/
        (r : ℝ) =
      2-((kernelIntegrationOrder r).toNat : ℝ)/(r : ℝ)
    rw [sub_div,mul_div_cancel_right₀ _ hrR.ne']

  constructor
  · refine hscaled.congr' ?_
    filter_upwards [
      eventually_gt_atTop (0 : ℕ)] with r hr
    exact congrArg
      (fun x : ℝ => x*ell r) (hdef r hr)

  · have H :=
      (tendsto_const_nhds (x := (2 : ℝ))).sub hfrac
    simp only [sub_zero] at H
    refine H.congr' ?_
    filter_upwards [
      eventually_gt_atTop (0 : ℕ)] with r hr
    change 2-d r/(r : ℝ) =
      ((kernelIntegrationOrder r).toNat : ℝ)/(r : ℝ)
    rw [hdef r hr]
    ring

/-- Both final limits, with the same explicit analytical input as A5. -/
theorem tendsto_tempo_limits_of_negative_witness
    (hWitness : ∀ t₀ : ℝ, 0 < t₀ →
      TempoNegativeHankelWitness t₀) :
    Tendsto (fun r : ℕ =>
      (2-((kernelIntegrationOrder r).toNat : ℝ)/(r : ℝ))*
        Real.log (r : ℝ)) atTop (𝓝 2) ∧
    Tendsto (fun r : ℕ =>
      ((kernelIntegrationOrder r).toNat : ℝ)/(r : ℝ))
      atTop (𝓝 2) := by
  exact tendsto_tempo_limits_of_reciprocal
    (tendsto_tempo_reciprocal_deficit_error_of_negative_witness
      hWitness)
    ((eventually_tempo_reciprocal_error_le
      hWitness 1 zero_lt_one).mono
      (fun _ H => H.1))

end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.tendsto_tempo_limits_of_reciprocal
#print axioms Nuttall.DeficitII.tendsto_tempo_limits_of_negative_witness
