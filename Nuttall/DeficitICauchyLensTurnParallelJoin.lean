import Nuttall.DeficitICauchyLensPhysicalTurn

/-!
Physical contact between the actual angular turn and the immediately
following parallel lens arc. The same inverse chart, model curve,
velocity, and acceleration are used through the right guard. On this
guard the source is exactly the horizontal-model curve from the
height calculation, not a second or extended physical support.
-/

namespace Nuttall.DeficitI

open Complex Set Metric MeasureTheory
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

/-- Quantitative model jet on the parallel region. The half-radius
constraint gives the same order of acceleration as on the turn. -/
theorem d8LensHorizontal_jet_norm_upper
    {m r : ℝ} (hm : 0 ≤ m) (hr : 0 < r) (hmr : m ≤ r / 2) :
    ‖lensHorizontalD m r‖ ≤ 2 ∧ ‖lensHorizontalDD m r‖ ≤ 2 / r := by
  let u := Real.sqrt (r^2 - m^2)
  have hmr₂ := pow_le_pow_left₀ hm hmr 2
  have hh : r / 2 ≤ u := Real.le_sqrt_of_sq_le (by
    nlinarith only [hmr₂, sq_nonneg r])
  have hu : 0 < u := (by positivity : 0 < r / 2).trans_le hh
  have hm₂ := pow_le_pow_left₀ hm (hmr.trans hh) 2
  constructor
  · change ‖((-r / u : ℝ) : ℂ)‖ ≤ 2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hr, abs_of_pos hu]
    exact (div_le_iff₀ hu).2 (by linarith only [hh])
  · change ‖((m^2 / u^3 : ℝ) : ℂ)‖ ≤ 2 / r
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ u^2 / u^3 := div_le_div_of_nonneg_right hm₂ (by positivity)
      _ = u⁻¹ := by field_simp [hu.ne']
      _ ≤ (r / 2)⁻¹ := inv_anti₀ (by positivity) hh
      _ = 2 / r := by rw [inv_div]

/-- On and beyond the exact right seam, the common chart curve and
both ambient model derivatives are literally those of the horizontal
branch. At equality the second derivative follows from C's C² join. -/
theorem d8LensTurn_parallel_modelJet_of_ge
    {ρ c₁ C₁ t : ℝ} (side : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (ht : 2 * (C₁ * ρ) ≤ t) :
    lensTransition ρ c₁ C₁ side t = lensHorizontal (c₁ * ρ) side t ∧
    lensTransitionD ρ c₁ C₁ side t = lensHorizontalD (c₁ * ρ) t ∧
    d8LensTurnModelDD ρ c₁ C₁ side t = lensHorizontalDD (c₁ * ρ) t := by
  have h := lensTransition_right_value_D ρ c₁ C₁ t side hρ hc hC hsmall ht
  refine ⟨h.1, h.2, ?_⟩
  rcases lt_or_eq_of_le ht with hlt | he
  · rw [d8LensTurnModelDD, ite_eq_left hlt]
  · subst t
    have B : LensTransitionRange ρ c₁ C₁ (2 * (C₁ * ρ)) :=
      ⟨hρ, hc, hC, hsmall, by linarith only [mul_pos hC hρ], le_rfl⟩
    rw [d8LensTurnModelDD, ite_eq_right (lt_irrefl _)]
    exact (lensTransition_right_join B le_rfl side).2.2

/-- Same actual physical source and physical jets on the right, with
no extra chart, derivative, orientation, or seam witness. -/
theorem d8LensTurn_parallel_physicalJet_of_ge
    (Z Z₁ Z₂ : ℂ → ℂ) {ρ c₁ C₁ t : ℝ} (side : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (ht : 2 * (C₁ * ρ) ≤ t) :
    Z (lensTransition ρ c₁ C₁ side t) = Z (lensHorizontal (c₁ * ρ) side t) ∧
    d8PhysicalLensTurnD Z₁ ρ c₁ C₁ side t =
      Z₁ (lensHorizontal (c₁ * ρ) side t) * lensHorizontalD (c₁ * ρ) t ∧
    d8PhysicalLensTurnDD Z₁ Z₂ ρ c₁ C₁ side t =
      Z₂ (lensHorizontal (c₁ * ρ) side t) * (lensHorizontalD (c₁ * ρ) t)^2 +
      Z₁ (lensHorizontal (c₁ * ρ) side t) * lensHorizontalDD (c₁ * ρ) t := by
  obtain ⟨hp, hv, ha⟩ := d8LensTurn_parallel_modelJet_of_ge side hρ hc hC hsmall ht
  exact ⟨congrArg Z hp, by rw [d8PhysicalLensTurnD, hp, hv],
    by rw [d8PhysicalLensTurnDD, hp, hv, ha]⟩

/-- The parallel source reuses the already checked ambient derivatives
of the very same physical curve, and supplies only the new compact
bounds. The endpoint E is inside the existing chart, not a new disk. -/
theorem PhysicalEndpointInverseCertificate.regular_lensParallel
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ E : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (side : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hE : 2 * (C₁ * ρ) ≤ E) (hES : E < S) :
    CauchyRegularCurveData
      (fun t => D.Z (lensTransition ρ c₁ C₁ side t))
      (d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side)
      (d8PhysicalLensTurnDD D.Z₁ D.Z₂ ρ c₁ C₁ side)
      ((C₁ * ρ) / 2) (2 * (C₁ * ρ)) E S
      ((7/8 : ℝ) * dhi⁻¹) (d8LensTurnAccelCap dlo K ρ C₁) (d8LensTurnSpeedCap dlo) := by
  let d := C₁ * ρ
  let U := ((8/9 : ℝ) * dlo)⁻¹
  have hd : 0 < d := mul_pos hC hρ
  have hm : 0 ≤ c₁ * ρ := mul_nonneg hc.le hρ.le
  have hm2 : 2 * (c₁ * ρ) ≤ d := by
    simpa only [mul_assoc, d] using mul_le_mul_of_nonneg_right hsmall hρ.le
  have H := D.regular_lensTurn side hρ hc hC hsmall hdlo hdhi (hE.trans_lt hES)
  have hCpt (t : ℝ) (ht : t ∈ Icc (2*d) E) :
      lensTransition ρ c₁ C₁ side t ∈ ball (0 : ℂ) S := by
    have ht₀ : 0 ≤ t := (by linarith only [hd, ht.1] : 0 < t).le
    rw [Metric.mem_ball, dist_zero_right, show ‖lensTransition ρ c₁ C₁ side t‖ = t
      from lensPoint_norm t side _ ht₀]
    exact ht.2.trans_lt hES
  have hL (t : ℝ) (ht : t ∈ Icc (2*d) E) :
      1 ≤ ‖lensTransitionD ρ c₁ C₁ side t‖ := by
    have Hlt : c₁ * ρ < t := by linarith only [hm2, hd, ht.1]
    exact (d8LensTransition_ambient_jet_and_speed side hρ hc hC hsmall Hlt).2.2
  have hH (t : ℝ) (ht : t ∈ Icc (2*d) E) :
      ‖lensTransitionD ρ c₁ C₁ side t‖ ≤ 11 ∧
        ‖d8LensTurnModelDD ρ c₁ C₁ side t‖ ≤ 134 / d := by
    have ht₀ : 0 < t := by linarith only [hd, ht.1]
    have hmhalf : c₁ * ρ ≤ t/2 := by linarith only [hm2, hd, ht.1]
    have HH := d8LensHorizontal_jet_norm_upper hm ht₀ hmhalf
    obtain ⟨_, hD, hDD⟩ := d8LensTurn_parallel_modelJet_of_ge side hρ hc hC hsmall ht.1
    rw [hD, hDD]
    refine ⟨HH.1.trans (by norm_num), HH.2.trans ?_⟩
    refine le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (show 2*d ≤ t from ht.1)) ?_
    have he : 2 / (2*d) = (1:ℝ)/d := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (by norm_num) hd.le
  have hKlower : 0 ≤ K / ((8/9 : ℝ) * dlo)^3 := by
    have hS : 0 < S := (by positivity : 0 < 2 * (C₁ * ρ)).trans (hE.trans_lt hES)
    exact (norm_nonneg _).trans (D.secondBound 0 (mem_closedBall_self hS.le))
  refine ⟨by linarith only [hd], hE, hES, H.curve_deriv, H.velocity_deriv, H.regular,
    H.speed_pos, ?_, ?_, ?_⟩
  · intro t ht
    have HZ := D.first_norm_ge_of_mem_closedBall (ball_subset_closedBall (hCpt t ht))
    unfold d8PhysicalLensTurnD
    rw [norm_mul, ← mul_one ((7/8 : ℝ) * dhi⁻¹)]
    exact mul_le_mul HZ (hL t ht) (by norm_num) (norm_nonneg _)
  · intro t ht
    have Hz := D.first_norm_le_of_mem_ball hdlo (hCpt t ht)
    unfold d8PhysicalLensTurnD d8LensTurnSpeedCap
    rw [norm_mul, mul_comm (11 : ℝ)]
    exact mul_le_mul Hz (hH t ht).1 (norm_nonneg _) (by positivity)
  · intro t ht
    have Hz := D.first_norm_le_of_mem_ball hdlo (hCpt t ht)
    have Hz₂ := D.secondBound _ (ball_subset_closedBall (hCpt t ht))
    unfold d8PhysicalLensTurnDD d8LensTurnAccelCap
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow]
    exact add_le_add
      (mul_le_mul Hz₂ (pow_le_pow_left₀ (norm_nonneg _) (hH t ht).1 2) (by positivity) hKlower)
      (mul_le_mul Hz (hH t ht).2 (norm_nonneg _) (by positivity))

/-- The two arclength pieces at a realized radial index obey their
checked speed budget, with the original orientation retained. -/
theorem CauchyRegularCurveData.inverse_length_budgets
    {γ v w : ℝ → ℂ} {lo a b hi m M V s : ℝ}
    (T : CauchyRegularCurveData γ v w lo a b hi m M V)
    (hs : s ∈ Icc 0 (cauchyCurveArclength v a b)) :
    let i := cauchyCurveArclengthInv v a lo hi s
    s ≤ V*(i-a) ∧ cauchyCurveArclength v a b-s ≤ V*(b-i) := by
  intro i
  have hi := T.inverse_mem hs
  have hinv := T.arclength_inverse hs
  change cauchyCurveArclength v a i = s at hinv
  have hc₁ : ContinuousOn (fun u => ‖v u‖) (Icc a i) :=
    T.velocity_continuousOn.norm.mono fun _ hu => T.compact_subset ⟨hu.1, hu.2.trans hi.2⟩
  have hc₂ : ContinuousOn (fun u => ‖v u‖) (Icc i b) :=
    T.velocity_continuousOn.norm.mono fun _ hu => T.compact_subset ⟨hi.1.trans hu.1, hu.2⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc₁.intervalIntegrable_of_Icc (μ := volume) hi.1)
    (hc₂.intervalIntegrable_of_Icc (μ := volume) hi.2)
  change cauchyCurveArclength v a i + cauchyCurveArclength v i b =
    cauchyCurveArclength v a b at hadd
  rw [hinv] at hadd
  constructor
  · calc
      s = cauchyCurveArclength v a i := hinv.symm
      _ ≤ _ := T.subinterval_length_upper le_rfl hi.1 hi.2
  · rw [← hadd, add_sub_cancel_left]
    exact T.subinterval_length_upper hi.1 hi.2 le_rfl

/-- The actual next physical piece in arclength is the inverse image
of the horizontal model point at its own realized index. -/
theorem PhysicalEndpointInverseCertificate.parallel_arclength_is_horizontal
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ E : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (side : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hE : 2 * (C₁ * ρ) ≤ E) (hES : E < S)
    {t : ℝ} (ht : t ∈ Icc 0 (cauchyCurveArclength (d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side)
      (2 * (C₁ * ρ)) E)) :
    let d := C₁ * ρ
    let v := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side
    cauchyCurveArclengthParam (fun u => D.Z (lensTransition ρ c₁ C₁ side u)) v (2*d) (d/2) S t =
    D.Z (lensHorizontal (c₁*ρ) side (cauchyCurveArclengthInv v (2*d) (d/2) S t)) := by
  intro d v
  have T := D.regular_lensParallel side hρ hc hC hsmall hdlo hdhi hE hES
  have H := T.inverse_mem ht
  exact congrArg D.Z (d8LensTurn_parallel_modelJet_of_ge side hρ hc hC hsmall H.1).1

/-- Touching estimate at the actual right seam. The first arclength
argument is measured from the beginning of the angular turn, so
the first term is its *remaining* length. No strict gap is assumed
at the common endpoint. -/
theorem PhysicalEndpointInverseCertificate.turn_parallel_arclength_touching_gap
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ E : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (side : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hE : 2 * (C₁ * ρ) ≤ E) (hES : E < S) :
    let d := C₁ * ρ
    let v := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side
    let γ := fun u => D.Z (lensTransition ρ c₁ C₁ side u)
    ∀ s ∈ Icc 0 (cauchyCurveArclength v d (2*d)),
    ∀ t ∈ Icc 0 (cauchyCurveArclength v (2*d) E),
    (cauchyCurveArclength v d (2*d) - s + t) /
        (((10/9 : ℝ) * dhi) * d8LensTurnSpeedCap dlo) ≤
      ‖cauchyCurveArclengthParam γ v (2*d) (d/2) S t -
        cauchyCurveArclengthParam γ v d (d/2) S s‖ := by
  intro d v γ s hs t ht
  let ℓ := lensTransition ρ c₁ C₁ side
  let V := d8LensTurnSpeedCap dlo
  let i := cauchyCurveArclengthInv v d (d/2) S s
  let j := cauchyCurveArclengthInv v (2*d) (d/2) S t
  have hmid : 2*d < S := hE.trans_lt hES
  have T := D.regular_lensTurn side hρ hc hC hsmall hdlo hdhi hmid
  have P := D.regular_lensParallel side hρ hc hC hsmall hdlo hdhi hE hES
  have hi : i ∈ Icc d (2*d) := T.inverse_mem hs
  have hj : j ∈ Icc (2*d) E := P.inverse_mem ht
  have hd : 0 < d := mul_pos hC hρ
  have hiN : ‖ℓ i‖ = i := lensPoint_norm i side _ (hd.le.trans hi.1)
  have hjN : ‖ℓ j‖ = j := lensPoint_norm j side _ (by linarith only [hd, hj.1])
  have hiD : ℓ i ∈ closedBall (0 : ℂ) S := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hiN] using hi.2.trans hmid.le
  have hjD : ℓ j ∈ closedBall (0 : ℂ) S := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hjN] using hj.2.trans hES.le
  have H := D.model_radius_gap hdhi hiD hjD
  rw [hiN, hjN] at H
  have hsum : cauchyCurveArclength v d (2*d)-s+t ≤ V * (j-i) :=
    calc
      _ ≤ V*(2*d-i) + V*(j-2*d) :=
        add_le_add (T.inverse_length_budgets hs).2 (P.inverse_length_budgets ht).1
      _ = _ := by ring
  have hV : 0 < V := by unfold V d8LensTurnSpeedCap; positivity
  have hU : 0 < (10/9 : ℝ) * dhi := by positivity
  calc
    _ = ((cauchyCurveArclength v d (2*d)-s+t)/V) / ((10/9 : ℝ) * dhi) := by
      change _ / (((10/9 : ℝ) * dhi) * V) = _
      rw [div_div, mul_comm V]
    _ ≤ (j-i) / ((10/9 : ℝ) * dhi) :=
      div_le_div_of_nonneg_right ((div_le_iff₀ hV).2 (by simpa only [mul_comm] using hsum)) hU.le
    _ ≤ _ := H

/-- The source endpoints actually coincide at the right guard, in
true arclength (not only as a vanishing lower bound). -/
theorem PhysicalEndpointInverseCertificate.turn_parallel_arclength_join
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ E : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (side : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hE : 2 * (C₁ * ρ) ≤ E) (hES : E < S) :
    let d := C₁ * ρ
    let v := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side
    let γ := fun u => D.Z (lensTransition ρ c₁ C₁ side u)
    cauchyCurveArclengthParam γ v d (d/2) S (cauchyCurveArclength v d (2*d)) =
      cauchyCurveArclengthParam γ v (2*d) (d/2) S 0 := by
  intro d v γ
  have T := D.regular_lensTurn side hρ hc hC hsmall hdlo hdhi (hE.trans_lt hES)
  have P := D.regular_lensParallel side hρ hc hC hsmall hdlo hdhi hE hES
  exact T.arclengthParam_endpoints.2.trans P.arclengthParam_endpoints.1.symm

end
end Nuttall.DeficitI

