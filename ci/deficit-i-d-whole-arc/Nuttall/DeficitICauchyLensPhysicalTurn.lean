import Nuttall.DeficitICauchyLensCollarTurnGap

/-!
The actual angular turn in the physical plane is a regular C² curve
on an open parameter interval containing its closed turn interval.
The inner and outer model guards give the ambient derivatives at
the joins. Length and curvature are measured after the same inverse
chart used by the straight-collar / turn touching bound.
-/

namespace Nuttall.DeficitI

open Complex Set Metric Filter
open scoped Topology
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

/-- On the outer horizontal guard, the original radius speed is at
least one; no physical vertical direction hypothesis is involved. -/
private theorem d8LensHorizontalD_norm_lower
    {m t : ℝ} (hm : 0 ≤ m) (ht : m < t) :
    1 ≤ ‖lensHorizontalD m t‖ := by
  have ht₀ := hm.trans_lt ht
  have hd : 0 < t ^ 2 - m ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr ht) (show 0 < t + m by linarith)]
  have hs := Real.sqrt_pos.mpr hd
  rw [lensHorizontalD, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos ht₀, abs_of_pos hs]
  apply (le_div_iff₀ hs).2
  rw [one_mul]
  exact (Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg m] :
    t ^ 2 - m ^ 2 ≤ t ^ 2)).trans_eq (Real.sqrt_sq ht₀.le)

/-- The second jet on the open neighborhood. Inside the turn interval,
including both endpoints, this is exactly C's angular acceleration.
Beyond the right guard it is the already verified horizontal jet. -/
def d8LensTurnModelDD (ρ c₁ C₁ : ℝ) (upper : Bool) (t : ℝ) : ℂ :=
  if 2 * (C₁ * ρ) < t then lensHorizontalDD (c₁ * ρ) t
  else lensTransitionDD ρ c₁ C₁ upper t

/-- Ambient first and second model jets include the two true joins.
Only the guards are used outside the actual angular interval. -/
theorem d8LensTransition_ambient_jet_and_speed
    {ρ c₁ C₁ t : ℝ} (upper : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2 * c₁ ≤ C₁)
    (ht : c₁ * ρ < t) :
    HasDerivAt (lensTransition ρ c₁ C₁ upper) (lensTransitionD ρ c₁ C₁ upper t) t ∧
    HasDerivAt (lensTransitionD ρ c₁ C₁ upper) (d8LensTurnModelDD ρ c₁ C₁ upper t) t ∧
    1 ≤ ‖lensTransitionD ρ c₁ C₁ upper t‖ := by
  have hd := mul_pos hC hρ
  by_cases hL : t < C₁ * ρ
  · have H := lensTransition_left_join ρ c₁ C₁ t upper hd hL.le
    have e₁ : lensTransition ρ c₁ C₁ upper =ᶠ[𝓝 t] lensRay upper := by
      filter_upwards [Iio_mem_nhds hL] with z hz
      exact (lensTransition_left_join ρ c₁ C₁ z upper hd hz.le).1
    have e₂ : lensTransitionD ρ c₁ C₁ upper =ᶠ[𝓝 t] fun _ => lensRayDir upper := by
      filter_upwards [Iio_mem_nhds hL] with z hz
      exact (lensTransition_left_join ρ c₁ C₁ z upper hd hz.le).2.1
    have ho : ¬ 2 * (C₁ * ρ) < t := by linarith only [hd, hL]
    rw [H.2.1, d8LensTurnModelDD, ite_eq_right ho, H.2.2]
    exact ⟨(lensRay_jet upper t).1.congr_of_eventuallyEq e₁,
      (lensRay_jet upper t).2.congr_of_eventuallyEq e₂,
      by simp [lensRayDir, Complex.norm_exp_ofReal_mul_I]⟩
  · by_cases hR : 2 * (C₁ * ρ) < t
    · have H := lensTransition_right_value_D ρ c₁ C₁ t upper hρ hc hC hsmall hR.le
      have e₁ : lensTransition ρ c₁ C₁ upper =ᶠ[𝓝 t] lensHorizontal (c₁ * ρ) upper := by
        filter_upwards [Ioi_mem_nhds hR] with z hz
        exact (lensTransition_right_value_D ρ c₁ C₁ z upper hρ hc hC hsmall hz.le).1
      have e₂ : lensTransitionD ρ c₁ C₁ upper =ᶠ[𝓝 t] lensHorizontalD (c₁ * ρ) := by
        filter_upwards [Ioi_mem_nhds hR] with z hz
        exact (lensTransition_right_value_D ρ c₁ C₁ z upper hρ hc hC hsmall hz.le).2
      have hj := lensHorizontal_jet _ t upper (mul_nonneg hc.le hρ.le) ht
      rw [H.2, d8LensTurnModelDD, ite_eq_left hR]
      exact ⟨hj.1.congr_of_eventuallyEq e₁, hj.2.congr_of_eventuallyEq e₂,
        d8LensHorizontalD_norm_lower (mul_nonneg hc.le hρ.le) ht⟩
    · let H : LensTransitionRange ρ c₁ C₁ t :=
        ⟨hρ, hc, hC, hsmall, le_of_not_gt hL, le_of_not_gt hR⟩
      rw [d8LensTurnModelDD, ite_eq_right hR]
      exact ⟨(lensTransition_jet H upper).1, (lensTransition_jet H upper).2,
        (lensTransition_norm_bounds H upper).1.1⟩

/-- Derivative cap from the actual physical inverse distortion. The
model points under consideration are strictly inside the certified disk. -/
theorem PhysicalEndpointInverseCertificate.first_norm_le_of_mem_ball
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K)
    (hdlo : 0 < dlo) {p : ℂ} (hp : p ∈ ball (0 : ℂ) S) :
    ‖D.Z₁ p‖ ≤ ((8/9 : ℝ) * dlo)⁻¹ := by
  apply ((D.first p (ball_subset_closedBall hp)).1).le_of_lip' (by positivity)
  filter_upwards [isOpen_ball.mem_nhds hp] with w hw
  simpa only [div_eq_inv_mul] using
    (D.distortion p (ball_subset_closedBall hp) w (ball_subset_closedBall hw)).2

/-- Lower speed bound on the actual physical inverse, including the
boundary of its certified disk. -/
theorem PhysicalEndpointInverseCertificate.first_norm_ge_of_mem_closedBall
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K)
    {p : ℂ} (hp : p ∈ closedBall (0 : ℂ) S) :
    (7/8 : ℝ) * dhi⁻¹ ≤ ‖D.Z₁ p‖ := by
  have H := norm_sub_norm_le (D.Z₁ 0) (D.Z₁ p)
  rw [norm_sub_rev] at H
  have H' := D.relativeFirst p hp
  have H₀ := D.centerSpeedLower
  linarith only [H, H', H₀]

/-- These are the physical velocity and acceleration for precisely
the same inverse-chart map as the collar/turn seam. -/
def d8PhysicalLensTurnD (Z₁ : ℂ → ℂ) (ρ c₁ C₁ : ℝ) (side : Bool) (t : ℝ) : ℂ :=
  Z₁ (lensTransition ρ c₁ C₁ side t) * lensTransitionD ρ c₁ C₁ side t

def d8PhysicalLensTurnDD (Z₁ Z₂ : ℂ → ℂ) (ρ c₁ C₁ : ℝ) (side : Bool) (t : ℝ) : ℂ :=
  Z₂ (lensTransition ρ c₁ C₁ side t) * (lensTransitionD ρ c₁ C₁ side t)^2 +
    Z₁ (lensTransition ρ c₁ C₁ side t) * d8LensTurnModelDD ρ c₁ C₁ side t

def d8LensTurnSpeedCap (dlo : ℝ) : ℝ := 11 * ((8/9 : ℝ) * dlo)⁻¹

def d8LensTurnAccelCap (dlo K ρ C₁ : ℝ) : ℝ :=
  (K / ((8/9 : ℝ) * dlo)^3) * 11^2 + ((8/9 : ℝ) * dlo)⁻¹ * (134 / (C₁ * ρ))

/-- The actual turning arc with its regular physical parameterization
on Ioo (C₁ρ/2) S. The only strict chart-room condition is 2C₁ρ<S;
the interval is not extended past S, and the steering angle is not
assumed to be monotone in physical height. -/
theorem PhysicalEndpointInverseCertificate.regular_lensTurn
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ c₁ C₁ : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (side : Bool)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2 * c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hCap : 2 * (C₁ * ρ) < S) :
    CauchyRegularCurveData
      (fun t => D.Z (lensTransition ρ c₁ C₁ side t))
      (d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side)
      (d8PhysicalLensTurnDD D.Z₁ D.Z₂ ρ c₁ C₁ side)
      ((C₁ * ρ) / 2) (C₁ * ρ) (2 * (C₁ * ρ)) S
      ((7/8 : ℝ) * dhi⁻¹) (d8LensTurnAccelCap dlo K ρ C₁) (d8LensTurnSpeedCap dlo) := by
  let d := C₁ * ρ
  let ℓ := lensTransition ρ c₁ C₁ side
  let v := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side
  have hd : 0 < d := mul_pos hC hρ
  have hm : c₁ * ρ ≤ d / 2 := by
    have H := mul_le_mul_of_nonneg_right hsmall hρ.le
    dsimp only [d]
    linarith only [H]
  have hmid : Icc d (2 * d) ⊆ Ioo (d / 2) S := by
    intro t ht
    exact ⟨(by linarith only [hd, ht.1]), ht.2.trans_lt hCap⟩
  have hP (t : ℝ) (ht : t ∈ Ioo (d / 2) S) : ℓ t ∈ ball (0 : ℂ) S := by
    have ht₀ : 0 ≤ t := (by linarith only [hd, ht.1] : 0 < t).le
    have E : ‖ℓ t‖ = t := lensPoint_norm t side _ ht₀
    simpa only [Metric.mem_ball, dist_zero_right, E] using ht.2
  have hJ (t : ℝ) (ht : t ∈ Ioo (d / 2) S) :=
    d8LensTransition_ambient_jet_and_speed side hρ hc hC hsmall (hm.trans_lt ht.1)
  have hlo : 0 < (7/8 : ℝ) * dhi⁻¹ := by positivity
  have hVlower (t : ℝ) (ht : t ∈ Ioo (d / 2) S) :
      (7/8 : ℝ) * dhi⁻¹ ≤ ‖v t‖ := by
    have Hz := D.first_norm_ge_of_mem_closedBall (ball_subset_closedBall (hP t ht))
    unfold v d8PhysicalLensTurnD
    rw [norm_mul, ← mul_one ((7/8 : ℝ) * dhi⁻¹)]
    exact mul_le_mul Hz (hJ t ht).2.2 (by norm_num) (norm_nonneg _)
  have hKlower : 0 ≤ K / ((8/9 : ℝ) * dlo)^3 := by
    have hS : 0 < S := (by linarith only [hd] : 0 < 2 * d).trans hCap
    exact (norm_nonneg _).trans (D.secondBound 0 (mem_closedBall_self hS.le))
  refine ⟨by linarith only [hd], by linarith only [hd], hCap, ?_, ?_,
    (fun t ht => norm_pos_iff.mp (hlo.trans_le (hVlower t ht))), hlo,
    (fun t ht => hVlower t (hmid ht)), ?_, ?_⟩
  · intro t ht
    have H := (D.first _ (ball_subset_closedBall (hP t ht))).1.scomp t (hJ t ht).1
    simpa only [v, d8PhysicalLensTurnD, Function.comp_def, smul_eq_mul, mul_comm] using H
  · intro t ht
    have H := (D.second _ (ball_subset_closedBall (hP t ht))).1.scomp t (hJ t ht).1
    have H₂ := H.mul (hJ t ht).2.1
    convert H₂ using 1
    · rfl
    · simp only [d8PhysicalLensTurnDD, smul_eq_mul, Function.comp_apply, pow_two]
      ring
  · intro t ht
    let B : LensTransitionRange ρ c₁ C₁ t := ⟨hρ, hc, hC, hsmall, ht.1, ht.2⟩
    have Hv := (lensTransition_norm_bounds B side).1.2
    have Hz := D.first_norm_le_of_mem_ball hdlo (hP t (hmid ht))
    unfold d8PhysicalLensTurnD d8LensTurnSpeedCap
    rw [norm_mul, mul_comm (11 : ℝ)]
    exact mul_le_mul Hz Hv (norm_nonneg _) (by positivity)
  · intro t ht
    let B : LensTransitionRange ρ c₁ C₁ t := ⟨hρ, hc, hC, hsmall, ht.1, ht.2⟩
    obtain ⟨⟨_, Hv⟩, Ha⟩ := lensTransition_norm_bounds B side
    have Hb := ball_subset_closedBall (hP t (hmid ht))
    have Hz := D.first_norm_le_of_mem_ball hdlo (hP t (hmid ht))
    have Hz₂ := D.secondBound _ Hb
    unfold d8PhysicalLensTurnDD d8LensTurnModelDD d8LensTurnAccelCap
    rw [ite_eq_right (not_lt_of_ge ht.2)]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow]
    refine add_le_add
      (mul_le_mul Hz₂ (pow_le_pow_left₀ (norm_nonneg _) Hv 2) (by positivity) hKlower)
      (mul_le_mul Hz Ha (norm_nonneg _) (by positivity))

/-- The actual endpoint velocity also agrees with the old straight
collar. The two chart derivatives are compared by uniqueness from the
shared physical map, not by adding an equality premise for their data. -/
theorem CauchyLensEndpointCollar.turn_velocity_at_model_join
    {C : CauchyLensEndpointChart} {ρ c₁ C₁ R S dlo dhi K : ℝ} {F : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate C.tip F R S dlo dhi K)
    (A : CauchyLensEndpointCollar C ρ) (hZ : C.Z = D.Z) (hstop : A.stop = C₁ * ρ)
    (hCap : 2 * (C₁ * ρ) < S) :
    d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ A.side (C₁ * ρ) = C.velocity A.side A.stop := by
  let d := C₁ * ρ
  let p := cauchyAiryLensDirection A.side * (d : ℂ)
  have hd : 0 < d := by
    change 0 < C₁ * ρ
    rw [← hstop]
    exact A.start_pos.trans_le A.regular.ordered
  have hn : ‖p‖ = d := by
    dsimp only [p]
    rw [norm_mul, cauchyAiryLensDirection_unit, one_mul, Complex.norm_of_nonneg hd.le]
  have hpC : p ∈ closedBall (0 : ℂ) C.R := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hn, d, ← hstop] using A.stop_mem.2
  have hpD : p ∈ closedBall (0 : ℂ) S := by
    have H : d ≤ S := (by linarith only [hd] : d ≤ 2 * d).trans hCap.le
    simpa only [Metric.mem_closedBall, dist_zero_right, hn] using H
  have hCD := C.deriv p hpC
  rw [hZ] at hCD
  have hW : D.Z₁ p = C.W p := (D.first p hpD).1.unique hCD
  have hdir : lensRayDir A.side = cauchyAiryLensDirection A.side := by
    simpa [lensRay] using d8AiryModelRay_eq A.side 1
  have hJ := lensTransition_left_join ρ c₁ C₁ d A.side hd le_rfl
  change d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ A.side d = C.velocity A.side A.stop
  rw [d8PhysicalLensTurnD, hJ.1, hJ.2.1, d8AiryModelRay_eq, hdir]
  change D.Z₁ p * cauchyAiryLensDirection A.side = C.velocity A.side A.stop
  rw [hW, hstop]
  simp only [CauchyLensEndpointChart.velocity, p, d]
/-- The physical inverse certificate now supplies the turn regularity
itself to the earlier seam estimate, in exactly the same chart and on
exactly the same radial interval. No independent turn witness is an
input of this statement. -/
theorem CauchyLensEndpointCollar.point_turn_arclength_touching_gap_of_physical_inverse
    {C : CauchyLensEndpointChart} {ρ c₁ C₁ R S dlo dhi K : ℝ} {F : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate C.tip F R S dlo dhi K)
    (A : CauchyLensEndpointCollar C ρ) (hZ : C.Z = D.Z) (hstop : A.stop = C₁ * ρ)
    (hρ : 0 < ρ) (hc : 0 < c₁) (hC : 0 < C₁) (hsmall : 2 * c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hCap : 2 * (C₁ * ρ) < S)
    {s t : ℝ} (hs : s ∈ Icc 0 A.len)
    (ht : t ∈ Icc 0 (cauchyCurveArclength (d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ A.side)
      (C₁ * ρ) (2 * (C₁ * ρ)))) :
    ((A.len - s) + t) / (((10/9 : ℝ) * dhi) * d8LensTurnSpeedCap dlo) ≤
      ‖cauchyCurveArclengthParam (fun u => D.Z (lensTransition ρ c₁ C₁ A.side u))
        (d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ A.side) (C₁ * ρ) ((C₁ * ρ) / 2) S t -
          A.point s‖ := by

  have H := D.regular_lensTurn A.side hρ hc hC hsmall hdlo hdhi hCap
  have hS : 0 < S := (by positivity : 0 < 2 * (C₁ * ρ)).trans hCap
  have hpC : (0 : ℂ) ∈ closedBall (0 : ℂ) C.R := mem_closedBall_self C.R_nonneg
  have hpD : (0 : ℂ) ∈ ball (0 : ℂ) S := mem_ball_self hS
  have hCW := C.deriv 0 hpC
  rw [hZ] at hCW
  have hw : D.Z₁ 0 = C.W 0 := (D.first 0 (ball_subset_closedBall hpD)).1.unique hCW
  have hb := D.first_norm_le_of_mem_ball hdlo hpD
  rw [hw] at hb
  have hCL := norm_sub_norm_le C.linear (C.W 0)
  rw [norm_sub_rev] at hCL
  have hclose := C.close 0 hpC
  have hVC : (9/8 : ℝ) * ‖C.linear‖ ≤ d8LensTurnSpeedCap dlo := by
    unfold d8LensTurnSpeedCap
    linarith only [hCL, hclose, hb, norm_nonneg C.linear]
  have hV : 0 < d8LensTurnSpeedCap dlo := by
    unfold d8LensTurnSpeedCap
    positivity
  exact A.point_turn_arclength_touching_gap D hZ hdhi hstop hCap.le hV hVC H hs ht

end
end Nuttall.DeficitI

