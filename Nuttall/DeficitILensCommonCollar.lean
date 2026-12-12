import Nuttall.DeficitILensPhysicalOrientation

/-!
A quantitative endpoint overlap gate. The same scale data may be used for
both physical tips. The overlap here lives over the actual inward ray
segment; this file does not construct or glue the global lens.
-/

namespace Nuttall.DeficitI.LensCommonCollar

open Set Metric
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.LensPhysicalOrientation

noncomputable section

/-- All scales are independent of the tip and of the small lens width ρ. -/
structure Scales where
  R : ℝ
  S : ℝ
  V : ℝ
  my : ℝ
  U : ℝ
  K : ℝ
  t₀ : ℝ
  t₁ : ℝ
  c₁ : ℝ
  C₁ : ℝ
  t₀_pos : 0 < t₀
  t₀_lt_t₁ : t₀ < t₁
  t₁_lt_S : t₁ < S
  V_pos : 0 < V
  my_pos : 0 < my
  U_pos : 0 < U
  K_nonneg : 0 ≤ K
  physical_clearance : V * t₁ < R
  c₁_pos : 0 < c₁
  C₁_nonneg : 0 ≤ C₁

/-- Choose a genuinely interior common radial band using only four
uniform clearance constants, and stay below half of an additionally
prescribed inward-ray radius T. -/
theorem exists_fixed_radial_band {R S V T : ℝ}
    (hR : 0 < R) (hS : 0 < S) (hV : 0 < V) (hT : 0 < T) :
    ∃ t₀ t₁ : ℝ, 0 < t₀ ∧ t₀ < t₁ ∧ t₁ < S ∧ V*t₁ < R ∧ t₁ ≤ T/2 := by
  let t₁ := min (T/2) (min (S/2) (R/(2*V)))
  have ht₁ : 0 < t₁ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hs : t₁ ≤ S/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr : t₁ ≤ R/(2*V) := (min_le_right _ _).trans (min_le_right _ _)
  have hr' : t₁ * (2*V) ≤ R := (le_div_iff₀ (by positivity)).1 hr
  exact ⟨t₁/2,t₁,by positivity,by linarith only [ht₁],by linarith only [hs,hS],
    by nlinarith only [hr',hR],min_le_left _ _⟩

namespace Scales

variable (q : Scales)

def μ : ℝ := q.my / q.V ^ 2
def m : ℝ := q.μ / 2
def M : ℝ := q.U + q.μ / 2
def η : ℝ := min ((q.R - q.V * q.t₁) / 2) (q.μ / (2 * (q.K + 1)))
def e : ℝ := min (q.t₀ / 2) ((q.S - q.t₁) / 2)
def lower : ℝ := q.t₀ / 2
def upper : ℝ := (q.S + q.t₁) / 2

def ρmax : ℝ :=
  min (q.m * q.η / (2 * q.c₁))
    (min (q.m * q.e / ((q.U + 1) * q.c₁))
      (min (q.t₀ / (4 * (q.C₁ + 1))) (q.lower / q.c₁)))

theorem μ_pos : 0 < q.μ := div_pos q.my_pos (pow_pos q.V_pos _)
theorem m_pos : 0 < q.m := div_pos q.μ_pos (by norm_num)
theorem η_pos : 0 < q.η := by
  exact lt_min (div_pos (sub_pos.mpr q.physical_clearance) (by norm_num))
    (div_pos q.μ_pos (by positivity [q.K_nonneg]))
theorem e_pos : 0 < q.e :=
  lt_min (by positivity [q.t₀_pos]) (by positivity [sub_pos.mpr q.t₁_lt_S])
theorem ρmax_pos : 0 < q.ρmax := by
  exact lt_min
    (by positivity [q.m_pos, q.η_pos, q.c₁_pos])
    (lt_min (by positivity [q.m_pos, q.e_pos, q.U_pos, q.c₁_pos])
      (lt_min (by positivity [q.t₀_pos, q.C₁_nonneg])
        (by unfold lower; positivity [q.t₀_pos,q.c₁_pos])))

theorem η_mul_K_le : q.K * q.η ≤ q.μ / 2 := by
  have H : q.η * (2 * (q.K + 1)) ≤ q.μ :=
    (le_div_iff₀ (show 0 < 2 * (q.K + 1) by positivity [q.K_nonneg])).1
      (show q.η ≤ q.μ / (2 * (q.K + 1)) from min_le_right _ _)
  nlinarith only [H, q.η_pos]

theorem width_of_rho {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) : q.c₁ * ρ < q.m * q.η := by
  have H := (le_div_iff₀ (by positivity [q.c₁_pos] : 0 < 2*q.c₁)).1
    (hρ.2.trans (min_le_left _ _))
  nlinarith only [H, mul_pos q.m_pos q.η_pos]

theorem drift_of_rho {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) : q.U * (q.c₁ * ρ / q.m) ≤ q.e := by
  have H := (le_div_iff₀ (by positivity [q.U_pos, q.c₁_pos] : 0 < (q.U+1)*q.c₁)).1
    (hρ.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
  calc
    q.U * (q.c₁ * ρ / q.m) ≤ (q.U+1) * (q.c₁ * ρ / q.m) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity [q.c₁_pos,hρ.1,q.m_pos])
    _ = (ρ * ((q.U+1)*q.c₁)) / q.m := by ring
    _ ≤ q.e := (div_le_iff₀ q.m_pos).2 (by simpa only [mul_comm q.m q.e] using H)

theorem transition_radius {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) : 2*(q.C₁*ρ) ≤ q.lower := by
  have H := (le_div_iff₀ (by positivity [q.C₁_nonneg] : 0 < 4*(q.C₁+1))).1
    (hρ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  unfold lower
  nlinarith only [H,hρ.1]

theorem level_le_lower {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) : q.c₁*ρ ≤ q.lower := by
  have H := (le_div_iff₀ q.c₁_pos).1
    (hρ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  simpa only [mul_comm] using H

end Scales

/-- Exact chart inputs. F is already translated to physical coordinates.
The sole relative derivative input of the inverse is the 1/8 bound. -/
structure Chart (q : Scales) (A : ℂ)
    (F FPrime FSecond Z ZPrime : ℂ → ℂ) (σ : ℝ) : Prop where
  sign : σ = 1 ∨ σ = -1
  zero : Z 0 = A
  right : ∀ p ∈ closedBall (0 : ℂ) q.S, F (Z p) = p
  left : ∀ z ∈ closedBall A q.R, F z ∈ closedBall (0 : ℂ) q.S → Z (F z) = z
  forward : ∀ z ∈ closedBall A q.R,
    HasDerivAt F (FPrime z) z ∧ ‖FPrime z‖ ≤ q.U ∧
    HasDerivAt FPrime (FSecond z) z ∧ ‖FSecond z‖ ≤ q.K
  inverse : ∀ p ∈ closedBall (0 : ℂ) q.S,
    HasDerivAt Z (ZPrime p) p ∧ ZPrime p = (FPrime (Z p))⁻¹
  distortion : ∀ p ∈ closedBall (0 : ℂ) q.S, ∀ v ∈ closedBall (0 : ℂ) q.S,
    ‖Z v - Z p‖ ≤ q.V * ‖v - p‖
  relativeFirst : ∀ p ∈ closedBall (0 : ℂ) q.S, ‖ZPrime p - ZPrime 0‖ ≤ ‖ZPrime 0‖ / 8
  centerVertical : ‖ZPrime 0‖ / 2 ≤ σ * (ZPrime 0).im
  verticalTarget : q.my ≤ 3 * ‖ZPrime 0‖ / 8

variable {q : Scales} {A : ℂ} {F FPrime FSecond Z ZPrime : ℂ → ℂ} {σ : ℝ}

theorem Chart.vertical (D : Chart q A F FPrime FSecond Z ZPrime σ)
    {p : ℂ} (hp : p ∈ closedBall (0 : ℂ) q.S) :
    q.my ≤ σ * (ZPrime p).im := by
  have h := (Complex.abs_im_le_norm (ZPrime p-ZPrime 0)).trans (D.relativeFirst p hp)
  rw [Complex.sub_im] at h
  have hv := D.centerVertical
  have hm := D.verticalTarget
  obtain hσ | hσ := D.sign <;> rw [hσ] at hv ⊢ <;>
    linarith only [hv, hm, (abs_le.mp h).1, (abs_le.mp h).2]

theorem Chart.inverse_speed (D : Chart q A F FPrime FSecond Z ZPrime σ)
    {p : ℂ} (hp : p ∈ ball (0 : ℂ) q.S) : ‖ZPrime p‖ ≤ q.V := by
  apply ((D.inverse p (ball_subset_closedBall hp)).1).le_of_lip' q.V_pos.le
  filter_upwards [isOpen_ball.mem_nhds hp] with v hv
  exact D.distortion p (ball_subset_closedBall hp) v (ball_subset_closedBall hv)

private theorem horizontalDeriv
    {f : ℂ → ℂ} {v g : ℂ} {d : ℝ}
    (h : HasDerivAt f g (v + (d : ℂ))) :
    HasDerivAt (fun t : ℝ => f (v + (t : ℂ))) g d := by
  have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 d := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' d).ofReal_comp
  have H := h.comp d (hc.const_add v)
  simpa only [Function.comp_def, mul_one] using H

/-- A reusable mean-value estimate for a single horizontal segment. -/
private theorem horizontalVariation (f : ℂ → ℂ) (v : ℂ)
    {G : ℂ → ℂ} {η U d : ℝ} (hη : 0 ≤ η) (hd : d ∈ Icc (-η) η)
    (h : ∀ s ∈ Icc (-η) η, HasDerivAt f (G (v + (s : ℂ))) (v + (s : ℂ)) ∧
      ‖G (v + (s : ℂ))‖ ≤ U) :
    ‖f (v + (d : ℂ)) - f v‖ ≤ U * |d| := by
  have h0 : (0 : ℝ) ∈ Icc (-η) η := ⟨neg_nonpos.mpr hη,hη⟩
  simpa only [sub_zero, Real.norm_eq_abs, Complex.ofReal_zero, add_zero] using
    (convex_Icc (-η) η).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (horizontalDeriv (h s hs).1).hasDerivWithinAt) (fun s hs => (h s hs).2) h0 hd

/-- Every displacement in the common horizontal strip remains in the same
physical chart ball, also for the extreme displacements. -/
theorem Chart.strip_mem (D : Chart q A F FPrime FSecond Z ZPrime σ)
    {t d : ℝ} (ht : t ∈ Icc q.t₀ q.t₁) (hd : d ∈ Icc (-q.η) q.η) :
    Z (-(t : ℂ)) + (d : ℂ) ∈ closedBall A q.R := by
  have hS : 0 < q.S := q.t₀_pos.trans (q.t₀_lt_t₁.trans q.t₁_lt_S)
  have ht0 : 0 ≤ t := q.t₀_pos.le.trans ht.1
  have htS : -(t : ℂ) ∈ closedBall (0 : ℂ) q.S := by
    simpa only [mem_closedBall, dist_zero_right, norm_neg, Complex.norm_of_nonneg ht0] using
      ht.2.trans q.t₁_lt_S.le
  have H := D.distortion 0 (mem_closedBall_self hS.le) (-(t : ℂ)) htS
  rw [D.zero, sub_zero, norm_neg, Complex.norm_of_nonneg ht0] at H
  have hη : q.η ≤ (q.R - q.V*q.t₁) / 2 := min_le_left _ _
  rw [mem_closedBall, dist_eq_norm]
  calc
    _ = ‖(Z (-(t : ℂ))-A) + (d : ℂ)‖ := by congr 1; ring
    _ ≤ ‖Z (-(t : ℂ))-A‖ + |d| := by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using norm_add_le (Z (-(t : ℂ))-A) (d : ℂ)
    _ ≤ q.V*q.t₁ + q.η := add_le_add
      (H.trans (mul_le_mul_of_nonneg_left ht.2 q.V_pos.le)) (abs_le.mpr hd)
    _ ≤ q.R := by linarith only [hη,q.physical_clearance]

/-- At every ray anchor the forward transverse derivative has sign -σ
throughout the same strip, with a lower bound independent of t and ρ. -/
theorem Chart.strip_transverse (D : Chart q A F FPrime FSecond Z ZPrime σ)
    {t d : ℝ} (ht : t ∈ Icc q.t₀ q.t₁) (hd : d ∈ Icc (-q.η) q.η) :
    q.m ≤ (-σ) * (FPrime (Z (-(t : ℂ)) + (d : ℂ))).im ∧
      (-σ) * (FPrime (Z (-(t : ℂ)) + (d : ℂ))).im ≤ q.M := by
  let p := -(t : ℂ)
  have ht0 : 0 ≤ t := q.t₀_pos.le.trans ht.1
  have hp : p ∈ ball (0 : ℂ) q.S := by
    simpa only [p, mem_ball, dist_zero_right, norm_neg, Complex.norm_of_nonneg ht0] using
      ht.2.trans_lt q.t₁_lt_S
  have hσ : -σ = 1 ∨ -σ = -1 := by rcases D.sign with h|h <;> simp [h]
  have hLow : q.μ ≤ (-σ) * (FPrime (Z p)).im := by
    apply transverse_center_lower_of_inverse (D.inverse p (ball_subset_closedBall hp)).2 q.my_pos q.V_pos
    · simpa only [Complex.neg_im,neg_mul_neg] using D.vertical (ball_subset_closedBall hp)
    · exact D.inverse_speed hp
  have hmem : Z p ∈ closedBall A q.R := by
    have h0 : (0 : ℝ) ∈ Icc (-q.η) q.η := ⟨neg_nonpos.mpr q.η_pos.le,q.η_pos.le⟩
    simpa only [p, Complex.ofReal_zero,add_zero] using D.strip_mem ht h0
  have hUpper : (-σ) * (FPrime (Z p)).im ≤ q.U := by
    apply le_trans _ (D.forward (Z p) hmem).2.1
    rcases hσ with h|h
    · rw [h,one_mul]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    · rw [h,neg_one_mul]; exact (neg_le_abs _).trans (Complex.abs_im_le_norm _)
  exact transverse_signed_band_on_horizontal hσ q.η_pos.le q.K_nonneg q.η_mul_K_le
    ⟨hLow,hUpper⟩
    (fun s hs => (D.forward _ (D.strip_mem ht hs)).2.2.1)
    (fun s hs => (D.forward _ (D.strip_mem ht hs)).2.2.2) hd

/-- Heights in a common inward ray band. On a given chart the actual
central graph can be used as the base as soon as its values on the ray
are identified. -/
def axisHeights (q : Scales) (Z : ℂ → ℂ) : Set ℝ :=
  (fun t : ℝ => (Z (-(t : ℂ))).im) '' Icc q.t₀ q.t₁

private theorem Chart.axisHeight_hasDeriv
    (D : Chart q A F FPrime FSecond Z ZPrime σ)
    {t : ℝ} (ht : t ∈ Icc q.t₀ q.t₁) :
    HasDerivAt (fun x : ℝ => (Z (-(x : ℂ))).im) (-(ZPrime (-(t : ℂ))).im) t := by
  have hp : -(t : ℂ) ∈ closedBall (0 : ℂ) q.S := by
    simpa only [mem_closedBall, dist_zero_right, norm_neg,
      Complex.norm_of_nonneg (q.t₀_pos.le.trans ht.1)] using ht.2.trans q.t₁_lt_S.le
  have hc : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
    simpa only [Complex.ofReal_one] using (hasDerivAt_id' t).ofReal_comp
  have H := (D.inverse _ hp).1.comp t hc.neg
  have H' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t H
  simpa only [Function.comp_def, Complex.imCLM_apply, Pi.neg_apply, mul_neg, mul_one, Complex.neg_im] using H'

/-- The signed inward depth is increasing with slope at least my.
Thus a fixed positive radial band does not collapse in physical height. -/
theorem Chart.axisHeight_increment (D : Chart q A F FPrime FSecond Z ZPrime σ)
    {t u : ℝ} (ht : t ∈ Icc q.t₀ q.t₁) (hu : u ∈ Icc q.t₀ q.t₁) (htu : t ≤ u) :
    q.my*(u-t) ≤ (-σ) * ((Z (-(u : ℂ))).im - (Z (-(t : ℂ))).im) := by
  let g : ℝ → ℝ := fun x => (-σ) * (Z (-(x : ℂ))).im
  have hg (x : ℝ) (hx : x ∈ Icc q.t₀ q.t₁) :
      HasDerivAt g (σ*(ZPrime (-(x : ℂ))).im) x := by
    simpa only [g,neg_mul_neg] using (D.axisHeight_hasDeriv hx).const_mul (-σ)
  have hD (x : ℝ) (hx : x ∈ interior (Icc q.t₀ q.t₁)) : q.my ≤ deriv g x := by
    have H : x ∈ Icc q.t₀ q.t₁ := interior_subset hx
    rw [(hg x H).deriv]
    apply D.vertical
    simpa only [mem_closedBall,dist_zero_right,norm_neg,
      Complex.norm_of_nonneg (q.t₀_pos.le.trans H.1)] using H.2.trans q.t₁_lt_S.le
  have H := (convex_Icc q.t₀ q.t₁).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt) hD t ht u hu htu
  calc
    _ ≤ g u - g t := H
    _ = _ := by dsimp [g]; ring

/-- The common physical heights form exactly the closed interval
between the endpoint heights of the radial band. -/
theorem Chart.axisHeights_eq_uIcc (D : Chart q A F FPrime FSecond Z ZPrime σ) :
    axisHeights q Z = uIcc (Z (-(q.t₀ : ℂ))).im (Z (-(q.t₁ : ℂ))).im := by
  let f : ℝ → ℝ := fun x => (Z (-(x : ℂ))).im
  have hle : q.t₀ ≤ q.t₁ := q.t₀_lt_t₁.le
  have hc : ContinuousOn f (Icc q.t₀ q.t₁) :=
    fun t ht => (D.axisHeight_hasDeriv ht).continuousAt.continuousWithinAt
  have hmin : q.t₀ ∈ Icc q.t₀ q.t₁ := ⟨le_rfl,hle⟩
  have hmax : q.t₁ ∈ Icc q.t₀ q.t₁ := ⟨hle,le_rfl⟩
  change f '' Icc q.t₀ q.t₁ = uIcc (f q.t₀) (f q.t₁)
  rcases D.sign with hσ | hσ
  · have ha : AntitoneOn f (Icc q.t₀ q.t₁) := by
      intro t ht u hu htu
      have H := D.axisHeight_increment ht hu htu
      rw [hσ] at H
      exact show f u ≤ f t by
        dsimp [f]
        linarith only [H,mul_nonneg q.my_pos.le (sub_nonneg.mpr htu)]
    rw [uIcc_of_ge (ha hmin hmax hle)]
    exact hc.image_Icc_of_antitoneOn hle ha
  · have hm : MonotoneOn f (Icc q.t₀ q.t₁) := by
      intro t ht u hu htu
      have H := D.axisHeight_increment ht hu htu
      rw [hσ] at H
      exact show f t ≤ f u by
        dsimp [f]
        linarith only [H,mul_nonneg q.my_pos.le (sub_nonneg.mpr htu)]
    rw [uIcc_of_le (hm hmin hmax hle)]
    exact hc.image_Icc_of_monotoneOn hle hm

theorem Chart.horizontalStrip_of_axis (D : Chart q A F FPrime FSecond Z ZPrime σ)
    (χ : ℝ → ℝ)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ))) :
    HorizontalStrip F FPrime χ (axisHeights q Z) (-σ) q.η q.m q.M := by
  refine ⟨?_,q.η_pos,q.m_pos,?_,?_,?_,?_⟩
  · rcases D.sign with h|h <;> simp [h]
  · unfold Scales.m Scales.M
    linarith only [q.U_pos]
  · rintro y ⟨t,ht,rfl⟩
    have htS : -(t : ℂ) ∈ closedBall (0 : ℂ) q.S := by
      simpa only [mem_closedBall, dist_zero_right, norm_neg,
        Complex.norm_of_nonneg (q.t₀_pos.le.trans ht.1)] using ht.2.trans q.t₁_lt_S.le
    simp [horizontalHeight, shiftedPoint, hχ t ht, D.right _ htS]
  · rintro y ⟨t,ht,rfl⟩ d hd
    simpa only [shiftedPoint, hχ t ht] using (D.forward _ (D.strip_mem ht hd)).1
  · rintro y ⟨t,ht,rfl⟩ d hd
    simpa only [shiftedPoint, hχ t ht] using D.strip_transverse ht hd

/-- One physical height determines at most one point of an inverse
horizontal model line inside the certified disk. -/
theorem Chart.model_line_height_injective (D : Chart q A F FPrime FSecond Z ZPrime σ)
    {p v : ℂ} (hp : p ∈ closedBall (0 : ℂ) q.S)
    (hv : v ∈ closedBall (0 : ℂ) q.S) (him : p.im = v.im)
    (heq : (Z p).im = (Z v).im) : p = v := by
  let w := (p.im : ℂ) * Complex.I
  let B : Set ℝ := (fun x : ℝ => w + (x : ℂ)) ⁻¹' closedBall (0 : ℂ) q.S
  have Bconv : Convex ℝ B :=
    ((convex_closedBall (0 : ℂ) q.S).translate_preimage_right w).linear_preimage Complex.ofRealCLM.toLinearMap
  have hp0 : w + (p.re : ℂ) = p := by
    apply Complex.ext <;> simp [w, Complex.mul_re, Complex.mul_im]
  have hv0 : w + (v.re : ℂ) = v := by
    apply Complex.ext <;> simp [w, him, Complex.mul_re, Complex.mul_im]
  have hpB : p.re ∈ B := by show w + (p.re : ℂ) ∈ closedBall (0 : ℂ) q.S; rwa [hp0]
  have hvB : v.re ∈ B := by show w + (v.re : ℂ) ∈ closedBall (0 : ℂ) q.S; rwa [hv0]
  let g : ℝ → ℝ := fun x => σ * (Z (w + (x : ℂ))).im
  have hg (x : ℝ) (hx : x ∈ B) :
      HasDerivAt g (σ * (ZPrime (w + (x : ℂ))).im) x := by
    have H := horizontalDeriv (D.inverse _ hx).1
    have H' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x H
    simpa only [g, Function.comp_def, Complex.imCLM_apply] using H'.const_mul σ
  have hmono : StrictMonoOn g B := strictMonoOn_of_deriv_pos Bconv
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      have hx' : x ∈ B := interior_subset hx
      rw [(hg x hx').deriv]
      exact q.my_pos.trans_le (D.vertical (show w + (x : ℂ) ∈ closedBall (0 : ℂ) q.S from hx')))
  have hre : p.re = v.re := hmono.injOn hpB hvB (by simp [g, hp0,hv0,heq])
  exact Complex.ext hre him

/-- Control both chart coordinates of an IVT solution. No sign premise
on the determinant or phase outside the original chart is used. -/
theorem Chart.level_chart_range (D : Chart q A F FPrime FSecond Z ZPrime σ)
    {t ρ d : ℝ} (ht : t ∈ Icc q.t₀ q.t₁) (hρ : ρ ∈ Ioc 0 q.ρmax)
    (hd : d ∈ Icc (-q.η) q.η) (hsmall : |d| ≤ q.c₁ * ρ / q.m) :
    let z := F (Z (-(t : ℂ)) + (d : ℂ))
    z.re < 0 ∧ ‖z‖ ∈ Icc q.lower q.upper ∧ z ∈ closedBall (0 : ℂ) q.S := by
  intro z
  have ht0 : 0 ≤ t := q.t₀_pos.le.trans ht.1
  have htS : -(t : ℂ) ∈ closedBall (0 : ℂ) q.S := by
    simpa only [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht0] using
      ht.2.trans q.t₁_lt_S.le
  have hv := horizontalVariation F (Z (-(t : ℂ))) q.η_pos.le hd
    (fun s hs => ⟨(D.forward _ (D.strip_mem ht hs)).1,(D.forward _ (D.strip_mem ht hs)).2.1⟩)
  have he : ‖z + (t : ℂ)‖ ≤ q.e := by
    rw [D.right _ htS,sub_neg_eq_add] at hv
    exact hv.trans ((mul_le_mul_of_nonneg_left hsmall q.U_pos.le).trans (q.drift_of_rho hρ))
  obtain ⟨hx, hlo, hhi⟩ := chartPoint_radial_control ht0 he
  have hEt : q.e ≤ q.t₀ / 2 := min_le_left _ _
  have hES : q.e ≤ (q.S - q.t₁) / 2 := min_le_right _ _
  have hT₀ := ht.1
  have hT₁ := ht.2
  have hrad₀ : q.lower ≤ ‖z‖ := by unfold Scales.lower; linarith only [hlo,hEt,hT₀]
  have hrad₁ : ‖z‖ ≤ q.upper := by unfold Scales.upper; linarith only [hhi,hES,hT₁]
  refine ⟨by linarith only [hx,hEt,hT₀,q.t₀_pos],⟨hrad₀,hrad₁⟩,?_⟩
  rw [mem_closedBall,dist_zero_right]
  exact hrad₁.trans (by unfold Scales.upper; linarith only [q.t₁_lt_S])

/-- The model horizontal image over the certified common annular band. -/
def horizontalImage (q : Scales) (Z : ℂ → ℂ) (tipUpper right : Bool) (ρ : ℝ) : Set ℂ :=
  (Z ∘ lensHorizontal (q.c₁*ρ) (endpointLensUpper tipUpper right)) '' Icc q.lower q.upper

theorem Chart.horizontalImage_height_injective
    (D : Chart q A F FPrime FSecond Z ZPrime σ) (tipUpper right : Bool)
    {ρ : ℝ} (hρ : ρ ∈ Ioc 0 q.ρmax) :
    Set.InjOn Complex.im (horizontalImage q Z tipUpper right ρ) := by
  have hl (r : ℝ) (hr : r ∈ Icc q.lower q.upper) :
      lensHorizontal (q.c₁*ρ) (endpointLensUpper tipUpper right) r ∈ closedBall (0 : ℂ) q.S := by
    have hr0 : 0 ≤ r := (show 0 ≤ q.lower by unfold Scales.lower; positivity [q.t₀_pos]).trans hr.1
    have hc : 0 ≤ q.c₁*ρ := mul_nonneg q.c₁_pos.le hρ.1.le
    have hsmall : q.c₁*ρ ≤ r := (q.level_le_lower hρ).trans hr.1
    have H : ‖lensHorizontal (q.c₁*ρ) (endpointLensUpper tipUpper right) r‖ ^ 2 = r^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, lensHorizontal_re, lensHorizontal_im, ← sq, ← sq,
        neg_sq, Real.sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ hc hr0).2 hsmall))]
      cases endpointLensUpper tipUpper right <;> simp [lensHeight]
    rw [mem_closedBall,dist_zero_right]
    have hn : ‖lensHorizontal (q.c₁*ρ) (endpointLensUpper tipUpper right) r‖ ≤ r :=
      (sq_le_sq₀ (norm_nonneg _) hr0).1 H.le
    exact hn.trans (hr.2.trans (by unfold Scales.upper; linarith only [q.t₁_lt_S]))
  rintro a ⟨r,hr,rfl⟩ b ⟨t,ht,rfl⟩ h
  exact congrArg Z (D.model_line_height_injective (hl r hr) (hl t ht)
    (by simp only [lensHorizontal_im]) h)


/-- For every height over the certified inward band, the unique physical
signed level is exactly the unique point of the certified model horizontal
image at that height. The radial lower endpoint is already beyond the
right-hand join of the model transition. -/
theorem Chart.unique_level_matches_endpoint
    {tipUpper : Bool}
    (D : Chart q A F FPrime FSecond Z ZPrime (sideSign tipUpper)) (χ : ℝ → ℝ)
    (hχ : ∀ t ∈ Icc q.t₀ q.t₁, graphPoint χ (Z (-(t : ℂ))).im = Z (-(t : ℂ)))
    {t ρ : ℝ} (ht : t ∈ Icc q.t₀ q.t₁) (hρ : ρ ∈ Ioc 0 q.ρmax) (right : Bool) :
    let w₀ := Z (-(t : ℂ))
    let level := (-sideSign tipUpper) * (sideSign right * (q.c₁*ρ))
    let P := fun d : ℝ => d ∈ Icc (-q.η) q.η ∧ (F (w₀ + (d : ℂ))).im = level
    (∃! d, P d) ∧ 2*(q.C₁*ρ) ≤ q.lower ∧
      (∀ d, P d →
        {w : ℂ | w ∈ horizontalImage q Z tipUpper right ρ ∧ w.im = w₀.im} =
          {w₀ + (d : ℂ)}) := by
  intro w₀ level P
  have hy : w₀.im ∈ axisHeights q Z := ⟨t,ht,rfl⟩
  have hCart (d : ℝ) : shiftedPoint χ w₀.im d = w₀ + (d : ℂ) := by
    unfold shiftedPoint
    rw [show graphPoint χ w₀.im = w₀ from hχ t ht]
  have hHeight (d : ℝ) : horizontalHeight F χ w₀.im d = (F (w₀ + (d : ℂ))).im := by
    rw [horizontalHeight,hCart d]
  obtain ⟨hUnique,hBound⟩ := horizontal_offset_existsUnique
    (D.horizontalStrip_of_axis χ hχ) hy hρ.1 q.c₁_pos (q.width_of_rho hρ).le right
  refine ⟨?_,q.transition_radius hρ,?_⟩
  · simpa only [P,level,hHeight] using hUnique
  · intro d hd
    have hh := hBound d hd.1 (by simpa only [hHeight] using hd.2)
    have hsmall : |d| ≤ q.c₁*ρ/q.m := hh.2.2.trans_le hh.2.1
    let w := w₀ + (d : ℂ)
    let z := F w
    have hRange : z.re < 0 ∧ ‖z‖ ∈ Icc q.lower q.upper ∧ z ∈ closedBall (0 : ℂ) q.S :=
      D.level_chart_range ht hρ hd.1 hsmall
    have hinv : Z z = w := D.left w (D.strip_mem ht hd.1) hRange.2.2
    have hw : w ∈ horizontalImage q Z tipUpper right ρ :=
      physical_mem_lensHorizontal tipUpper right hinv hRange.1.le hd.2 hRange.2.1
    have hwim : w.im = w₀.im := by simp [w, Complex.add_im]
    ext a
    constructor
    · intro ha
      exact Set.mem_singleton_iff.mpr ((D.horizontalImage_height_injective tipUpper right hρ)
        ha.1 hw (ha.2.trans hwim.symm))
    · intro ha
      have he : a = w := Set.mem_singleton_iff.mp ha
      exact ⟨he ▸ hw, he ▸ hwim⟩


end
end Nuttall.DeficitI.LensCommonCollar

#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.strip_mem
#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.strip_transverse
#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.model_line_height_injective
#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.level_chart_range
#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.unique_level_matches_endpoint
#print axioms Nuttall.DeficitI.LensCommonCollar.exists_fixed_radial_band
#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.axisHeight_increment
#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.axisHeights_eq_uIcc
