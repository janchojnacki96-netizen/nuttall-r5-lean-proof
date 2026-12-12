import Nuttall.DeficitICauchyArcSubdivision
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Physical circle and outward ray geometry for D8

The geometric bounds are for the actual circular and vertical pieces,
not for the lens or the central phase graph. Rotation and translation
are explicit so the same proof treats the upper and lower attachments
and both adjoining arcs of each circle.
-/

noncomputable section

open MeasureTheory Set Filter

namespace Nuttall.DeficitI

/-- A radius-ρ circle with angular origin in the direction u. -/
def cauchyCirclePoint (z u : ℂ) (ρ θ : ℝ) : ℂ :=
  z + u * circleMap 0 ρ θ

/-- Unit-speed arclength patch starting at the angular origin.
The parameter η is either 1 or -1. -/
def cauchyCirclePatch (z u : ℂ) (ρ η s : ℝ) : ℂ :=
  cauchyCirclePoint z u ρ (η*s/ρ)

def cauchyCirclePatchVel (u : ℂ) (ρ η s : ℝ) : ℂ :=
  (u * ((η : ℂ) * Complex.I)) * circleMap 0 1 (η*s/ρ)

def cauchyCirclePatchAcc (u : ℂ) (ρ η s : ℝ) : ℂ :=
  (η/ρ : ℝ) • ((u * ((η : ℂ) * Complex.I)) * (circleMap 0 1 (η*s/ρ) * Complex.I))

/-- The actual outward ray from the circle in its radial direction. -/
def cauchyCircleOutRay (z u : ℂ) (ρ t : ℝ) : ℂ :=
  z + u * ((ρ+t : ℝ) : ℂ)

theorem cauchyCircleOutRay_hasDerivAt (z u : ℂ) (ρ t : ℝ) :
    HasDerivAt (cauchyCircleOutRay z u ρ) u t := by
  have H := ((hasDerivAt_id' t).const_add ρ).ofReal_comp
  have H' := (H.const_mul u).const_add z
  unfold cauchyCircleOutRay
  simpa only [Complex.ofReal_one, mul_one] using H'

theorem cauchyCircleOutRay_eq_patch_zero (z u : ℂ) (ρ η : ℝ) :
    cauchyCircleOutRay z u ρ 0 = cauchyCirclePatch z u ρ η 0 := by
  simp [cauchyCircleOutRay, cauchyCirclePatch, cauchyCirclePoint, circleMap_zero]

private theorem cauchyCircle_direction_abs {η : ℝ} (hη : η = 1 ∨ η = -1) :
    |η| = 1 := by rcases hη with rfl | rfl <;> simp

private theorem cauchyCircle_angleDeriv (ρ η s : ℝ) :
    HasDerivAt (fun t => η*t/ρ) (η/ρ) s := by
  simpa only [mul_one] using ((hasDerivAt_id' s).const_mul η).div_const ρ

theorem cauchyCirclePatch_hasDerivAt {ρ : ℝ} (hρ : 0 < ρ) (z u : ℂ) (η s : ℝ) :
    HasDerivAt (cauchyCirclePatch z u ρ η) (cauchyCirclePatchVel u ρ η s) s := by
  have H := (hasDerivAt_circleMap 0 ρ (η*s/ρ)).scomp s (cauchyCircle_angleDeriv ρ η s)
  have H' := (H.const_mul u).const_add z
  convert H' using 1
  · rfl
  · simp only [cauchyCirclePatchVel, circleMap_zero, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one, one_mul]
    have hn : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    field_simp [hn]

theorem cauchyCirclePatchVel_hasDerivAt (ρ : ℝ) (u : ℂ) (η s : ℝ) :
    HasDerivAt (cauchyCirclePatchVel u ρ η) (cauchyCirclePatchAcc u ρ η s) s := by
  have H := (hasDerivAt_circleMap 0 1 (η*s/ρ)).scomp s (cauchyCircle_angleDeriv ρ η s)
  have H' := H.const_mul (u * ((η : ℂ) * Complex.I))
  convert H' using 1
  · rfl
  · simp only [cauchyCirclePatchAcc, Complex.real_smul]
    ring

theorem cauchyCirclePatchVel_norm {u : ℂ} (hu : ‖u‖ = 1)
    {η : ℝ} (hη : η = 1 ∨ η = -1) (ρ s : ℝ) :
    ‖cauchyCirclePatchVel u ρ η s‖ = 1 := by
  simp [cauchyCirclePatchVel, hu, Complex.norm_real, Real.norm_eq_abs,
    cauchyCircle_direction_abs hη]

theorem cauchyCirclePatchAcc_norm {u : ℂ} (hu : ‖u‖ = 1)
    {η ρ : ℝ} (hη : η = 1 ∨ η = -1) (hρ : 0 < ρ) (s : ℝ) :
    ‖cauchyCirclePatchAcc u ρ η s‖ = ρ⁻¹ := by
  simp [cauchyCirclePatchAcc, hu, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hρ, cauchyCircle_direction_abs hη, one_div]

/-- Every arclength restriction inherits curvature exactly controlled by
1/ρ. The on-circle assumption is not made for any other physical piece. -/
theorem cauchyCirclePatch_boundedCurvature {u : ℂ} (hu : ‖u‖ = 1)
    {η ρ L : ℝ} (hη : η = 1 ∨ η = -1) (hρ : 0 < ρ) (hL : 0 ≤ L) (z : ℂ) :
    CauchyBoundedCurvatureArcData (cauchyCirclePatch z u ρ η)
      (cauchyCirclePatchVel u ρ η) ρ⁻¹ L :=
  ⟨⟨hL,fun s _ => cauchyCirclePatch_hasDerivAt hρ z u η s,
    fun s _ => (cauchyCirclePatchVel_hasDerivAt ρ u η s).continuousAt.continuousWithinAt,
    fun s _ => cauchyCirclePatchVel_norm hu hη ρ s⟩,
    inv_nonneg.mpr hρ.le,
    ⟨cauchyCirclePatchAcc u ρ η,fun s _ => cauchyCirclePatchVel_hasDerivAt ρ u η s,
      fun s _ => (cauchyCirclePatchAcc_norm hu hη hρ s).le⟩⟩

/-- The explicit π/4 patch is short enough for the diagonal Cauchy operator. -/
theorem cauchyCirclePatch_shortData {u : ℂ} (hu : ‖u‖ = 1)
    {η ρ : ℝ} (hη : η = 1 ∨ η = -1) (hρ : 0 < ρ) (z : ℂ) :
    CauchyArcData (cauchyCirclePatch z u ρ η)
      (cauchyCirclePatchVel u ρ η) ρ⁻¹ (ρ*(Real.pi/4)) := by
  have hL : 0 ≤ ρ*(Real.pi/4) := by positivity
  have D := cauchyCirclePatch_boundedCurvature hu hη hρ hL z
  refine ⟨D.curvature_nonneg,hL,?_,D.toFiniteArcData.tangent,D.tangentDeriv,D.toFiniteArcData.tangent_unit⟩
  rw [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
  linarith only [Real.pi_lt_four]


/-- The parameterization lies on precisely the physical radius-ρ circle. -/
theorem cauchyCirclePoint_norm_sub_center {u : ℂ} (hu : ‖u‖ = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (z : ℂ) (θ : ℝ) :
    ‖cauchyCirclePoint z u ρ θ - z‖ = ρ := by
  simp [cauchyCirclePoint, hu, abs_of_nonneg hρ]

/-- Every physical circle point has a relative angular representative
within one principal turn of the attaching radial direction. -/
theorem cauchyCirclePoint_exists_angle {z u p : ℂ} (hu : ‖u‖ = 1)
    {ρ : ℝ} (hp : ‖p-z‖ = ρ) :
    ∃ θ : ℝ, |θ| ≤ Real.pi ∧ cauchyCirclePoint z u ρ θ = p := by
  let q := (p-z)/u
  have hq : ‖q‖ = ρ := by simp [q,hu,hp]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  refine ⟨Complex.arg q,Complex.abs_arg_le_pi _,?_⟩
  have E : circleMap 0 ρ q.arg = q := by
    simpa only [hq, circleMap_zero] using Complex.norm_mul_exp_arg_mul_I q
  rw [cauchyCirclePoint,E]
  dsimp only [q]
  field_simp [hu0]
  ring

/-- The initial tangent of the patch is perpendicular to the outward ray.
Its projection on that initial tangent is exactly cos of the swept angle. -/
theorem cauchyCirclePatch_projectedTangent {u : ℂ} (hu : ‖u‖ = 1)
    {η : ℝ} (hη : η = 1 ∨ η = -1) (ρ s : ℝ) :
    let ω := u * ((η : ℂ) * Complex.I)
    ‖ω‖ = 1 ∧ cauchyArcUnitProjection ω (cauchyCirclePatchVel u ρ η s) = Real.cos (η*s/ρ) := by
  let ω := u * ((η : ℂ) * Complex.I)
  have hω : ‖ω‖ = 1 := by
    simp [ω, hu, Complex.norm_real, Real.norm_eq_abs, cauchyCircle_direction_abs hη]
  refine ⟨hω,?_⟩
  change (((starRingEnd ℂ) ω) * (ω * circleMap 0 1 (η*s/ρ))).re = _
  rw [← mul_assoc,Complex.conj_mul',hω,pow_two,Complex.ofReal_one,one_mul,one_mul,
    circleMap_zero_re,one_mul]

private theorem cauchyCirclePatch_angle_abs {η ρ s : ℝ} (hη : η = 1 ∨ η = -1)
    (hρ : 0 < ρ) (hs : 0 ≤ s) : |η*s/ρ| = s/ρ := by
  rw [abs_div,abs_mul,cauchyCircle_direction_abs hη,one_mul,abs_of_nonneg hs,abs_of_pos hρ]

/-- Uniform forward projection on every arc of angular width π/4. -/
theorem cauchyCirclePatch_projectedTangent_quarter {u : ℂ} (hu : ‖u‖ = 1)
    {η ρ s : ℝ} (hη : η = 1 ∨ η = -1) (hρ : 0 < ρ)
    (hs : s ∈ Icc 0 (ρ*(Real.pi/4))) :
    1/2 ≤ cauchyArcUnitProjection (u * ((η : ℂ) * Complex.I)) (cauchyCirclePatchVel u ρ η s) := by
  rw [(cauchyCirclePatch_projectedTangent hu hη ρ s).2, ← Real.cos_abs,
    cauchyCirclePatch_angle_abs hη hρ hs.1]
  have hsφ : s/ρ ≤ Real.pi/4 := (div_le_iff₀ hρ).2 (by simpa only [mul_comm] using hs.2)
  have hφ : Real.pi/4 ≤ Real.pi := by linarith only [Real.pi_pos]
  have H := Real.antitoneOn_cos ⟨div_nonneg hs.1 hρ.le,hsφ.trans hφ⟩
    ⟨by positivity,hφ⟩ hsφ
  rw [Real.cos_pi_div_four] at H
  exact (by linarith only [Real.one_lt_sqrt_two] : (1:ℝ)/2 ≤ √2/2).trans H

private theorem cauchyCirclePoint_ray_distance_rotate {u : ℂ} (hu : ‖u‖ = 1)
    (z : ℂ) (ρ θ t : ℝ) :
    ‖cauchyCircleOutRay z u ρ t - cauchyCirclePoint z u ρ θ‖ =
      ‖((ρ+t : ℝ) : ℂ) - circleMap 0 ρ θ‖ := by
  unfold cauchyCircleOutRay cauchyCirclePoint
  rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, hu, one_mul]

/-- Two perpendicular physical projections of the actual ray/circle chord.
The radial projection never loses the outward ray distance. -/
theorem cauchyCirclePoint_ray_projections {u : ℂ} (hu : ‖u‖ = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (z : ℂ) (θ t : ℝ) :
    t+ρ*(1-Real.cos θ) ≤ ‖cauchyCircleOutRay z u ρ t - cauchyCirclePoint z u ρ θ‖ ∧
    ρ*|Real.sin θ| ≤ ‖cauchyCircleOutRay z u ρ t - cauchyCirclePoint z u ρ θ‖ := by
  rw [cauchyCirclePoint_ray_distance_rotate hu]
  constructor
  · have H := Complex.re_le_norm (((ρ+t : ℝ) : ℂ) - circleMap 0 ρ θ)
    rw [Complex.sub_re,Complex.ofReal_re,circleMap_zero_re,
      show ρ+t-ρ*Real.cos θ = t+ρ*(1-Real.cos θ) by ring] at H
    exact H
  · have H := Complex.abs_im_le_norm (((ρ+t : ℝ) : ℂ) - circleMap 0 ρ θ)
    rwa [Complex.sub_im,Complex.ofReal_im,zero_sub,circleMap_zero_im,abs_neg,abs_mul,abs_of_nonneg hρ] at H

/-- The short patch and outward ray touch with separation at least (s+t)/3
in actual unit-speed arclength coordinates, for either adjoining patch. -/
theorem cauchyCirclePatch_outRay_touching {u : ℂ} (hu : ‖u‖ = 1) {ρ η s t : ℝ}
    (hρ : 0 < ρ) (hη : η = 1 ∨ η = -1) (z : ℂ)
    (hs : s ∈ Icc 0 (ρ*(Real.pi/4))) (_ht : 0 ≤ t) :
    (1/3 : ℝ)*(s+t) ≤ ‖cauchyCircleOutRay z u ρ t - cauchyCirclePatch z u ρ η s‖ := by
  have H := cauchyCirclePoint_ray_projections hu hρ.le z (η*s/ρ) t
  have htD : t ≤ ‖cauchyCircleOutRay z u ρ t - cauchyCirclePatch z u ρ η s‖ := by
    exact (le_add_of_nonneg_right (mul_nonneg hρ.le (sub_nonneg.mpr (Real.cos_le_one _)))).trans H.1
  have hsφ : |η*s/ρ| ≤ Real.pi/4 := by
    rw [cauchyCirclePatch_angle_abs hη hρ hs.1]
    exact (div_le_iff₀ hρ).2 (by simpa only [mul_comm] using hs.2)
  have hsSin := Real.mul_abs_le_abs_sin (hsφ.trans (by linarith only [Real.pi_pos]))
  have hhalf : (1:ℝ)/2 ≤ 2/Real.pi :=
    (le_div_iff₀ Real.pi_pos).2 (by linarith only [Real.pi_lt_four])
  have hsD : s/2 ≤ ‖cauchyCircleOutRay z u ρ t - cauchyCirclePatch z u ρ η s‖ := calc
    _ = ρ*((1/2 : ℝ)*|η*s/ρ|) := by
      rw [cauchyCirclePatch_angle_abs hη hρ hs.1]
      field_simp [hρ.ne']
    _ ≤ ρ*((2/Real.pi)*|η*s/ρ|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhalf (abs_nonneg _)) hρ.le
    _ ≤ ρ*|Real.sin (η*s/ρ)| := mul_le_mul_of_nonneg_left hsSin hρ.le
    _ ≤ _ := H.2
  linarith only [hsD,htD]

/-- The remainder of the circle is separated from its ray by ρ/4.
Angle θ is taken relative to the attaching radius in the principal turn. -/
theorem cauchyCirclePoint_outRay_away {u : ℂ} (hu : ‖u‖ = 1) {ρ θ t : ℝ} (hρ : 0 < ρ)
    (z : ℂ) (hθ₁ : Real.pi/4 ≤ |θ|) (hθ₂ : |θ| ≤ Real.pi) (ht : 0 ≤ t) :
    ρ/4 ≤ ‖cauchyCircleOutRay z u ρ t - cauchyCirclePoint z u ρ θ‖ := by
  have hc := Real.antitoneOn_cos
    (show Real.pi/4 ∈ Icc 0 Real.pi from ⟨by positivity,by linarith only [Real.pi_pos]⟩)
    (show |θ| ∈ Icc 0 Real.pi from ⟨abs_nonneg _,hθ₂⟩) hθ₁
  rw [Real.cos_abs,Real.cos_pi_div_four] at hc
  have hs : √(2:ℝ) ≤ 3/2 := (Real.sqrt_le_iff).2 ⟨by norm_num,by norm_num⟩
  have hcos : Real.cos θ ≤ 3/4 := by linarith only [hc,hs]
  calc
    ρ/4 = ρ*(1-3/4) := by ring
    _ ≤ ρ*(1-Real.cos θ) := mul_le_mul_of_nonneg_left (by linarith only [hcos]) hρ.le
    _ ≤ t+ρ*(1-Real.cos θ) := le_add_of_nonneg_left ht
    _ ≤ _ := (cauchyCirclePoint_ray_projections hu hρ.le z θ t).1


/-- Intrinsic version of the short-patch/away dichotomy: every actual
point of the radius-ρ circle either belongs to an attaching patch (on
one of its two sides), or is uniformly separated from the whole ray. -/
theorem cauchyCirclePoint_outRay_dichotomy {z u p : ℂ} (hu : ‖u‖ = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hp : ‖p-z‖ = ρ) :
    (∃ η : ℝ, (η = 1 ∨ η = -1) ∧ ∃ s ∈ Icc 0 (ρ*(Real.pi/4)),
      p = cauchyCirclePatch z u ρ η s) ∨
    (∀ t ≥ 0, ρ/4 ≤ ‖cauchyCircleOutRay z u ρ t - p‖) := by
  obtain ⟨θ,hθ,hp'⟩ := cauchyCirclePoint_exists_angle hu hp
  rcases le_or_gt |θ| (Real.pi/4) with hn | hf
  · left
    rcases le_or_gt 0 θ with hθpos | hθneg
    · refine ⟨1,Or.inl rfl,ρ*θ,⟨mul_nonneg hρ.le hθpos,?_⟩,?_⟩
      · exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) hρ.le
      · rw [cauchyCirclePatch,one_mul,mul_comm ρ θ,mul_div_cancel_right₀ _ hρ.ne']
        exact hp'.symm
    · refine ⟨-1,Or.inr rfl,ρ*(-θ),⟨mul_nonneg hρ.le (neg_nonneg.mpr hθneg.le),?_⟩,?_⟩
      · exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hn) hρ.le
      · have he : (-1 : ℝ) * (ρ*(-θ))/ρ = θ := by field_simp [hρ.ne']
        rw [cauchyCirclePatch,he]
        exact hp'.symm
  · right
    intro t ht
    rw [← hp']
    exact cauchyCirclePoint_outRay_away hu hρ z hf.le hθ ht

/-- Centers of the two circular boundaries in the manuscript coordinates. -/
def cauchyD8CircleCenter (a b : ℝ) : ℂ := ⟨a,b⟩

def cauchyD8UpperCircle (a b ρ θ : ℝ) : ℂ :=
  cauchyCirclePoint (cauchyD8CircleCenter a b) Complex.I ρ θ

def cauchyD8LowerCircle (a b ρ θ : ℝ) : ℂ :=
  cauchyCirclePoint (cauchyD8CircleCenter a (-b)) (-Complex.I) ρ θ

def cauchyD8UpperOutRay (a b ρ t : ℝ) : ℂ :=
  cauchyCircleOutRay (cauchyD8CircleCenter a b) Complex.I ρ t

def cauchyD8LowerOutRay (a b ρ t : ℝ) : ℂ :=
  cauchyCircleOutRay (cauchyD8CircleCenter a (-b)) (-Complex.I) ρ t

/-- The modeled upper ray starts at A+iρ, and is the physical coordinate
of the verified opposite-ray block. -/
theorem cauchyD8UpperOutRay_eq (a b ρ t : ℝ) :
    cauchyD8UpperOutRay a b ρ t = cauchyUpperRay 0 1 a (b+ρ) t := by
  apply Complex.ext <;>
    simp [cauchyD8UpperOutRay,cauchyCircleOutRay,cauchyD8CircleCenter,cauchyUpperRay,
      Complex.mul_re,Complex.mul_im]
  all_goals ring

/-- The modeled lower ray starts at B−iρ. -/
theorem cauchyD8LowerOutRay_eq (a b ρ t : ℝ) :
    cauchyD8LowerOutRay a b ρ t = cauchyLowerRay 0 1 a (b+ρ) t := by
  apply Complex.ext <;>
    simp [cauchyD8LowerOutRay,cauchyCircleOutRay,cauchyD8CircleCenter,cauchyLowerRay,
      Complex.mul_re,Complex.mul_im]
  all_goals ring

/-- Both genuine attachments satisfy the touching bound for either
direction around their respective circle, including the attachment point. -/
theorem cauchyD8CircleOutRays_touching {ρ η s t : ℝ} (hρ : 0 < ρ)
    (hη : η = 1 ∨ η = -1) (a b : ℝ)
    (hs : s ∈ Icc 0 (ρ*(Real.pi/4))) (ht : 0 ≤ t) :
    (1/3 : ℝ)*(s+t) ≤ ‖cauchyD8UpperOutRay a b ρ t -
      cauchyCirclePatch (cauchyD8CircleCenter a b) Complex.I ρ η s‖ ∧
    (1/3 : ℝ)*(s+t) ≤ ‖cauchyD8LowerOutRay a b ρ t -
      cauchyCirclePatch (cauchyD8CircleCenter a (-b)) (-Complex.I) ρ η s‖ :=
  ⟨cauchyCirclePatch_outRay_touching Complex.norm_I hρ hη _ hs ht,
    cauchyCirclePatch_outRay_touching (by simp) hρ hη _ hs ht⟩

private theorem cauchyCirclePoint_im_bounds {u : ℂ} (hu : ‖u‖ = 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (z : ℂ) (θ : ℝ) :
    z.im-ρ ≤ (cauchyCirclePoint z u ρ θ).im ∧ (cauchyCirclePoint z u ρ θ).im ≤ z.im+ρ := by
  have H := Complex.abs_im_le_norm (cauchyCirclePoint z u ρ θ-z)
  rw [Complex.sub_im,cauchyCirclePoint_norm_sub_center hu hρ] at H
  have h := abs_le.mp H
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

/-- The two whole physical circles are uniformly separated under ρ ≤ b/2. -/
theorem cauchyD8CircleCircle_gap {b ρ : ℝ} (hρ : 0 < ρ) (hbr : ρ ≤ b/2)
    (a θ φ : ℝ) :
    2*ρ ≤ ‖cauchyD8UpperCircle a b ρ θ - cauchyD8LowerCircle a b ρ φ‖ := by
  have hp := (cauchyCirclePoint_im_bounds Complex.norm_I hρ.le (cauchyD8CircleCenter a b) θ).1
  have hq := (cauchyCirclePoint_im_bounds (show ‖-Complex.I‖ = 1 by simp)
    hρ.le (cauchyD8CircleCenter a (-b)) φ).2
  have H := Complex.abs_im_le_norm (cauchyD8UpperCircle a b ρ θ - cauchyD8LowerCircle a b ρ φ)
  rw [Complex.sub_im] at H
  have H' := (le_abs_self _).trans H
  change b-ρ ≤ (cauchyD8UpperCircle a b ρ θ).im at hp
  change (cauchyD8LowerCircle a b ρ φ).im ≤ -b+ρ at hq
  linarith only [hp,hq,H',hbr]

/-- Every point of each circle is separated from the opposite outgoing
ray, with vertical chord at least 2b+t. -/
theorem cauchyD8CircleOppositeRay_gap {ρ t : ℝ} (hρ : 0 ≤ ρ) (a b θ : ℝ) :
    2*b+t ≤ ‖cauchyD8UpperOutRay a b ρ t - cauchyD8LowerCircle a b ρ θ‖ ∧
    2*b+t ≤ ‖cauchyD8UpperCircle a b ρ θ - cauchyD8LowerOutRay a b ρ t‖ := by
  have hp := (cauchyCirclePoint_im_bounds Complex.norm_I hρ (cauchyD8CircleCenter a b) θ).1
  have hq := (cauchyCirclePoint_im_bounds (show ‖-Complex.I‖ = 1 by simp)
    hρ (cauchyD8CircleCenter a (-b)) θ).2
  change b-ρ ≤ (cauchyD8UpperCircle a b ρ θ).im at hp
  change (cauchyD8LowerCircle a b ρ θ).im ≤ -b+ρ at hq
  constructor
  · have H := Complex.abs_im_le_norm (cauchyD8UpperOutRay a b ρ t - cauchyD8LowerCircle a b ρ θ)
    rw [Complex.sub_im,cauchyD8UpperOutRay_eq] at H
    simp only [cauchyUpperRay,one_mul,zero_add] at H
    rw [cauchyD8UpperOutRay_eq]
    simp only [cauchyUpperRay,one_mul,zero_add]
    exact (by linarith only [hq] : 2*b+t ≤ b+ρ+t-(cauchyD8LowerCircle a b ρ θ).im).trans
      ((le_abs_self _).trans H)
  · have H := Complex.abs_im_le_norm (cauchyD8UpperCircle a b ρ θ - cauchyD8LowerOutRay a b ρ t)
    rw [Complex.sub_im,cauchyD8LowerOutRay_eq] at H
    simp only [cauchyLowerRay,one_mul,zero_add] at H
    rw [cauchyD8LowerOutRay_eq]
    simp only [cauchyLowerRay,one_mul,zero_add]
    exact (by linarith only [hp] : 2*b+t ≤ (cauchyD8UpperCircle a b ρ θ).im-(-(b+ρ)-t)).trans
      ((le_abs_self _).trans H)


/-- Exact chord length, using the Mathlib exponential/sine chord identity. -/
theorem cauchyCirclePoint_chord {u : ℂ} (hu : ‖u‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (z : ℂ) (θ φ : ℝ) :
    ‖cauchyCirclePoint z u ρ θ-cauchyCirclePoint z u ρ φ‖ =
      2*ρ*|Real.sin ((θ-φ)/2)| := by
  let E (x : ℝ) := Complex.exp ((x : ℂ)*Complex.I)
  have he : E θ = E φ * E (θ-φ) := by
    dsimp only [E]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hd : E θ-E φ = E φ * (E (θ-φ)-1) := by rw [he]; ring
  have hn : ‖E φ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hx : E (θ-φ) = Complex.exp (Complex.I * ((θ-φ : ℝ) : ℂ)) := by
    dsimp only [E]
    rw [mul_comm]
  unfold cauchyCirclePoint
  rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, hu, one_mul]
  simp only [circleMap_zero]
  rw [← mul_sub]
  change ‖(ρ : ℂ)*(E θ-E φ)‖ = _
  rw [hd, norm_mul, norm_mul, hn, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ,
    hx, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  ring

private theorem cauchyCircle_sin_lower_middle {x : ℝ}
    (h₁ : Real.pi/8 ≤ |x|) (h₂ : |x| ≤ 7*Real.pi/8) : 1/4 ≤ |Real.sin x| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnon : 0 ≤ Real.sin |x| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _)
    (h₂.trans (by linarith only [hpi]))
  have hsin : |Real.sin x| = Real.sin |x| := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx] at hnon ⊢
      exact abs_of_nonneg hnon
    · rw [abs_of_neg hx,Real.sin_neg]
      rw [abs_of_neg hx,Real.sin_neg] at hnon
      exact abs_of_nonpos (neg_nonneg.mp hnon)
  have hbound {y : ℝ} (hy₁ : Real.pi/8 ≤ y) (hy₂ : y ≤ Real.pi/2) :
        (1:ℝ)/4 ≤ Real.sin y := calc
      _ = (2/Real.pi)*(Real.pi/8) := by field_simp [Real.pi_ne_zero]; norm_num
      _ ≤ (2/Real.pi)*y := mul_le_mul_of_nonneg_left hy₁ (by positivity)
      _ ≤ _ := Real.mul_le_sin ((by positivity : 0 ≤ Real.pi/8).trans hy₁) hy₂
  rw [hsin]
  rcases le_or_gt |x| (Real.pi/2) with hx | hx
  · exact hbound h₁ hx
  · rw [← Real.sin_pi_sub]
    exact hbound (by linarith only [h₂]) (by linarith only [hx])

/-- When cyclic angular separation is at least π/4, two pieces of the
same circle have Euclidean gap at least ρ/2. The upper angular bound
retains the wrap-around adjacency of the first and last pieces. -/
theorem cauchyCirclePoint_nonneighbor_gap {u : ℂ} (hu : ‖u‖ = 1)
    {ρ θ φ : ℝ} (hρ : 0 ≤ ρ) (z : ℂ)
    (hmin : Real.pi/4 ≤ |θ-φ|) (hmax : |θ-φ| ≤ 7*Real.pi/4) :
    ρ/2 ≤ ‖cauchyCirclePoint z u ρ θ-cauchyCirclePoint z u ρ φ‖ := by
  have he : |(θ-φ)/2| = |θ-φ|/2 := by rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have hs := cauchyCircle_sin_lower_middle (x := (θ-φ)/2)
    (by rw [he]; linarith only [hmin]) (by rw [he]; linarith only [hmax])
  calc
    ρ/2 = 2*ρ*(1/4) := by ring
    _ ≤ 2*ρ*|Real.sin ((θ-φ)/2)| := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := (cauchyCirclePoint_chord hu hρ z θ φ).symm

/-- Two adjoining short patches on one radius-ρ circle satisfy the
touching lower bound with their lengths measured away from the join. -/
theorem cauchyCirclePatch_adjoining_touching {u : ℂ} (hu : ‖u‖ = 1) {ρ s t : ℝ}
    (hρ : 0 < ρ) (z : ℂ) (hs : s ∈ Icc 0 (ρ*(Real.pi/4)))
    (ht : t ∈ Icc 0 (ρ*(Real.pi/4))) :
    (1/2 : ℝ)*(s+t) ≤ ‖cauchyCirclePatch z u ρ 1 s-cauchyCirclePatch z u ρ (-1) t‖ := by
  have hn : 0 ≤ s+t := add_nonneg hs.1 ht.1
  have htθ : (s+t)/ρ/2 ≤ Real.pi/2 := by
    have H : (s+t)/ρ ≤ Real.pi := (div_le_iff₀ hρ).2 (by
      nlinarith only [hs.2,ht.2,mul_nonneg hρ.le Real.pi_pos.le])
    linarith only [H]
  have hbs := Real.mul_le_sin (by positivity : 0 ≤ (s+t)/ρ/2) htθ
  have hhalf : (1:ℝ)/2 ≤ 2/Real.pi :=
    (le_div_iff₀ Real.pi_pos).2 (by linarith only [Real.pi_lt_four])
  have he : ((1 : ℝ)*s/ρ-(-1 : ℝ)*t/ρ)/2 = (s+t)/ρ/2 := by ring
  unfold cauchyCirclePatch
  rw [cauchyCirclePoint_chord hu hρ.le,he]
  calc
    _ ≤ (2/Real.pi)*(s+t) := mul_le_mul_of_nonneg_right hhalf hn
    _ = 2*ρ*((2/Real.pi)*((s+t)/ρ/2)) := by field_simp [hρ.ne',Real.pi_ne_zero]
    _ ≤ 2*ρ*Real.sin ((s+t)/ρ/2) := mul_le_mul_of_nonneg_left hbs (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)


/-- Shift the angular origin without moving the circle or changing radius. -/
theorem cauchyCirclePoint_rotate (z u : ℂ) (ρ θ₀ θ : ℝ) :
    cauchyCirclePoint z (u*circleMap 0 1 θ₀) ρ θ = cauchyCirclePoint z u ρ (θ₀+θ) := by
  simp only [cauchyCirclePoint,mul_assoc,circleMap_zero_mul,one_mul]

/-- Every physical circle is covered by eight explicitly short angular
patches of equal radius and arclength, using the original outward radius
as the first octant's initial direction. -/
theorem cauchyCircle_eight_short_patches_cover {z u p : ℂ} (hu : ‖u‖ = 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hp : ‖p-z‖ = ρ) :
    ∃ k : Fin 8, ∃ s ∈ Icc 0 (ρ*(Real.pi/4)),
      cauchyCirclePatch z (u*circleMap 0 1 ((k.val : ℝ)*(Real.pi/4))) ρ 1 s = p := by
  obtain ⟨θ,hθ,hp'⟩ := cauchyCirclePoint_exists_angle hu hp
  have ha : ∃ α ∈ Icc 0 (2*Real.pi), cauchyCirclePoint z u ρ α = p := by
    rcases le_or_gt 0 θ with hθp | hθn
    · exact ⟨θ,⟨hθp,((le_abs_self _).trans hθ).trans (by linarith only [Real.pi_pos])⟩,hp'⟩
    · refine ⟨θ+2*Real.pi,⟨?_,?_⟩,?_⟩
      · have hb := (neg_le_abs θ).trans hθ
        linarith only [hb,Real.pi_pos]
      · linarith only [hθn]
      · unfold cauchyCirclePoint
        rw [periodic_circleMap]
        exact hp'
  obtain ⟨α,hα,hαp⟩ := ha
  by_cases h0 : α = 0
  · subst α
    refine ⟨0,0,⟨le_rfl,by positivity⟩,?_⟩
    simpa [cauchyCirclePatch,cauchyCirclePoint_rotate] using hαp
  · have hpos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm h0)
    have hcov := Ioc_subset_biUnion_Ioc 8 (fun n => (n : ℝ)*(Real.pi/4))
    have hac : α ∈ Ioc ((↑(0:ℕ) : ℝ)*(Real.pi/4)) ((↑(8:ℕ) : ℝ)*(Real.pi/4)) := by
      exact ⟨by simpa using hpos,by norm_num; linarith only [hα.2]⟩
    obtain ⟨j,hj⟩ := mem_iUnion.1 (hcov hac)
    obtain ⟨hj8,haj⟩ := mem_iUnion.1 hj
    let k : Fin 8 := ⟨j,Finset.mem_range.1 hj8⟩
    let β := (j : ℝ)*(Real.pi/4)
    have hβ : β < α := haj.1
    have hend : α ≤ β+Real.pi/4 := by
      simpa only [β,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using haj.2
    refine ⟨k,ρ*(α-β),⟨mul_nonneg hρ.le (sub_nonneg.mpr hβ.le),
      mul_le_mul_of_nonneg_left (by linarith only [hend]) hρ.le⟩,?_⟩
    change cauchyCirclePatch z (u*circleMap 0 1 β) ρ 1 (ρ*(α-β)) = p
    have hφ : (1:ℝ)*(ρ*(α-β))/ρ = α-β := by field_simp [hρ.ne']
    rw [cauchyCirclePatch,hφ,cauchyCirclePoint_rotate,show β+(α-β) = α by ring]
    exact hαp

end Nuttall.DeficitI
