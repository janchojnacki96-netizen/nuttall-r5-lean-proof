import Nuttall.DeficitICauchyArcSubdivision
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Arclength coordinates for a regular finite Cauchy arc

The arclength function has a positive strict derivative on an open interval
containing the compact parameter interval. Its monotone inverse is therefore
differentiable at the two compact endpoints as well as in the interior.
The resulting unit-speed data are the input to the piece subdivision theorem.
-/

noncomputable section

open MeasureTheory Set Filter Function
open scoped RealInnerProductSpace Topology Interval

namespace Nuttall.DeficitI

/-- Derivative of the speed at a nonzero complex velocity, using the
real inner product on ℂ. -/
def cauchyCurveSpeedDeriv (z w : ℂ) : ℝ := (@inner ℝ ℂ _ z w) / ‖z‖

/-- Normalize a complex tangent in the real Euclidean norm. -/
def cauchyCurveUnitTangent (z : ℂ) : ℂ := ‖z‖⁻¹ • z

/-- Derivative of normalized velocity in the original parameter. -/
def cauchyCurveUnitTangentDeriv (z w : ℂ) : ℂ :=
  ‖z‖⁻¹ • w + (-cauchyCurveSpeedDeriv z w / ‖z‖^2) • z

theorem cauchyCurveSpeed_hasDerivAt {v : ℝ → ℂ} {w : ℂ} {x : ℝ}
    (hv : HasDerivAt v w x) (h0 : v x ≠ 0) :
    HasDerivAt (fun t => ‖v t‖) (cauchyCurveSpeedDeriv (v x) w) x := by
  have hn := (norm_pos_iff.mpr h0).ne'
  have H := hv.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at H
  convert H using 1
  unfold cauchyCurveSpeedDeriv
  field_simp [hn]

theorem cauchyCurveSpeedDeriv_abs_le (z w : ℂ) (h0 : z ≠ 0) :
    |cauchyCurveSpeedDeriv z w| ≤ ‖w‖ := by
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr h0
  rw [cauchyCurveSpeedDeriv, abs_div, abs_of_pos hz, div_le_iff₀ hz, mul_comm ‖w‖ ‖z‖]
  exact abs_real_inner_le_norm z w

theorem cauchyCurveUnitTangent_norm (z : ℂ) (h0 : z ≠ 0) :
    ‖cauchyCurveUnitTangent z‖ = 1 := by
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr h0
  rw [cauchyCurveUnitTangent, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz),
    inv_mul_cancel₀ hz.ne']

theorem cauchyCurveUnitTangent_hasDerivAt {v : ℝ → ℂ} {w : ℂ} {x : ℝ}
    (hv : HasDerivAt v w x) (h0 : v x ≠ 0) :
    HasDerivAt (fun t => cauchyCurveUnitTangent (v t)) (cauchyCurveUnitTangentDeriv (v x) w) x := by
  have hi := (cauchyCurveSpeed_hasDerivAt hv h0).inv (norm_pos_iff.mpr h0).ne'
  exact hi.smul hv

/-- In the original parameter the normalized tangent changes by at most
twice the acceleration divided by speed. An additional inverse speed
enters when passing to the unit-speed arclength parameter. -/
theorem cauchyCurveUnitTangentDeriv_norm_le (z w : ℂ) (h0 : z ≠ 0) :
    ‖cauchyCurveUnitTangentDeriv z w‖ ≤ 2*‖w‖/‖z‖ := by
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr h0
  calc
    ‖cauchyCurveUnitTangentDeriv z w‖
        ≤ ‖(‖z‖⁻¹ : ℝ) • w‖ + ‖(-cauchyCurveSpeedDeriv z w / ‖z‖^2 : ℝ) • z‖ :=
      norm_add_le _ _
    _ = ‖w‖/‖z‖ + |cauchyCurveSpeedDeriv z w|/‖z‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_div, abs_neg, abs_of_nonneg (sq_nonneg ‖z‖), abs_of_pos (inv_pos.mpr hz)]
      field_simp [hz.ne']
    _ ≤ ‖w‖/‖z‖ + ‖w‖/‖z‖ :=
      add_le_add_right (div_le_div_of_nonneg_right (cauchyCurveSpeedDeriv_abs_le z w h0) hz.le) _
    _ = _ := by ring


/-- Cumulative speed starting at the physical left endpoint a. It is
only used on an open interval where the derivative data hold. -/
def cauchyCurveArclength (v : ℝ → ℂ) (a t : ℝ) : ℝ :=
  ∫ u in a..t, ‖v u‖

@[simp] theorem cauchyCurveArclength_at_left (v : ℝ → ℂ) (a : ℝ) :
    cauchyCurveArclength v a a = 0 := intervalIntegral.integral_same

theorem cauchyCurveArclength_hasStrictDerivAt {v : ℝ → ℂ} {a x lo hi : ℝ}
    (ha : a ∈ Ioo lo hi) (hx : x ∈ Ioo lo hi)
    (hv : ContinuousOn v (Ioo lo hi)) :
    HasStrictDerivAt (cauchyCurveArclength v a) ‖v x‖ x := by
  have hc : ContinuousOn (fun u => ‖v u‖) (Ioo lo hi) := hv.norm
  have hc' := hc.mono (ordConnected_Ioo.uIcc_subset ha hx)
  exact intervalIntegral.integral_hasStrictDerivAt_right hc'.intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hc.continuousAt (isOpen_Ioo.mem_nhds hx))

theorem cauchyCurveArclength_strictMonoOn {v : ℝ → ℂ} {a lo hi : ℝ}
    (ha : a ∈ Ioo lo hi) (hv : ContinuousOn v (Ioo lo hi))
    (hreg : ∀ x ∈ Ioo lo hi, v x ≠ 0) :
    StrictMonoOn (cauchyCurveArclength v a) (Ioo lo hi) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo lo hi)
    (fun x hx => (cauchyCurveArclength_hasStrictDerivAt ha hx hv).hasDerivAt.continuousAt.continuousWithinAt)
  intro x hx
  have h := interior_subset hx
  rw [(cauchyCurveArclength_hasStrictDerivAt ha h hv).hasDerivAt.deriv]
  exact norm_pos_iff.mpr (hreg x h)

/-- The inverse is chosen on the open regular parameter interval, not
just the closed arc. This distinction provides full derivatives at endpoints. -/
def cauchyCurveArclengthInv (v : ℝ → ℂ) (a lo hi : ℝ) : ℝ → ℝ :=
  invFunOn (cauchyCurveArclength v a) (Ioo lo hi)

theorem cauchyCurveArclengthInv_leftInvOn {v : ℝ → ℂ} {a lo hi : ℝ}
    (ha : a ∈ Ioo lo hi) (hv : ContinuousOn v (Ioo lo hi))
    (hreg : ∀ x ∈ Ioo lo hi, v x ≠ 0) :
    LeftInvOn (cauchyCurveArclengthInv v a lo hi) (cauchyCurveArclength v a) (Ioo lo hi) :=
  (cauchyCurveArclength_strictMonoOn ha hv hreg).injOn.leftInvOn_invFunOn

theorem cauchyCurveArclengthInv_hasStrictDerivAt {v : ℝ → ℂ} {a x lo hi : ℝ}
    (ha : a ∈ Ioo lo hi) (hx : x ∈ Ioo lo hi)
    (hv : ContinuousOn v (Ioo lo hi)) (hreg : ∀ x ∈ Ioo lo hi, v x ≠ 0) :
    HasStrictDerivAt (cauchyCurveArclengthInv v a lo hi) ‖v x‖⁻¹ (cauchyCurveArclength v a x) := by
  have hD := cauchyCurveArclength_hasStrictDerivAt ha hx hv
  have hleft := cauchyCurveArclengthInv_leftInvOn ha hv hreg
  have hN : ∀ᶠ y : ℝ in 𝓝 x, y ∈ Ioo lo hi := isOpen_Ioo.mem_nhds hx
  exact hD.to_local_left_inverse (norm_pos_iff.mpr (hreg x hx)).ne'
    (hN.mono fun _ hy => hleft hy)


/-- Derivatives on the genuine open interval, and quantitative speed and
acceleration bounds only where used, on the compact subinterval. This
interface in particular accepts regular C² parameter models. -/
structure CauchyRegularCurveData (γ v w : ℝ → ℂ) (lo a b hi m M V : ℝ) : Prop where
  left_open : lo < a
  ordered : a ≤ b
  right_open : b < hi
  curve_deriv : ∀ x ∈ Ioo lo hi, HasDerivAt γ (v x) x
  velocity_deriv : ∀ x ∈ Ioo lo hi, HasDerivAt v (w x) x
  regular : ∀ x ∈ Ioo lo hi, v x ≠ 0
  speed_pos : 0 < m
  speed_lower : ∀ x ∈ Icc a b, m ≤ ‖v x‖
  speed_upper : ∀ x ∈ Icc a b, ‖v x‖ ≤ V
  acceleration_upper : ∀ x ∈ Icc a b, ‖w x‖ ≤ M

section RegularCurve

variable {γ v w : ℝ → ℂ} {lo a b hi m M V : ℝ}

theorem CauchyRegularCurveData.compact_subset (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    Icc a b ⊆ Ioo lo hi := fun _ hx => ⟨D.left_open.trans_le hx.1, hx.2.trans_lt D.right_open⟩

theorem CauchyRegularCurveData.left_mem (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    a ∈ Ioo lo hi := D.compact_subset ⟨le_rfl,D.ordered⟩

theorem CauchyRegularCurveData.velocity_continuousOn (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    ContinuousOn v (Ioo lo hi) := fun x hx => (D.velocity_deriv x hx).continuousAt.continuousWithinAt

/-- The measured length is between the constant-speed bounds times the
width of the original parameter interval. -/
theorem CauchyRegularCurveData.length_bounds (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    m*(b-a) ≤ cauchyCurveArclength v a b ∧ cauchyCurveArclength v a b ≤ V*(b-a) := by
  have hc : ContinuousOn (fun x => ‖v x‖) (Icc a b) := D.velocity_continuousOn.norm.mono D.compact_subset
  have hInt : IntervalIntegrable (fun x => ‖v x‖) volume a b := hc.intervalIntegrable_of_Icc D.ordered
  have h1 := intervalIntegral.integral_mono_on D.ordered intervalIntegrable_const hInt D.speed_lower
  have h2 := intervalIntegral.integral_mono_on D.ordered hInt intervalIntegrable_const D.speed_upper
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b-a) m] at h1
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b-a) V] at h2
  exact ⟨h1,h2⟩

theorem CauchyRegularCurveData.arclength_image (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    (cauchyCurveArclength v a) '' Icc a b = Icc 0 (cauchyCurveArclength v a b) := by
  have hc : ContinuousOn (cauchyCurveArclength v a) (Icc a b) := fun x hx =>
    (cauchyCurveArclength_hasStrictDerivAt D.left_mem (D.compact_subset hx)
      D.velocity_continuousOn).hasDerivAt.continuousAt.continuousWithinAt
  have hm := (cauchyCurveArclength_strictMonoOn D.left_mem D.velocity_continuousOn
    D.regular).monotoneOn.mono D.compact_subset
  simpa only [cauchyCurveArclength_at_left] using hc.image_Icc_of_monotoneOn D.ordered hm

theorem CauchyRegularCurveData.inverse_mem (D : CauchyRegularCurveData γ v w lo a b hi m M V)
    {s : ℝ} (hs : s ∈ Icc 0 (cauchyCurveArclength v a b)) :
    cauchyCurveArclengthInv v a lo hi s ∈ Icc a b := by
  rw [← D.arclength_image] at hs
  obtain ⟨x,hx,rfl⟩ := hs
  have hleft := cauchyCurveArclengthInv_leftInvOn D.left_mem D.velocity_continuousOn D.regular
  rwa [hleft (D.compact_subset hx)]

theorem CauchyRegularCurveData.arclength_inverse (D : CauchyRegularCurveData γ v w lo a b hi m M V)
    {s : ℝ} (hs : s ∈ Icc 0 (cauchyCurveArclength v a b)) :
    cauchyCurveArclength v a (cauchyCurveArclengthInv v a lo hi s) = s := by
  rw [← D.arclength_image] at hs
  obtain ⟨x,hx,rfl⟩ := hs
  have hleft := cauchyCurveArclengthInv_leftInvOn D.left_mem D.velocity_continuousOn D.regular
  rw [hleft (D.compact_subset hx)]

theorem CauchyRegularCurveData.inverse_left (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    cauchyCurveArclengthInv v a lo hi 0 = a := by
  have hleft := cauchyCurveArclengthInv_leftInvOn D.left_mem D.velocity_continuousOn D.regular
  simpa only [cauchyCurveArclength_at_left] using hleft D.left_mem

theorem CauchyRegularCurveData.inverse_right (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    cauchyCurveArclengthInv v a lo hi (cauchyCurveArclength v a b) = b :=
  cauchyCurveArclengthInv_leftInvOn D.left_mem D.velocity_continuousOn D.regular
    (D.compact_subset ⟨D.ordered,le_rfl⟩)

theorem CauchyRegularCurveData.inverse_hasStrictDerivAt (D : CauchyRegularCurveData γ v w lo a b hi m M V)
    {s : ℝ} (hs : s ∈ Icc 0 (cauchyCurveArclength v a b)) :
    HasStrictDerivAt (cauchyCurveArclengthInv v a lo hi)
      ‖v (cauchyCurveArclengthInv v a lo hi s)‖⁻¹ s := by
  have H := cauchyCurveArclengthInv_hasStrictDerivAt D.left_mem
    (D.compact_subset (D.inverse_mem hs)) D.velocity_continuousOn D.regular
  rwa [D.arclength_inverse hs] at H

/-- The arclength change of variables does not reverse the parent orientation. -/
theorem CauchyRegularCurveData.inverse_strictMonoOn (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    StrictMonoOn (cauchyCurveArclengthInv v a lo hi) (Icc 0 (cauchyCurveArclength v a b)) := by
  intro s hs t ht hst
  by_contra! h
  have hm := (cauchyCurveArclength_strictMonoOn D.left_mem D.velocity_continuousOn D.regular).monotoneOn
    (D.compact_subset (D.inverse_mem ht)) (D.compact_subset (D.inverse_mem hs)) h
  exact (not_le_of_gt hst) (by rwa [D.arclength_inverse ht, D.arclength_inverse hs] at hm)

end RegularCurve

/-- The original curve pulled back by the monotone arclength inverse. -/
def cauchyCurveArclengthParam (γ v : ℝ → ℂ) (a lo hi : ℝ) (s : ℝ) : ℂ :=
  γ (cauchyCurveArclengthInv v a lo hi s)

def cauchyCurveArclengthTangent (v : ℝ → ℂ) (a lo hi : ℝ) (s : ℝ) : ℂ :=
  cauchyCurveUnitTangent (v (cauchyCurveArclengthInv v a lo hi s))

def cauchyCurveArclengthAcceleration (v w : ℝ → ℂ) (a lo hi : ℝ) (s : ℝ) : ℂ :=
  let x := cauchyCurveArclengthInv v a lo hi s
  ‖v x‖⁻¹ • cauchyCurveUnitTangentDeriv (v x) (w x)

/-- Full unit-speed parent arc data, with an explicit curvature bound. All
derivatives in the target are actual HasDerivAt, including at the endpoints. -/
theorem CauchyRegularCurveData.arclengthParam
    {γ v w : ℝ → ℂ} {lo a b hi m M V : ℝ}
    (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    CauchyBoundedCurvatureArcData (cauchyCurveArclengthParam γ v a lo hi)
      (cauchyCurveArclengthTangent v a lo hi) (2*M/m^2) (cauchyCurveArclength v a b) := by
  have hL : 0 ≤ cauchyCurveArclength v a b :=
    (mul_nonneg D.speed_pos.le (sub_nonneg.mpr D.ordered)).trans D.length_bounds.1
  have hM : 0 ≤ M := (norm_nonneg _).trans (D.acceleration_upper a ⟨le_rfl,D.ordered⟩)
  have hc (s : ℝ) (hs : s ∈ Icc 0 (cauchyCurveArclength v a b)) :
      HasDerivAt (cauchyCurveArclengthParam γ v a lo hi) (cauchyCurveArclengthTangent v a lo hi s) s := by
    have H := (D.curve_deriv _ (D.compact_subset (D.inverse_mem hs))).scomp s (D.inverse_hasStrictDerivAt hs).hasDerivAt
    unfold cauchyCurveArclengthParam cauchyCurveArclengthTangent cauchyCurveUnitTangent
    exact H
  have ht (s : ℝ) (hs : s ∈ Icc 0 (cauchyCurveArclength v a b)) :
      HasDerivAt (cauchyCurveArclengthTangent v a lo hi) (cauchyCurveArclengthAcceleration v w a lo hi s) s := by
    have hx := D.compact_subset (D.inverse_mem hs)
    have H := (cauchyCurveUnitTangent_hasDerivAt (D.velocity_deriv _ hx) (D.regular _ hx)).scomp s
      (D.inverse_hasStrictDerivAt hs).hasDerivAt
    unfold cauchyCurveArclengthTangent cauchyCurveArclengthAcceleration
    exact H
  refine ⟨⟨hL,hc,fun s hs => (ht s hs).continuousAt.continuousWithinAt,?_⟩,by positivity,?_⟩
  · intro s hs
    exact cauchyCurveUnitTangent_norm _ (D.regular _ (D.compact_subset (D.inverse_mem hs)))
  · refine ⟨cauchyCurveArclengthAcceleration v w a lo hi,ht,?_⟩
    intro s hs
    let x := cauchyCurveArclengthInv v a lo hi s
    have hx : x ∈ Icc a b := D.inverse_mem hs
    have hreg := D.regular x (D.compact_subset hx)
    have hspd := D.speed_lower x hx
    have hp : 0 < ‖v x‖ := D.speed_pos.trans_le hspd
    have hinv : 0 < ‖v x‖⁻¹ := inv_pos.mpr hp
    change ‖(‖v x‖⁻¹ : ℝ) • cauchyCurveUnitTangentDeriv (v x) (w x)‖ ≤ 2*M/m^2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinv]
    calc
      _ ≤ ‖v x‖⁻¹ * (2*‖w x‖/‖v x‖) :=
        mul_le_mul_of_nonneg_left (cauchyCurveUnitTangentDeriv_norm_le _ _ hreg) hinv.le
      _ = 2*‖w x‖/‖v x‖^2 := by ring
      _ ≤ 2*M/‖v x‖^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (D.acceleration_upper x hx) (by norm_num)) (sq_nonneg _)
      _ ≤ 2*M/m^2 := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos D.speed_pos)
        (pow_le_pow_left₀ D.speed_pos.le hspd 2)


/-- Reparametrization preserves the exact image of the compact arc. -/
theorem CauchyRegularCurveData.arclengthParam_image
    {γ v w : ℝ → ℂ} {lo a b hi m M V : ℝ}
    (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    (cauchyCurveArclengthParam γ v a lo hi) '' Icc 0 (cauchyCurveArclength v a b) = γ '' Icc a b := by
  ext q
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨cauchyCurveArclengthInv v a lo hi s,D.inverse_mem hs,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨cauchyCurveArclength v a x,?_ ,?_⟩
    · rw [← D.arclength_image]
      exact ⟨x,hx,rfl⟩
    · unfold cauchyCurveArclengthParam
      rw [cauchyCurveArclengthInv_leftInvOn D.left_mem D.velocity_continuousOn D.regular
        (D.compact_subset hx)]

theorem CauchyRegularCurveData.arclengthParam_endpoints
    {γ v w : ℝ → ℂ} {lo a b hi m M V : ℝ}
    (D : CauchyRegularCurveData γ v w lo a b hi m M V) :
    cauchyCurveArclengthParam γ v a lo hi 0 = γ a ∧
      cauchyCurveArclengthParam γ v a lo hi (cauchyCurveArclength v a b) = γ b := by
  simp only [cauchyCurveArclengthParam, D.inverse_left, D.inverse_right, and_self]

/-- A projected tangent estimate on the original parameter curve is
retained after normalization when stated relative to the speed. -/
theorem CauchyRegularCurveData.arclengthTangent_projection_lower
    {γ v w : ℝ → ℂ} {lo a b hi m M V : ℝ}
    (D : CauchyRegularCurveData γ v w lo a b hi m M V) (ω : ℂ) (c : ℝ)
    (hproj : ∀ x ∈ Icc a b, c*‖v x‖ ≤ cauchyArcUnitProjection ω (v x))
    {s : ℝ} (hs : s ∈ Icc 0 (cauchyCurveArclength v a b)) :
    c ≤ cauchyArcUnitProjection ω (cauchyCurveArclengthTangent v a lo hi s) := by
  let x := cauchyCurveArclengthInv v a lo hi s
  have hx : x ∈ Icc a b := D.inverse_mem hs
  have hspd : 0 < ‖v x‖ := D.speed_pos.trans_le (D.speed_lower x hx)
  change c ≤ cauchyArcUnitProjection ω ((‖v x‖⁻¹ : ℝ) • v x)
  rw [map_smul, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  exact (le_div_iff₀ hspd).2 (hproj x hx)

end Nuttall.DeficitI
