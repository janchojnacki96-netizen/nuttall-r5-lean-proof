import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Quantitative inverse on a prescribed complex disk

Unlike a qualitative local inverse at a simple zero, this module finds
an explicit disk in the image by Banach contraction on the **closed**
physical disk. Interior points then have the analytic inverse with
explicit derivative and distortion constants. The phase-dependent
choice of a common input disk and its derivative bounds is separate.
-/

noncomputable section

open Set Metric Filter
open scoped ENNReal NNReal Topology

namespace Nuttall.DeficitI

/-- All input estimates are assumed on the entire prescribed disk.
Here analytic at a point means analytic on an ambient neighborhood. -/
structure QuantitativeInverseChartData where
  F : ℂ → ℂ
  F₁ : ℂ → ℂ
  center : ℂ
  A : ℂ
  R : ℝ
  η : ℝ≥0
  R_pos : 0 < R
  η_small : (η : ℝ) ≤ 1/8
  A_ne : A ≠ 0
  zero : F center = 0
  atCenter : F₁ center = A
  analytic : ∀ z ∈ closedBall center R, AnalyticAt ℂ F z
  deriv : ∀ z ∈ closedBall center R, HasDerivAt F (F₁ z) z
  close : ∀ z ∈ closedBall center R, ‖F₁ z-A‖ ≤ (η : ℝ)*‖A‖

namespace QuantitativeInverseChartData

def m (D : QuantitativeInverseChartData) : ℝ := (1-(D.η : ℝ))*‖D.A‖
def M (D : QuantitativeInverseChartData) : ℝ := (1+(D.η : ℝ))*‖D.A‖
def imageRadius (D : QuantitativeInverseChartData) : ℝ := D.m*D.R

theorem A_norm_pos (D : QuantitativeInverseChartData) : 0 < ‖D.A‖ := norm_pos_iff.mpr D.A_ne

theorem η_lt_one (D : QuantitativeInverseChartData) : (D.η : ℝ) < 1 := by
  linarith only [D.η_small]

theorem m_pos (D : QuantitativeInverseChartData) : 0 < D.m :=
  mul_pos (sub_pos.mpr D.η_lt_one) D.A_norm_pos

theorem M_pos (D : QuantitativeInverseChartData) : 0 < D.M :=
  mul_pos (by positivity) D.A_norm_pos

theorem imageRadius_pos (D : QuantitativeInverseChartData) : 0 < D.imageRadius :=
  mul_pos D.m_pos D.R_pos

/-- Derivative variation is integrated on the connecting line
segment in the original closed disk. -/
theorem chord_error (D : QuantitativeInverseChartData) {z w : ℂ}
    (hz : z ∈ closedBall D.center D.R) (hw : w ∈ closedBall D.center D.R) :
    ‖D.F w-D.F z-D.A*(w-z)‖ ≤ (D.η : ℝ)*‖D.A‖*‖w-z‖ := by
  let G (z : ℂ) := D.F z-D.A*z
  have hG (x : ℂ) (hx : x ∈ closedBall D.center D.R) :
      HasDerivAt G (D.F₁ x-D.A) x := by
    have H := (D.deriv x hx).sub ((hasDerivAt_id' x).const_mul D.A)
    rw [mul_one] at H
    exact H.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
  have H := (convex_closedBall D.center D.R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hG s hs).hasDerivWithinAt) D.close hz hw
  rwa [show G w-G z = D.F w-D.F z-D.A*(w-z) by unfold G; ring] at H

/-- Two-sided distortion on the *whole* disk, not only along a radius. -/
theorem biLipschitz (D : QuantitativeInverseChartData) {z w : ℂ}
    (hz : z ∈ closedBall D.center D.R) (hw : w ∈ closedBall D.center D.R) :
    D.m*‖w-z‖ ≤ ‖D.F w-D.F z‖ ∧ ‖D.F w-D.F z‖ ≤ D.M*‖w-z‖ := by
  let p := D.F w-D.F z
  let q := D.A*(w-z)
  have he : ‖p-q‖ ≤ (D.η : ℝ)*‖D.A‖*‖w-z‖ := D.chord_error hz hw
  have hp := norm_sub_le p (p-q)
  rw [sub_sub_cancel] at hp
  have hq := norm_add_le (p-q) q
  rw [sub_add_cancel] at hq
  have hEq : ‖q‖ = ‖D.A‖*‖w-z‖ := norm_mul ..
  rw [hEq] at hp hq
  constructor <;> dsimp only [m,M] <;> nlinarith only [he,hp,hq]

theorem injOn_disk (D : QuantitativeInverseChartData) : InjOn D.F (closedBall D.center D.R) := by
  intro z hz w hw h
  have H := (D.biLipschitz hz hw).1
  rw [h,sub_self,norm_zero] at H
  have h0 := nonpos_of_mul_nonpos_right H D.m_pos
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))).symm

theorem deriv_bounds (D : QuantitativeInverseChartData) {z : ℂ}
    (hz : z ∈ closedBall D.center D.R) :
    D.m ≤ ‖D.F₁ z‖ ∧ ‖D.F₁ z‖ ≤ D.M := by
  have e := D.close z hz
  have h₁ := norm_sub_le (D.F₁ z) (D.F₁ z-D.A)
  have h₂ := norm_add_le (D.F₁ z-D.A) D.A
  rw [sub_sub_cancel] at h₁
  rw [sub_add_cancel] at h₂
  constructor <;> dsimp only [m,M] <;> nlinarith only [h₁,h₂,e]

theorem deriv_ne_zero (D : QuantitativeInverseChartData) {z : ℂ}
    (hz : z ∈ closedBall D.center D.R) : D.F₁ z ≠ 0 :=
  norm_ne_zero_iff.mp (D.m_pos.trans_le (D.deriv_bounds hz).1).ne'

/-- The actual Newton-type map with constant denominator A. Its
Lipschitz constant is η even at the boundary of the input disk. -/
def contraction (D : QuantitativeInverseChartData) (w z : ℂ) : ℂ :=
  z+(w-D.F z)/D.A

theorem contraction_lip (D : QuantitativeInverseChartData) (w : ℂ) :
    LipschitzOnWith D.η (D.contraction w) (closedBall D.center D.R) := by
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro y hy z hz
  have hE : D.contraction w y-D.contraction w z =
      -(D.F y-D.F z-D.A*(y-z))/D.A := by
    unfold contraction
    field_simp [D.A_ne]
    ring
  rw [hE,norm_div,norm_neg]
  exact (div_le_iff₀ D.A_norm_pos).2 (by
    simpa only [mul_assoc,mul_comm ‖D.A‖ ‖y-z‖] using D.chord_error hz hy)

theorem contraction_maps (D : QuantitativeInverseChartData) {w : ℂ}
    (hw : w ∈ closedBall (0:ℂ) D.imageRadius) :
    MapsTo (D.contraction w) (closedBall D.center D.R) (closedBall D.center D.R) := by
  intro z hz
  have hc : D.center ∈ closedBall D.center D.R := mem_closedBall_self D.R_pos.le
  have H : ‖D.contraction w z-D.contraction w D.center‖ ≤ (D.η : ℝ)*‖z-D.center‖ :=
    (lipschitzOnWith_iff_norm_sub_le.mp (D.contraction_lip w)) hz hc
  have hZ : ‖z-D.center‖ ≤ D.R := by simpa only [mem_closedBall,dist_eq_norm] using hz
  have hW : ‖w‖ ≤ D.imageRadius := by simpa only [mem_closedBall,dist_zero_right] using hw
  have hcW : ‖D.contraction w D.center-D.center‖ ≤ (1-(D.η : ℝ))*D.R := by
    rw [contraction,D.zero,sub_zero,add_sub_cancel_left,norm_div]
    exact (div_le_iff₀ D.A_norm_pos).2 (by
      simpa only [imageRadius,m,mul_assoc,mul_comm ‖D.A‖ D.R] using hW)
  have hT := norm_add_le (D.contraction w z-D.contraction w D.center)
    (D.contraction w D.center-D.center)
  rw [sub_add_sub_cancel] at hT
  rw [mem_closedBall,dist_eq_norm]
  have hη : 0 ≤ (D.η : ℝ) := D.η.coe_nonneg
  have hD := mul_le_mul_of_nonneg_left hZ hη
  linarith only [hT,H,hcW,hD]

/-- Every w in the explicit closed image disk has a unique preimage
in the closed input disk. The proof uses the Banach fixed-point theorem,
not compactness or unspecified inverse-function radii. -/
theorem exists_unique_preimage (D : QuantitativeInverseChartData) {w : ℂ}
    (hw : w ∈ closedBall (0:ℂ) D.imageRadius) :
    ∃! z : ℂ, z ∈ closedBall D.center D.R ∧ D.F z = w := by
  let S := closedBall D.center D.R
  have hM : MapsTo (D.contraction w) S S := D.contraction_maps hw
  let T : S → S := hM.restrict (D.contraction w) S S
  have hLip : LipschitzWith D.η T :=
    LipschitzWith.of_dist_le_mul fun x y => by
      change dist (D.contraction w x) (D.contraction w y) ≤ (D.η : ℝ)*dist (x : ℂ) y
      simp only [dist_eq_norm]
      exact lipschitzOnWith_iff_norm_sub_le.mp (D.contraction_lip w) x.2 y.2
  have hc : ContractingWith D.η T := ⟨by exact_mod_cast D.η_lt_one,hLip⟩
  have hz : D.center ∈ S := mem_closedBall_self D.R_pos.le
  obtain ⟨z,hz,hfix,_,_⟩ := ContractingWith.exists_fixedPoint' (isClosed_closedBall.isComplete) hM hc hz
    (edist_ne_top _ _)
  have he : D.F z = w := by
    have h := hfix.eq
    change z+(w-D.F z)/D.A = z at h
    have hd : (w-D.F z)/D.A = 0 := by linear_combination h
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hd).resolve_right D.A_ne)).symm
  exact ⟨z,⟨hz,he⟩,fun y hy => D.injOn_disk hy.1 hz (hy.2.trans he.symm)⟩

/-- The selected inverse is the unique fixed point whenever the input
is in the certified image disk; nothing is asserted outside it. -/
def inverse (D : QuantitativeInverseChartData) (w : ℂ) : ℂ := by
  classical
  exact if hw : w ∈ closedBall (0:ℂ) D.imageRadius then
    (D.exists_unique_preimage hw).exists.choose else D.center

theorem inverse_spec (D : QuantitativeInverseChartData) {w : ℂ}
    (hw : w ∈ closedBall (0:ℂ) D.imageRadius) :
    D.inverse w ∈ closedBall D.center D.R ∧ D.F (D.inverse w) = w := by
  unfold inverse
  rw [dite_eq_left hw]
  exact (D.exists_unique_preimage hw).exists.choose_spec

theorem inverse_left (D : QuantitativeInverseChartData) {z : ℂ}
    (hz : z ∈ closedBall D.center D.R)
    (hw : D.F z ∈ closedBall (0:ℂ) D.imageRadius) :
    D.inverse (D.F z) = z :=
  D.injOn_disk (D.inverse_spec hw).1 hz (D.inverse_spec hw).2

theorem inverse_zero (D : QuantitativeInverseChartData) : D.inverse 0 = D.center := by
  have H := D.inverse_left (mem_closedBall_self D.R_pos.le)
    (show D.F D.center ∈ closedBall (0:ℂ) D.imageRadius from
      D.zero.symm ▸ mem_closedBall_self D.imageRadius_pos.le)
  rwa [D.zero] at H

/-- Bi-Lipschitz constants for the inverse, equivalently the original
constants with sides reversed. -/
theorem inverse_distortion (D : QuantitativeInverseChartData) {u w : ℂ}
    (hu : u ∈ closedBall (0:ℂ) D.imageRadius) (hw : w ∈ closedBall (0:ℂ) D.imageRadius) :
    ‖w-u‖/D.M ≤ ‖D.inverse w-D.inverse u‖ ∧
      ‖D.inverse w-D.inverse u‖ ≤ ‖w-u‖/D.m := by
  have H := D.biLipschitz (D.inverse_spec hu).1 (D.inverse_spec hw).1
  rw [(D.inverse_spec hu).2,(D.inverse_spec hw).2] at H
  exact ⟨(div_le_iff₀ D.M_pos).2 (by simpa only [mul_comm] using H.2),
    (le_div_iff₀ D.m_pos).2 (by simpa only [mul_comm] using H.1)⟩

theorem inverse_mem_ball (D : QuantitativeInverseChartData) {w : ℂ}
    (hw : w ∈ ball (0:ℂ) D.imageRadius) :
    D.inverse w ∈ ball D.center D.R := by
  have h := (D.inverse_distortion (mem_closedBall_self D.imageRadius_pos.le)
    (ball_subset_closedBall hw)).2
  rw [D.inverse_zero,sub_zero] at h
  have hw' : ‖w‖ < D.m*D.R := by simpa only [mem_ball,dist_zero_right,imageRadius] using hw
  rw [mem_ball,dist_eq_norm]
  exact h.trans_lt ((div_lt_iff₀ D.m_pos).2 (by simpa only [mul_comm] using hw'))

/-- The same globally chosen inverse has the local derivative at every
interior image point. We use both membership neighborhoods to identify
its local left inverse, rather than choosing an unrelated branch. -/
theorem inverse_hasStrictDerivAt (D : QuantitativeInverseChartData) {w : ℂ}
    (hw : w ∈ ball (0:ℂ) D.imageRadius) :
    HasStrictDerivAt D.inverse (D.F₁ (D.inverse w))⁻¹ w := by
  let z := D.inverse w
  have hz : z ∈ ball D.center D.R := D.inverse_mem_ball hw
  have H := D.inverse_spec (ball_subset_closedBall hw)
  have he : D.F z = w := H.2
  have ha := D.analytic _ H.1
  have hD : HasStrictDerivAt D.F (D.F₁ z) z := by
    have H' := ha.hasStrictDerivAt
    rw [(D.deriv _ H.1).deriv] at H'
    exact H'
  have hg : ∀ᶠ x in 𝓝 z, D.inverse (D.F x) = x := by
    have hi : ∀ᶠ x in 𝓝 z, x ∈ ball D.center D.R := isOpen_ball.mem_nhds hz
    have hp : ∀ᶠ x in 𝓝 z, D.F x ∈ ball (0:ℂ) D.imageRadius :=
      (D.deriv _ H.1).continuousAt.tendsto.eventually
        (isOpen_ball.mem_nhds (show D.F z ∈ ball (0:ℂ) D.imageRadius by rwa [he]))
    exact (hi.and hp).mono fun _ hx => D.inverse_left
      (ball_subset_closedBall hx.1) (ball_subset_closedBall hx.2)
  have HD := hD.to_local_left_inverse (D.deriv_ne_zero H.1) hg
  rw [he] at HD
  exact HD

theorem inverse_hasDerivAt (D : QuantitativeInverseChartData) {w : ℂ}
    (hw : w ∈ ball (0:ℂ) D.imageRadius) :
    HasDerivAt D.inverse (D.F₁ (D.inverse w))⁻¹ w :=
  (D.inverse_hasStrictDerivAt hw).hasDerivAt

theorem inverse_analyticOnNhd (D : QuantitativeInverseChartData) :
    AnalyticOnNhd ℂ D.inverse (ball (0:ℂ) D.imageRadius) := by
  exact (show DifferentiableOn ℂ D.inverse (ball (0:ℂ) D.imageRadius) from
    fun _ hz => (D.inverse_hasDerivAt hz).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball

/-- The derivative named as a function, for composition with the
geometric methods on the inverse chart. -/
def inverseDerivative (D : QuantitativeInverseChartData) (w : ℂ) : ℂ :=
  (D.F₁ (D.inverse w))⁻¹

theorem inverse_deriv_bounds (D : QuantitativeInverseChartData) {w : ℂ}
    (hw : w ∈ ball (0:ℂ) D.imageRadius) :
    D.M⁻¹ ≤ ‖D.inverseDerivative w‖ ∧ ‖D.inverseDerivative w‖ ≤ D.m⁻¹ := by
  have hz := (D.inverse_spec (ball_subset_closedBall hw)).1
  have H := D.deriv_bounds hz
  have hp := D.m_pos.trans_le H.1
  rw [inverseDerivative,norm_inv]
  exact ⟨inv_anti₀ hp H.2,inv_anti₀ D.m_pos H.1⟩

/-- Inverse derivative is close to its leading reciprocal. For example
an input η≤1/9 gives the 1/8 relative inverse tolerance used by the
physical Airy ray geometry; η≤1/8 alone would only give 1/7. -/
theorem inverse_deriv_close (D : QuantitativeInverseChartData) {w : ℂ}
    (hw : w ∈ ball (0:ℂ) D.imageRadius) :
    ‖D.inverseDerivative w-D.A⁻¹‖ ≤
      ((D.η : ℝ)/(1-(D.η : ℝ)))*‖D.A⁻¹‖ := by
  let z := D.inverse w
  let p := D.F₁ z
  have hz := (D.inverse_spec (ball_subset_closedBall hw)).1
  have hp : p ≠ 0 := D.deriv_ne_zero hz
  have H := (D.deriv_bounds hz).1
  have hb : (D.η : ℝ)*‖D.A‖ / (‖p‖*‖D.A‖) ≤
      ((D.η : ℝ)/(1-(D.η : ℝ)))*‖D.A‖⁻¹ := by
    have hC : 0 < D.m*‖D.A‖ := mul_pos D.m_pos D.A_norm_pos
    calc
      _ ≤ (D.η : ℝ)*‖D.A‖/(D.m*‖D.A‖) := by
        exact div_le_div_of_nonneg_left (by positivity) hC
          (mul_le_mul_of_nonneg_right H D.A_norm_pos.le)
      _ = _ := by
        unfold m
        field_simp [D.A_norm_pos.ne', (sub_pos.mpr D.η_lt_one).ne']
  have hEq : p⁻¹-D.A⁻¹ = (D.A-p)/(p*D.A) := by
    field_simp [hp,D.A_ne]
  change ‖p⁻¹-D.A⁻¹‖ ≤ _
  rw [hEq,norm_div,norm_mul,norm_sub_rev,norm_inv]
  exact (div_le_div_of_nonneg_right (D.close _ hz) (by positivity)).trans hb

theorem inverse_deriv_close_eighth (D : QuantitativeInverseChartData) {w : ℂ}
    (hη : (D.η : ℝ) ≤ 1/9) (hw : w ∈ ball (0:ℂ) D.imageRadius) :
    ‖D.inverseDerivative w-D.A⁻¹‖ ≤ ‖D.A⁻¹‖/8 := by
  have h : (D.η : ℝ)/(1-(D.η : ℝ)) ≤ 1/8 := by
    apply (div_le_iff₀ (sub_pos.mpr D.η_lt_one)).2
    linarith only [hη]
  exact (D.inverse_deriv_close hw).trans (by
    simpa only [one_div,mul_comm (8:ℝ)⁻¹,div_eq_mul_inv,one_mul] using
      mul_le_mul_of_nonneg_right h (norm_nonneg D.A⁻¹))

/-- The exact derivative of the inverse derivative. The minus sign
and the cube of the direct derivative follow from differentiating
the reciprocal along the inverse. -/
theorem inverseDerivative_hasDerivAt (D : QuantitativeInverseChartData)
    {F₂ : ℂ → ℂ} (h₂ : ∀ z ∈ closedBall D.center D.R, HasDerivAt D.F₁ (F₂ z) z)
    {w : ℂ} (hw : w ∈ ball (0:ℂ) D.imageRadius) :
    HasDerivAt D.inverseDerivative (-(F₂ (D.inverse w))/(D.F₁ (D.inverse w))^3) w := by
  let z := D.inverse w
  let p := D.F₁ z
  have hz := (D.inverse_spec (ball_subset_closedBall hw)).1
  have hp : p ≠ 0 := D.deriv_ne_zero hz
  have H := (((h₂ z hz).comp w (D.inverse_hasDerivAt hw)).inv hp)
  have he : -(F₂ z*p⁻¹)/p^2 = -(F₂ z)/p^3 := by
    field_simp [hp]
  change HasDerivAt (fun q => (D.F₁ (D.inverse q))⁻¹) (-(F₂ z*p⁻¹)/p^2) w at H
  rw [he] at H
  exact H

theorem inverse_second_deriv_bound (D : QuantitativeInverseChartData) {F₂ : ℂ → ℂ}
    {B : ℝ} (hB : ∀ z ∈ closedBall D.center D.R, ‖F₂ z‖ ≤ B)
    {w : ℂ} (hw : w ∈ ball (0:ℂ) D.imageRadius) :
    ‖-(F₂ (D.inverse w))/(D.F₁ (D.inverse w))^3‖ ≤ B/D.m^3 := by
  have hz := (D.inverse_spec (ball_subset_closedBall hw)).1
  have hm := (D.deriv_bounds hz).1
  rw [norm_div,norm_neg,norm_pow]
  exact (div_le_div_of_nonneg_right (hB _ hz) (by positivity)).trans
    (div_le_div_of_nonneg_left ((norm_nonneg _).trans (hB _ hz)) (by positivity [D.m_pos])
      (pow_le_pow_left₀ D.m_pos.le hm 3))

/-- The selected inverse has the expected linear derivative at the
original chart center. -/
theorem inverseDerivative_zero (D : QuantitativeInverseChartData) :
    D.inverseDerivative 0 = D.A⁻¹ := by
  rw [inverseDerivative,D.inverse_zero,D.atCenter]

/-- A common physical radius and a lower bound for the direct
derivative give a common output disk in a parameter family. -/
theorem imageRadius_uniform_lower (D : QuantitativeInverseChartData)
    {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hrR : r ≤ D.R) (haA : a ≤ ‖D.A‖) :
    (7/8 : ℝ)*a*r ≤ D.imageRadius := by
  have H := mul_le_mul (show (7/8 : ℝ) ≤ 1-(D.η : ℝ) by linarith only [D.η_small])
    haA ha (by linarith only [D.η_small] : 0 ≤ 1-(D.η : ℝ))
  exact mul_le_mul H hrR hr D.m_pos.le

/-- All analytic estimates remain valid on the **closed** half image
disk, with room to spare. This is the chart actually needed for the
subsequent geometry. -/
theorem inverse_closed_halfDisk (D : QuantitativeInverseChartData) (hη : (D.η : ℝ) ≤ 1/9) :
    ∀ w ∈ closedBall (0:ℂ) (D.imageRadius/2),
      D.inverse w ∈ ball D.center D.R ∧ D.F (D.inverse w) = w ∧
      AnalyticAt ℂ D.inverse w ∧ HasDerivAt D.inverse (D.inverseDerivative w) w ∧
      ‖D.inverseDerivative w-D.A⁻¹‖ ≤ ‖D.A⁻¹‖/8 := by
  intro w hw
  have hi : w ∈ ball (0:ℂ) D.imageRadius := by
    exact closedBall_subset_ball (by linarith only [D.imageRadius_pos]) hw
  exact ⟨D.inverse_mem_ball hi,(D.inverse_spec (ball_subset_closedBall hi)).2,
    D.inverse_analyticOnNhd _ hi,D.inverse_hasDerivAt hi,D.inverse_deriv_close_eighth hη hi⟩

/-- A uniform direct second derivative bound on the disk yields
the input derivative variation on every radius with BR≤η|A|. -/
def of_secondDerivative (F F₁ F₂ : ℂ → ℂ) (z₀ A : ℂ) (R B : ℝ) (η : ℝ≥0)
    (hR : 0 < R) (hB : 0 ≤ B) (hη : (η : ℝ) ≤ 1/8) (hA : A ≠ 0)
    (h0 : F z₀ = 0) (h₁ : F₁ z₀ = A)
    (hAna : ∀ z ∈ closedBall z₀ R, AnalyticAt ℂ F z)
    (hF : ∀ z ∈ closedBall z₀ R, HasDerivAt F (F₁ z) z)
    (hF₁ : ∀ z ∈ closedBall z₀ R, HasDerivAt F₁ (F₂ z) z)
    (hF₂ : ∀ z ∈ closedBall z₀ R, ‖F₂ z‖ ≤ B)
    (hBR : B*R ≤ (η : ℝ)*‖A‖) :
    QuantitativeInverseChartData := by
  refine ⟨F,F₁,z₀,A,R,η,hR,hη,hA,h0,h₁,hAna,hF,?_⟩
  intro z hz
  have H := (convex_closedBall z₀ R).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hF₁ z hz).hasDerivWithinAt) hF₂ (mem_closedBall_self hR.le) hz
  rw [h₁] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall,dist_eq_norm] using hz) hB).trans hBR)

end QuantitativeInverseChartData

end Nuttall.DeficitI
