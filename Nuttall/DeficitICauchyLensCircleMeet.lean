import Nuttall.DeficitICauchyPhaseGraphMeet

/-!
# Physical lens/circle joins in the unmodified Airy ray window

The lens contour in §8/9 uses inverse images of the two Airy rays until
the radial cutoff starts at C₁ρ. These inverse images need not be vertical
graphs. A quantitative derivative comparison with the linear chart at the
tip controls their unique first circle exit, transverse angle and operator
geometry. Existence of the inverse chart, its uniform estimates for the
actual phase, and the farther transition/lens geometry remain separate.
-/

noncomputable section

open Set Metric MeasureTheory
open scoped RealInnerProductSpace

namespace Nuttall.DeficitI

/-- A straight ray plus a perturbation whose velocity varies by at
most one eighth of the speed of the straight ray. -/
structure CauchyLensRayData (γ v : ℝ → ℂ) (z d : ℂ) (L : ℝ) : Prop where
  length_nonneg : 0 ≤ L
  linear_ne_zero : d ≠ 0
  anchor : γ 0 = z
  deriv : ∀ r ∈ Icc 0 L, HasDerivAt γ (v r) r
  close : ∀ r ∈ Icc 0 L, ‖v r-d‖ ≤ ‖d‖/8

theorem CauchyLensRayData.chord_error {γ v : ℝ → ℂ} {z d : ℂ} {L s t : ℝ}
    (D : CauchyLensRayData γ v z d L) (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
    ‖γ t-γ s-(t-s) • d‖ ≤ (‖d‖/8)*|t-s| := by
  let f (r : ℝ) := γ r-r • d
  have hf (r : ℝ) (hr : r ∈ Icc 0 L) : HasDerivAt f (v r-d) r := by
    have H := (hasDerivAt_id' r).smul_const d
    have H' := (D.deriv r hr).sub H
    rw [one_smul] at H'
    exact H'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  have H := (convex_Icc (0:ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hf r hr).hasDerivWithinAt) D.close hs ht
  rw [show f t-f s = γ t-γ s-(t-s) • d by
    simp only [f,Complex.real_smul,Complex.ofReal_sub]; ring,
    Real.norm_eq_abs] at H
  exact H

theorem CauchyLensRayData.displacement_error {γ v : ℝ → ℂ} {z d : ℂ} {L r : ℝ}
    (D : CauchyLensRayData γ v z d L) (hr : r ∈ Icc 0 L) :
    ‖γ r-z-r • d‖ ≤ (‖d‖/8)*r := by
  have H := D.chord_error ⟨le_rfl,D.length_nonneg⟩ hr
  rwa [D.anchor,sub_zero,abs_of_nonneg hr.1] at H

/-- The actual radius is (7/8 to 9/8) times the leading chart radius. -/
theorem CauchyLensRayData.radius_bounds {γ v : ℝ → ℂ} {z d : ℂ} {L r : ℝ}
    (D : CauchyLensRayData γ v z d L) (hr : r ∈ Icc 0 L) :
    (7/8 : ℝ)*‖d‖*r ≤ ‖γ r-z‖ ∧ ‖γ r-z‖ ≤ (9/8 : ℝ)*‖d‖*r := by
  have he := D.displacement_error hr
  have H := norm_sub_le (γ r-z) (γ r-z-r • d)
  rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1] at H
  have K := norm_add_le (γ r-z-r • d) (r • d)
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1] at K
  constructor <;> linarith only [H,K,he]

theorem CauchyLensRayData.speed_bounds {γ v : ℝ → ℂ} {z d : ℂ} {L r : ℝ}
    (D : CauchyLensRayData γ v z d L) (hr : r ∈ Icc 0 L) :
    (7/8 : ℝ)*‖d‖ ≤ ‖v r‖ ∧ ‖v r‖ ≤ (9/8 : ℝ)*‖d‖ := by
  have he := D.close r hr
  have H := norm_sub_le (v r) (v r-d)
  rw [sub_sub_cancel] at H
  have K := norm_add_le (v r-d) d
  rw [sub_add_cancel] at K
  constructor <;> linarith only [H,K,he]

theorem CauchyLensRayData.radius_ne_zero {γ v : ℝ → ℂ} {z d : ℂ} {L r : ℝ}
    (D : CauchyLensRayData γ v z d L) (hr : r ∈ Icc 0 L) (hr' : 0 < r) :
    γ r-z ≠ 0 :=
  norm_ne_zero_iff.mp
    ((mul_pos (mul_pos (by norm_num : (0:ℝ) < 7/8) (norm_pos_iff.mpr D.linear_ne_zero)) hr').trans_le
      (D.radius_bounds hr).1).ne'

private theorem cauchyLens_radial_projection (x y : ℂ) :
    cauchyArcUnitProjection (cauchyCurveUnitTangent x) y = cauchyCurveSpeedDeriv x y := by
  change ((starRingEnd ℂ) ((‖x‖⁻¹ : ℝ) • x)*y).re = _
  rw [cauchyCurveSpeedDeriv,Complex.inner,Complex.real_smul,map_mul,Complex.conj_ofReal,mul_assoc,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,div_eq_mul_inv]
  rw [mul_comm y ((starRingEnd ℂ) x),mul_comm ‖x‖⁻¹]

/-- At every (strictly positive) radius in the controlled chart,
the outward unit radius has projection at least |d|/2 on *every*
velocity in the window. In particular this is uniform at the exit. -/
theorem CauchyLensRayData.radial_projection_lower {γ v : ℝ → ℂ} {z d : ℂ} {L r t : ℝ}
    (D : CauchyLensRayData γ v z d L) (hr : r ∈ Icc 0 L) (hr' : 0 < r)
    (ht : t ∈ Icc 0 L) :
    ‖d‖/2 ≤ cauchyArcUnitProjection (cauchyCurveUnitTangent (γ r-z)) (v t) := by
  let m := ‖d‖
  let q := γ r-z
  have hm : 0 < m := norm_pos_iff.mpr D.linear_ne_zero
  have hq : 0 < ‖q‖ := norm_pos_iff.mpr (D.radius_ne_zero hr hr')
  have hrad : ‖q‖ ≤ (9/8 : ℝ)*m*r := (D.radius_bounds hr).2
  have h1 := (abs_le.mp (abs_real_inner_le_norm (q-r • d) d)).1
  have h1a : ‖q-r • d‖*m ≤ (m/8)*r*m :=
    mul_le_mul_of_nonneg_right (D.displacement_error hr) hm.le
  have h2 := (abs_le.mp (abs_real_inner_le_norm q (v t-d))).1
  have h2a : ‖q‖*‖v t-d‖ ≤ ((9/8 : ℝ)*m*r)*(m/8) :=
    mul_le_mul hrad (D.close t ht) (norm_nonneg _) (by positivity)
  have he1 : (@inner ℝ ℂ _ (q-r • d) d) = (@inner ℝ ℂ _ q d)-r*m^2 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have he2 : (@inner ℝ ℂ _ q (v t-d)) = (@inner ℝ ℂ _ q (v t))-(@inner ℝ ℂ _ q d) := inner_sub_right ..
  have H : (47/64 : ℝ)*m^2*r ≤ (@inner ℝ ℂ _ q (v t)) := by
    rw [he1] at h1
    rw [he2] at h2
    nlinarith only [h1,h1a,h2,h2a]
  rw [cauchyLens_radial_projection,cauchyCurveSpeedDeriv]
  change m/2 ≤ (@inner ℝ ℂ _ q (v t))/‖q‖
  apply (le_div_iff₀ hq).2
  have hh := mul_le_mul_of_nonneg_left hrad (show 0 ≤ m/2 by positivity)
  nlinarith only [H,hh,mul_nonneg (sq_nonneg m) hr'.le]

/-- Differentiation of the physical radius, not of its linear proxy. -/
theorem CauchyLensRayData.radius_hasDerivAt {γ v : ℝ → ℂ} {z d : ℂ} {L r : ℝ}
    (D : CauchyLensRayData γ v z d L) (hr : r ∈ Icc 0 L) (hr' : 0 < r) :
    HasDerivAt (fun t => ‖γ t-z‖) (cauchyCurveSpeedDeriv (γ r-z) (v r)) r ∧
      ‖d‖/2 ≤ cauchyCurveSpeedDeriv (γ r-z) (v r) := by
  refine ⟨cauchyCurveSpeed_hasDerivAt ((D.deriv r hr).sub_const z) (D.radius_ne_zero hr hr'),?_⟩
  rw [← cauchyLens_radial_projection]
  exact D.radial_projection_lower hr hr' hr

theorem CauchyLensRayData.radius_strictMono {γ v : ℝ → ℂ} {z d : ℂ} {L : ℝ}
    (D : CauchyLensRayData γ v z d L) :
    StrictMonoOn (fun r => ‖γ r-z‖) (Icc 0 L) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 L)
    (fun r hr => ((D.deriv r hr).continuousAt.sub continuousAt_const).norm.continuousWithinAt)
  intro r hr
  have hr' : 0 < r := by rw [interior_Icc] at hr; exact hr.1
  obtain ⟨hD,h₀⟩ := D.radius_hasDerivAt (interior_subset hr) hr'
  change 0 < _root_.deriv (fun s => ‖γ s-z‖) r
  rw [hD.deriv]
  exact (div_pos (norm_pos_iff.mpr D.linear_ne_zero) (by norm_num)).trans_le h₀

/-- Unique first exit from the physical radius-ρ circle. The explicit
inequality (7/8)|d|C₁>1 places it strictly before the C-track cutoff. -/
theorem CauchyLensRayData.first_exit {γ v : ℝ → ℂ} {z d : ℂ} {L ρ C₁ : ℝ}
    (D : CauchyLensRayData γ v z d L) (hρ : 0 < ρ)
    (hcut : C₁*ρ ≤ L) (hC : 1 < (7/8 : ℝ)*‖d‖*C₁) :
    ∃ r : ℝ, 0 < r ∧ r < C₁*ρ ∧
      ρ/((9/8 : ℝ)*‖d‖) ≤ r ∧ r ≤ ρ/((7/8 : ℝ)*‖d‖) ∧ ‖γ r-z‖ = ρ ∧
      (∀ t ∈ Icc 0 L, t < r → ‖γ t-z‖ < ρ) ∧
      (∀ t ∈ Icc 0 L, r < t → ρ < ‖γ t-z‖) ∧
      (∀ t ∈ Icc 0 L, ‖γ t-z‖ = ρ → t = r) := by
  let R (t : ℝ) := ‖γ t-z‖
  have hA : 0 < (7/8 : ℝ)*‖d‖ := by positivity [norm_pos_iff.mpr D.linear_ne_zero]
  have hB : 0 < (9/8 : ℝ)*‖d‖ := by positivity [norm_pos_iff.mpr D.linear_ne_zero]
  have hCpos : 0 < C₁ := by
    by_contra! h
    linarith only [hC,mul_nonpos_of_nonneg_of_nonpos hA.le h]
  have hL : 0 ≤ C₁*ρ := (mul_pos hCpos hρ).le
  have hR : ρ < R (C₁*ρ) := by
    have hh := mul_lt_mul_of_pos_right hC hρ
    rw [one_mul,mul_assoc (7/8 * ‖d‖) C₁ ρ] at hh
    exact hh.trans_le (D.radius_bounds ⟨hL,hcut⟩).1
  have hcont : ContinuousOn R (Icc 0 (C₁*ρ)) := fun t ht =>
    ((D.deriv t ⟨ht.1,ht.2.trans hcut⟩).continuousAt.sub continuousAt_const).norm.continuousWithinAt
  have h0 : R 0 = 0 := by simp [R,D.anchor]
  obtain ⟨r,hr,hEq⟩ := intermediate_value_Icc hL hcont
    (show ρ ∈ Icc (R 0) (R (C₁*ρ)) from ⟨h0.le.trans hρ.le,hR.le⟩)
  have hrS : r ∈ Icc 0 L := ⟨hr.1,hr.2.trans hcut⟩
  have hrp : 0 < r := lt_of_le_of_ne hr.1 (fun h => by rw [← h,h0] at hEq; linarith)
  have hrc : r < C₁*ρ := lt_of_le_of_ne hr.2 (fun h => by rw [← h,hEq] at hR; exact (lt_irrefl _ hR))
  have hi := D.radius_bounds hrS
  have he : ‖γ r-z‖ = ρ := hEq
  rw [he] at hi
  refine ⟨r,hrp,hrc,(div_le_iff₀ hB).2 (by linarith only [hi.2]),
    (le_div_iff₀ hA).2 (by linarith only [hi.1]),he,?_,?_,?_⟩
  · intro t ht H
    exact ((D.radius_strictMono ht hrS H).trans_eq he)
  · intro t ht H
    exact (he.symm.trans_lt (D.radius_strictMono hrS ht H))
  · intro t ht H
    exact D.radius_strictMono.injOn ht hrS (H.trans he.symm)

/-- For an actual inverse chart, compose the complex derivative with a
unit ray in real arclength. The closeness hypothesis must hold throughout
the chart window, not just at its origin. -/
theorem cauchyLensRayData_of_chart {Z W : ℂ → ℂ} {z a u : ℂ} {L : ℝ}
    (hL : 0 ≤ L) (ha : a ≠ 0) (hu : ‖u‖ = 1) (hz : Z 0 = z)
    (hZW : ∀ w ∈ closedBall (0 : ℂ) L, HasDerivAt Z (W w) w)
    (hW : ∀ w ∈ closedBall (0 : ℂ) L, ‖W w-a‖ ≤ ‖a‖/8) :
    CauchyLensRayData (fun r : ℝ => Z (u * (r : ℂ)))
      (fun r : ℝ => W (u * (r : ℂ))*u) z (a*u) L := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hp (r : ℝ) (hr : r ∈ Icc 0 L) : u*(r : ℂ) ∈ closedBall (0:ℂ) L := by
    rw [mem_closedBall,dist_zero_right,norm_mul,hu,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hr.1]
    exact hr.2
  refine ⟨hL,mul_ne_zero ha hu0,by simp [hz],?_,?_⟩
  · intro r hr
    have H := ((hasDerivAt_id' r).ofReal_comp).const_mul u
    have H' : HasDerivAt (fun r : ℝ => u * (r : ℂ)) u r := by
      simpa only [Complex.ofReal_one,mul_one] using H
    simpa only [Function.comp_def,smul_eq_mul,mul_comm u] using
      (hZW _ (hp r hr)).scomp r H'
  · intro r hr
    rw [← sub_mul,norm_mul,norm_mul a u,hu,mul_one,mul_one]
    exact hW _ (hp r hr)

private theorem cauchyLensRadial_self {x : ℂ} (hx : x ≠ 0) :
    cauchyArcUnitProjection (cauchyCurveUnitTangent x) x = ‖x‖ := by
  rw [cauchyLens_radial_projection,cauchyCurveSpeedDeriv,real_inner_self_eq_norm_sq,pow_two,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hx)]

/-- Distance from the entire endpoint circle already grows linearly
along the exterior ray, measured from its own exit. -/
theorem CauchyLensRayData.circle_gap {γ v : ℝ → ℂ} {z d : ℂ} {L ρ r t : ℝ}
    (D : CauchyLensRayData γ v z d L) (hρ : 0 < ρ)
    (hr : r ∈ Icc 0 L) (hrp : 0 < r) (ht : t ∈ Icc 0 L) (hrt : r ≤ t)
    (hmeet : ‖γ r-z‖ = ρ) {w : ℂ} (hw : ‖w-z‖ = ρ) :
    (‖d‖/2)*(t-r) ≤ ‖γ t-w‖ := by
  let u := cauchyCurveUnitTangent (γ r-z)
  let P := cauchyArcUnitProjection u
  have hn : γ r-z ≠ 0 := norm_ne_zero_iff.mp (hmeet.trans_ne hρ.ne')
  have hu : ‖u‖ = 1 := cauchyCurveUnitTangent_norm _ hn
  have hcp : P (γ r-z) = ρ := (cauchyLensRadial_self hn).trans hmeet
  have hwP : P (w-z) ≤ ρ := (cauchyArcUnitProjection_le_norm u _ hu).trans_eq hw
  have hF (y : ℝ) (hy : y ∈ Icc 0 L) :
      HasDerivAt (fun s => P (γ s)) (P (v y)) y :=
    P.hasFDerivAt.comp_hasDerivAt y (D.deriv y hy)
  have hm := (convex_Icc 0 L).mul_sub_le_image_sub_of_le_deriv
    (fun s hs => (hF s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hF s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(hF s (interior_subset hs)).deriv]
                    exact D.radial_projection_lower hr hrp (interior_subset hs))
    r hr t ht hrt
  have H : P (γ t-w) = (P (γ t)-P (γ r)) + P (γ r-z) - P (w-z) := by
    simp only [map_sub]
    ring
  exact (by linarith only [hm,H,hcp,hwP] :
      (‖d‖/2)*(t-r) ≤ P (γ t-w)).trans (cauchyArcUnitProjection_le_norm u _ hu)

private theorem cauchyLensCircle_zero_eq {p z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ‖p-z‖ = ρ) (η : ℝ) :
    cauchyCirclePatch z (cauchyCurveUnitTangent (p-z)) ρ η 0 = p := by
  simp only [cauchyCirclePatch,mul_zero,zero_div,cauchyCirclePoint,circleMap_zero,
    Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,cauchyCurveUnitTangent,h,
    Complex.real_smul,Complex.ofReal_inv]
  have h0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  field_simp [h0]
  ring

private theorem cauchyLensCircle_chord {p z : ℂ} {ρ s η : ℝ} (hρ : 0 < ρ)
    (h : ‖p-z‖ = ρ) (hη : η = 1 ∨ η = -1)
    (hs : s ∈ Icc 0 (ρ*(Real.pi/4))) :
    s/2 ≤ ‖cauchyCirclePatch z (cauchyCurveUnitTangent (p-z)) ρ η s-p‖ := by
  have hn : p-z ≠ 0 := norm_ne_zero_iff.mp (h.trans_ne hρ.ne')
  have hu := cauchyCurveUnitTangent_norm _ hn
  have h0 : (0:ℝ) ∈ Icc 0 (ρ*(Real.pi/4)) := ⟨le_rfl,by positivity⟩
  rcases hη with rfl | rfl
  · have H := cauchyCirclePatch_adjoining_touching hu hρ z hs h0
    rw [cauchyLensCircle_zero_eq hρ h] at H
    simpa only [add_zero,one_div,mul_comm,div_eq_mul_inv,one_mul] using H
  · have H := cauchyCirclePatch_adjoining_touching hu hρ z h0 hs
    rw [cauchyLensCircle_zero_eq hρ h,norm_sub_rev] at H
    simpa only [zero_add,one_div,mul_comm,div_eq_mul_inv,one_mul] using H

/-- Operator input at the physical lens/circle attachment: either
adjoining short arc is separated linearly from the exterior lens.
The variable ell may be the actual arclength from the exit. -/
theorem CauchyLensRayData.touching_circle {γ v : ℝ → ℂ} {z d : ℂ} {L ρ r t s η ell : ℝ}
    (D : CauchyLensRayData γ v z d L) (hρ : 0 < ρ) (hr : r ∈ Icc 0 L) (hrp : 0 < r)
    (ht : t ∈ Icc 0 L) (hrt : r ≤ t) (hmeet : ‖γ r-z‖ = ρ) (hη : η = 1 ∨ η = -1)
    (hs : s ∈ Icc 0 (ρ*(Real.pi/4))) (hell : ell ≤ (9/8 : ℝ)*‖d‖*(t-r)) :
    (s+ell)/9 ≤ ‖γ t - cauchyCirclePatch z (cauchyCurveUnitTangent (γ r-z)) ρ η s‖ := by
  let u := cauchyCurveUnitTangent (γ r-z)
  let w := cauchyCirclePatch z u ρ η s
  let gap := ‖γ t-w‖
  have hu : ‖u‖ = 1 := cauchyCurveUnitTangent_norm _ (D.radius_ne_zero hr hrp)
  have hw : ‖w-z‖ = ρ := cauchyCirclePoint_norm_sub_center hu hρ.le z _
  have hD : (‖d‖/2)*(t-r) ≤ gap := D.circle_gap hρ hr hrp ht hrt hmeet hw
  have hA := D.chord_error hr ht
  rw [abs_of_nonneg (sub_nonneg.mpr hrt)] at hA
  have hB := norm_add_le (γ t-γ r-(t-r) • d) ((t-r) • d)
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hrt)] at hB
  have hG : ‖γ t-γ r‖ ≤ (9/8 : ℝ)*‖d‖*(t-r) := by nlinarith only [hA,hB]
  have htD : (9/8 : ℝ)*‖d‖*(t-r) ≤ (9/4 : ℝ)*gap := by nlinarith only [hD]
  have hS : s/2 ≤ ‖w-γ r‖ := cauchyLensCircle_chord hρ hmeet hη hs
  have hT := norm_sub_le (w-γ t) (γ r-γ t)
  rw [sub_sub_sub_cancel_right,norm_sub_rev w (γ t),norm_sub_rev (γ r) (γ t)] at hT
  change _ ≤ gap
  have hg : 0 ≤ gap := norm_nonneg _
  have hh : s/2 ≤ gap + (9/4 : ℝ)*gap :=
    hS.trans (hT.trans (add_le_add (le_refl gap) (hG.trans htD)))
  linarith only [hh,hell,htD,hg]

/-- The actual Airy directions ±2π/3 in the pre-cutoff lens chart. -/
def cauchyAiryLensDirection (upper : Bool) : ℂ :=
  ⟨-1/2, if upper then Real.sqrt 3 / 2 else -Real.sqrt 3 / 2⟩

theorem cauchyAiryLensDirection_arg (upper : Bool) :
    cauchyAiryLensDirection upper =
      circleMap 0 1 (if upper then 2*Real.pi/3 else -(2*Real.pi/3)) := by
  have hangle : 2*Real.pi/3 = Real.pi-Real.pi/3 := by ring
  cases upper <;> apply Complex.ext <;>
    simp [cauchyAiryLensDirection,circleMap_zero_re,circleMap_zero_im,hangle,Real.cos_pi_sub,
      Real.sin_pi_sub,Real.cos_pi_div_three,Real.sin_pi_div_three,neg_div]

theorem cauchyAiryLensDirection_unit (upper : Bool) : ‖cauchyAiryLensDirection upper‖ = 1 := by
  rw [cauchyAiryLensDirection_arg]
  simp

/-- The fixed linear directions have a quantitative angle. This
estimate uses the imaginary component before applying the chart. -/
theorem cauchyAiryLensDirection_separation {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (3/4 : ℝ)*(r+t) ≤ ‖r • cauchyAiryLensDirection true - t • cauchyAiryLensDirection false‖ := by
  have H := Complex.im_le_norm (r • cauchyAiryLensDirection true - t • cauchyAiryLensDirection false)
  have h := (Real.le_sqrt (by norm_num) (by norm_num : (0:ℝ) ≤ 3)).2
    (by norm_num : (3/2 : ℝ)^2 ≤ 3)
  simp only [cauchyAiryLensDirection,ite_true,Bool.false_eq_true,ite_false,Complex.real_smul,
    Complex.sub_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero] at H
  exact (by nlinarith only [mul_le_mul_of_nonneg_right h (add_nonneg hr ht)] :
    (3/4 : ℝ)*(r+t) ≤ r*(Real.sqrt 3/2)-t*(-Real.sqrt 3/2)).trans H

/-- Quantitative separation of actual physical lens rays in the common
inverse-chart window, including their circle intersections. -/
theorem cauchyAiryLensRays_physical_separation {Z W : ℂ → ℂ} {z a : ℂ} {L r t : ℝ}
    (hL : 0 ≤ L) (ha : a ≠ 0) (hz : Z 0 = z)
    (hZW : ∀ w ∈ closedBall (0 : ℂ) L, HasDerivAt Z (W w) w)
    (hW : ∀ w ∈ closedBall (0 : ℂ) L, ‖W w-a‖ ≤ ‖a‖/8)
    (hr : r ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
    (‖a‖/2)*(r+t) ≤
      ‖Z (cauchyAiryLensDirection true * (r : ℂ))-Z (cauchyAiryLensDirection false * (t : ℂ))‖ := by
  let u := cauchyAiryLensDirection true
  let v := cauchyAiryLensDirection false
  let p := Z (u * (r : ℂ))
  let q := Z (v * (t : ℂ))
  have hu : ‖u‖ = 1 := cauchyAiryLensDirection_unit true
  have hv : ‖v‖ = 1 := cauchyAiryLensDirection_unit false
  have Du := cauchyLensRayData_of_chart hL ha hu hz hZW hW
  have Dv := cauchyLensRayData_of_chart hL ha hv hz hZW hW
  have hE := Du.displacement_error hr
  have hF := Dv.displacement_error ht
  change ‖p-z-r • (a*u)‖ ≤ (‖a*u‖/8)*r at hE
  change ‖q-z-t • (a*v)‖ ≤ (‖a*v‖/8)*t at hF
  rw [norm_mul,hu,mul_one] at hE
  rw [norm_mul,hv,mul_one] at hF
  have hLin : (3/4 : ℝ)*‖a‖*(r+t) ≤ ‖r • (a*u)-t • (a*v)‖ := by
    have H : r • (a*u)-t • (a*v) = a*(r • u-t • v) := by
      simp only [Complex.real_smul]
      ring
    rw [H,norm_mul]
    simpa only [mul_assoc,mul_comm (3/4 : ℝ) ‖a‖] using mul_le_mul_of_nonneg_left
      (cauchyAiryLensDirection_separation hr.1 ht.1) (norm_nonneg a)
  have hT := norm_sub_le (p-z-r • (a*u)) (q-z-t • (a*v))
  have hEq : (p-z-r • (a*u))-(q-z-t • (a*v)) = (p-q)-(r • (a*u)-t • (a*v)) := by abel
  rw [hEq] at hT
  have hQ := norm_sub_le (p-q) ((p-q)-(r • (a*u)-t • (a*v)))
  rw [sub_sub_cancel] at hQ
  change (‖a‖/2)*(r+t) ≤ ‖p-q‖
  nlinarith only [hE,hF,hLin,hQ,hT,mul_nonneg (norm_nonneg a) hr.1,
     mul_nonneg (norm_nonneg a) ht.1]

/-- If a common complex derivative has derivative bounded by M, the
radius condition ML≤|a|/8 yields the explicit derivative-window
certificate used in the preceding theorems. -/
theorem cauchyLensChart_close_of_acceleration {W U : ℂ → ℂ} {a : ℂ} {L M : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (h0 : W 0 = a)
    (hD : ∀ w ∈ closedBall (0 : ℂ) L, HasDerivAt W (U w) w)
    (hU : ∀ w ∈ closedBall (0 : ℂ) L, ‖U w‖ ≤ M)
    (hML : M*L ≤ ‖a‖/8) :
    ∀ w ∈ closedBall (0 : ℂ) L, ‖W w-a‖ ≤ ‖a‖/8 := by
  intro w hw
  have h := (convex_closedBall (0:ℂ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hD s hs).hasDerivWithinAt) hU (mem_closedBall_self hL) hw
  rw [h0,sub_zero] at h
  rw [mem_closedBall,dist_zero_right] at hw
  exact h.trans ((mul_le_mul_of_nonneg_left hw hM).trans hML)

/-- Uniform angle at the exit, in normalized tangent coordinates: the
circle tangent's radial component is zero, while the lens unit tangent
has radial component at least 4/9. -/
theorem CauchyLensRayData.transverse_at_exit {γ v : ℝ → ℂ} {z d : ℂ} {L r : ℝ}
    (D : CauchyLensRayData γ v z d L) (hr : r ∈ Icc 0 L) (hrp : 0 < r)
    (ρ η : ℝ) :
    let u := cauchyCurveUnitTangent (γ r-z)
    cauchyArcUnitProjection u (cauchyCirclePatchVel u ρ η 0) = 0 ∧
      (4/9 : ℝ) ≤ cauchyArcUnitProjection u (cauchyCurveUnitTangent (v r)) := by
  let u := cauchyCurveUnitTangent (γ r-z)
  let P := cauchyArcUnitProjection u
  have hu : ‖u‖ = 1 := cauchyCurveUnitTangent_norm _ (D.radius_ne_zero hr hrp)
  constructor
  · have hvel : cauchyCirclePatchVel u ρ η 0 = u*((η : ℂ)*Complex.I) := by
      simp only [cauchyCirclePatchVel,mul_zero,zero_div,circleMap_zero,
        Complex.ofReal_zero,zero_mul,Complex.exp_zero,Complex.ofReal_one,mul_one]
    rw [hvel]
    change (((starRingEnd ℂ) u)*(u*((η : ℂ)*Complex.I))).re = 0
    rw [← mul_assoc,Complex.conj_mul',hu,pow_two,Complex.ofReal_one,one_mul,one_mul,Complex.mul_re]
    simp
  · have hm := norm_pos_iff.mpr D.linear_ne_zero
    have hV : 0 < ‖v r‖ := (mul_pos (by norm_num : (0:ℝ) < 7/8) hm).trans_le (D.speed_bounds hr).1
    have hP := D.radial_projection_lower hr hrp hr
    change (4/9 : ℝ) ≤ P (cauchyCurveUnitTangent (v r))
    rw [cauchyCurveUnitTangent,map_smul,smul_eq_mul,← div_eq_inv_mul]
    apply (le_div_iff₀ hV).2
    exact (by linarith only [(D.speed_bounds hr).2] : (4/9 : ℝ)*‖v r‖ ≤ ‖d‖/2).trans hP

/-- If the short lens segment has already been certified as a regular
C² chart curve, the touching estimate is in true arclength on both
sides. The existing reparametrization supplies that coordinate. -/
theorem CauchyLensRayData.touching_circle_arclength {γ v acc : ℝ → ℂ} {z d : ℂ}
    {L ρ r t s η m M lo hi ell : ℝ}
    (D : CauchyLensRayData γ v z d L) (hρ : 0 < ρ) (hr : r ∈ Icc 0 L) (hrp : 0 < r)
    (ht : t ∈ Icc 0 L) (hmeet : ‖γ r-z‖ = ρ) (hη : η = 1 ∨ η = -1)
    (hs : s ∈ Icc 0 (ρ*(Real.pi/4)))
    (Reg : CauchyRegularCurveData γ v acc lo r t hi m M ((9/8 : ℝ)*‖d‖))
    (hell : ell ∈ Icc 0 (cauchyCurveArclength v r t)) :
    (s+ell)/9 ≤ ‖cauchyCurveArclengthParam γ v r lo hi ell-
      cauchyCirclePatch z (cauchyCurveUnitTangent (γ r-z)) ρ η s‖ := by
  let y := cauchyCurveArclengthInv v r lo hi ell
  have hy : y ∈ Icc r t := Reg.inverse_mem hell
  have hyL : y ∈ Icc 0 L := ⟨hr.1.trans hy.1,hy.2.trans ht.2⟩
  have Ry : CauchyRegularCurveData γ v acc lo r y hi m M ((9/8 : ℝ)*‖d‖) :=
    ⟨Reg.left_open,hy.1,hy.2.trans_lt Reg.right_open,Reg.curve_deriv,Reg.velocity_deriv,Reg.regular,
      Reg.speed_pos,
      fun u hu => Reg.speed_lower u ⟨hu.1,hu.2.trans hy.2⟩,
      fun u hu => Reg.speed_upper u ⟨hu.1,hu.2.trans hy.2⟩,
      fun u hu => Reg.acceleration_upper u ⟨hu.1,hu.2.trans hy.2⟩⟩
  have hlen : ell ≤ (9/8 : ℝ)*‖d‖*(y-r) := by
    rw [← Reg.arclength_inverse hell]
    exact Ry.length_bounds.2
  exact D.touching_circle hρ hr hrp hyL hy.1 hmeet hη hs hlen

/-- The non-adjoining portions of the same circle are separated within
the whole local exterior ray window by a fixed fraction of the radius. -/
theorem CauchyLensRayData.distant_circle {γ v : ℝ → ℂ} {z d : ℂ} {L ρ r t θ : ℝ}
    (D : CauchyLensRayData γ v z d L) (hρ : 0 < ρ) (hr : r ∈ Icc 0 L) (hrp : 0 < r)
    (ht : t ∈ Icc 0 L) (hrt : r ≤ t) (hmeet : ‖γ r-z‖ = ρ)
    (hθ₁ : Real.pi/4 ≤ |θ|) (hθ₂ : |θ| ≤ Real.pi) :
    ρ/8 ≤ ‖γ t - cauchyCirclePoint z (cauchyCurveUnitTangent (γ r-z)) ρ θ‖ := by
  let u := cauchyCurveUnitTangent (γ r-z)
  let w := cauchyCirclePoint z u ρ θ
  let gap := ‖γ t-w‖
  have hu : ‖u‖ = 1 := cauchyCurveUnitTangent_norm _ (D.radius_ne_zero hr hrp)
  have hw : ‖w-z‖ = ρ := cauchyCirclePoint_norm_sub_center hu hρ.le z _
  have hD : (‖d‖/2)*(t-r) ≤ gap := D.circle_gap hρ hr hrp ht hrt hmeet hw
  have hA := D.chord_error hr ht
  rw [abs_of_nonneg (sub_nonneg.mpr hrt)] at hA
  have hB := norm_add_le (γ t-γ r-(t-r) • d) ((t-r) • d)
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hrt)] at hB
  have hG : ‖γ t-γ r‖ ≤ (9/4 : ℝ)*gap := by nlinarith only [hA,hB,hD]
  have hP : cauchyCirclePoint z u ρ 0 = γ r := by
    simpa only [cauchyCirclePatch,mul_zero,zero_div] using cauchyLensCircle_zero_eq hρ hmeet 1
  have hS : ρ/2 ≤ ‖w-γ r‖ := by
    have H := cauchyCirclePoint_nonneighbor_gap hu hρ.le z (θ := θ) (φ := 0)
      (by rwa [sub_zero]) (by rw [sub_zero]; linarith only [hθ₂,Real.pi_pos])
    rwa [hP] at H
  have hT := norm_sub_le (w-γ t) (γ r-γ t)
  rw [sub_sub_sub_cancel_right,norm_sub_rev w (γ t),norm_sub_rev (γ r) (γ t)] at hT
  change _ ≤ gap
  have hg : 0 ≤ gap := norm_nonneg _
  have hh : ρ/2 ≤ gap + (9/4 : ℝ)*gap :=
    hS.trans (hT.trans (add_le_add (le_refl gap) hG))
  linarith only [hh,hg]

/-- At one endpoint, the two real physical Airy images meet the circle
before the transition starts, and their attachment points are uniformly
separated at the circle scale. -/
theorem cauchyAiryLensRays_circle_exits {Z W : ℂ → ℂ} {z a : ℂ} {L ρ C₁ : ℝ}
    (hL : 0 ≤ L) (ha : a ≠ 0) (hz : Z 0 = z)
    (hZW : ∀ w ∈ closedBall (0 : ℂ) L, HasDerivAt Z (W w) w)
    (hW : ∀ w ∈ closedBall (0 : ℂ) L, ‖W w-a‖ ≤ ‖a‖/8)
    (hρ : 0 < ρ) (hcut : C₁*ρ ≤ L) (hC : 1 < (7/8 : ℝ)*‖a‖*C₁) :
    ∃ r : Bool → ℝ,
      (∀ j, 0 < r j ∧ r j < C₁*ρ ∧ ρ/((9/8 : ℝ)*‖a‖) ≤ r j ∧
        ‖Z (cauchyAiryLensDirection j * (r j : ℂ))-z‖ = ρ ∧
        (∀ t ∈ Icc 0 L, ‖Z (cauchyAiryLensDirection j * (t : ℂ))-z‖ = ρ → t = r j)) ∧
      ρ/2 ≤ ‖Z (cauchyAiryLensDirection true * (r true : ℂ))-
        Z (cauchyAiryLensDirection false * (r false : ℂ))‖ := by
  have H (j : Bool) : ∃ r : ℝ, 0 < r ∧ r < C₁*ρ ∧ ρ/((9/8 : ℝ)*‖a‖) ≤ r ∧
        ‖Z (cauchyAiryLensDirection j*(r : ℂ))-z‖ = ρ ∧
        (∀ t ∈ Icc 0 L, ‖Z (cauchyAiryLensDirection j*(t : ℂ))-z‖ = ρ → t = r) := by
    have hu := cauchyAiryLensDirection_unit j
    have Dj := cauchyLensRayData_of_chart hL ha hu hz hZW hW
    have hCj : 1 < (7/8 : ℝ)*‖a*cauchyAiryLensDirection j‖*C₁ := by
      simpa only [norm_mul,hu,mul_one] using hC
    obtain ⟨r,hp,hhi,hlo,_,hM,_,_,hU⟩ := Dj.first_exit hρ hcut hCj
    exact ⟨r,hp,hhi,by simpa only [norm_mul,hu,mul_one] using hlo,hM,hU⟩
  choose r hr using H
  refine ⟨r,hr,?_⟩
  have hrL (j : Bool) : r j ∈ Icc 0 L := ⟨(hr j).1.le,(hr j).2.1.le.trans hcut⟩
  have h := cauchyAiryLensRays_physical_separation hL ha hz hZW hW (hrL true) (hrL false)
  have hm := norm_pos_iff.mpr ha
  have hB : 0 < (9/8 : ℝ)*‖a‖ := by positivity
  have h₁ := (div_le_iff₀ hB).1 (hr true).2.2.1
  have h₂ := (div_le_iff₀ hB).1 (hr false).2.2.1
  exact (by nlinarith only [h₁,h₂,hρ] : ρ/2 ≤ (‖a‖/2)*(r true+r false)).trans h

end Nuttall.DeficitI
