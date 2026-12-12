import Nuttall.DeficitICauchyCircleRayBlock
import Nuttall.DeficitICauchyArclengthParam

/-!
# Physical intersections of the phase graph with the endpoint circles

This is geometry of the phase cut before its jump cancels. In §9 of the
manuscript the *remaining* contour consists of circles, exterior lens
edges and rays; the middle phase graph is not an extra D8 block there.
The graph below is conditional on a bounded, nonnegative horizontal
derivative in coordinates pointing inward from a tip. It does not impose
an unjustified slope at most 1/2 on the actual phase, nor does it
certify the different lens/circle joins.
-/

noncomputable section

open Set MeasureTheory

namespace Nuttall.DeficitI

/-- At the upper tip the inward vertical direction is -1, at the lower
tip it is +1. The horizontal displacement is measured from the tip. -/
def cauchyPhaseTipPoint (z : ℂ) (e : ℝ) (x : ℝ → ℝ) (r : ℝ) : ℂ :=
  z + ⟨x r,e*r⟩

def cauchyPhaseTipVel (e : ℝ) (v : ℝ → ℝ) (r : ℝ) : ℂ :=
  ⟨v r,e⟩

/-- Local monotone-inward graph data with any bounded slope, not just
a nearly vertical graph. The phase construction must supply these data. -/
structure CauchyPhaseTipGraphData (x v : ℝ → ℝ) (L B : ℝ) : Prop where
  length_nonneg : 0 ≤ L
  bound_nonneg : 0 ≤ B
  anchor : x 0 = 0
  deriv : ∀ r ∈ Icc 0 L, HasDerivAt x (v r) r
  slope : ∀ r ∈ Icc 0 L, 0 ≤ v r ∧ v r ≤ B

private theorem cauchyPhase_abs_sign {e : ℝ} (he : e = 1 ∨ e = -1) : |e| = 1 := by
  rcases he with rfl | rfl <;> simp

private theorem cauchyPhase_sq_sign {e : ℝ} (he : e = 1 ∨ e = -1) : e^2 = 1 := by
  rcases he with rfl | rfl <;> norm_num

theorem cauchyPhaseTipPoint_hasDerivAt {x v : ℝ → ℝ} {r : ℝ}
    (h : HasDerivAt x (v r) r) (z : ℂ) (e : ℝ) :
    HasDerivAt (cauchyPhaseTipPoint z e x) (cauchyPhaseTipVel e v r) r := by
  have H := h.ofReal_comp.add
    ((((hasDerivAt_id' r).const_mul e).ofReal_comp).mul_const Complex.I)
  have he (t : ℝ) : ((x t : ℝ) : ℂ) + ((e*t : ℝ) : ℂ)*Complex.I = ⟨x t,e*t⟩ := by
    apply Complex.ext <;> simp
  have hv : ((v r : ℝ) : ℂ) + ((e*1 : ℝ) : ℂ)*Complex.I = cauchyPhaseTipVel e v r := by
    apply Complex.ext <;> simp [cauchyPhaseTipVel]
  unfold cauchyPhaseTipPoint
  simpa only [Pi.add_apply,he,hv] using H.const_add z

theorem CauchyPhaseTipGraphData.monotoneOn {x v : ℝ → ℝ} {L B : ℝ}
    (D : CauchyPhaseTipGraphData x v L B) : MonotoneOn x (Icc 0 L) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 L)
    (fun r hr => (D.deriv r hr).continuousAt.continuousWithinAt)
    (fun r hr => (D.deriv r (interior_subset hr)).differentiableAt.differentiableWithinAt)
  intro r hr
  have h := interior_subset hr
  rw [(D.deriv r h).deriv]
  exact (D.slope r h).1

theorem CauchyPhaseTipGraphData.horizontal_nonneg {x v : ℝ → ℝ} {L B r : ℝ}
    (D : CauchyPhaseTipGraphData x v L B) (hr : r ∈ Icc 0 L) : 0 ≤ x r := by
  rw [← D.anchor]
  exact D.monotoneOn ⟨le_rfl,D.length_nonneg⟩ hr hr.1

theorem CauchyPhaseTipGraphData.horizontal_chord {x v : ℝ → ℝ} {L B r t : ℝ}
    (D : CauchyPhaseTipGraphData x v L B) (hr : r ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
    |x t-x r| ≤ B * |t-r| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0:ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (D.deriv r hr).hasDerivWithinAt)
      (fun r hr => by rw [Real.norm_eq_abs,abs_of_nonneg (D.slope r hr).1]; exact (D.slope r hr).2)
      hr ht

theorem cauchyPhaseTip_graphSpeed {v : ℝ → ℝ} {r B e : ℝ}
    (he : e = 1 ∨ e = -1) (hv : 0 ≤ v r ∧ v r ≤ B) :
    1 ≤ ‖cauchyPhaseTipVel e v r‖ ∧ ‖cauchyPhaseTipVel e v r‖ ≤ 1+B := by
  constructor
  · have H := Complex.abs_im_le_norm (cauchyPhaseTipVel e v r)
    simpa only [cauchyPhaseTipVel,cauchyPhase_abs_sign he] using H
  · exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
      change |v r|+|e| ≤ 1+B
      rw [abs_of_nonneg hv.1,cauchyPhase_abs_sign he]
      linarith only [hv.2])

theorem CauchyPhaseTipGraphData.point_chord {x v : ℝ → ℝ} {L B e r t : ℝ}
    (D : CauchyPhaseTipGraphData x v L B) (he : e = 1 ∨ e = -1) (z : ℂ)
    (hr : r ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
    |t-r| ≤ ‖cauchyPhaseTipPoint z e x t-cauchyPhaseTipPoint z e x r‖ ∧
    ‖cauchyPhaseTipPoint z e x t-cauchyPhaseTipPoint z e x r‖ ≤ (1+B)*|t-r| := by
  have him : (cauchyPhaseTipPoint z e x t-cauchyPhaseTipPoint z e x r).im = e*(t-r) := by
    simp only [cauchyPhaseTipPoint,Complex.sub_im,Complex.add_im]
    ring
  have hre : (cauchyPhaseTipPoint z e x t-cauchyPhaseTipPoint z e x r).re = x t-x r := by
    simp only [cauchyPhaseTipPoint,Complex.sub_re,Complex.add_re]
    ring
  constructor
  · have H := Complex.abs_im_le_norm (cauchyPhaseTipPoint z e x t-cauchyPhaseTipPoint z e x r)
    rwa [him,abs_mul,cauchyPhase_abs_sign he,one_mul] at H
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [him,hre,abs_mul,cauchyPhase_abs_sign he,one_mul,add_mul,one_mul]
    linarith only [D.horizontal_chord hr ht]

theorem cauchyPhaseTip_horizontal_anchor {x : ℝ → ℝ} (hx : x 0 = 0) (z : ℂ) (e : ℝ) :
    cauchyPhaseTipPoint z e x 0 = z := by
  apply Complex.ext <;> simp [cauchyPhaseTipPoint,hx]

theorem cauchyPhaseTip_radius_sq (z : ℂ) {e : ℝ} (he : e = 1 ∨ e = -1)
    (x : ℝ → ℝ) (r : ℝ) :
    ‖cauchyPhaseTipPoint z e x r-z‖^2 = x r ^ 2+r^2 := by
  simp only [cauchyPhaseTipPoint,add_sub_cancel_left,Complex.sq_norm,Complex.normSq_apply]
  calc
    _ = x r ^ 2+e^2*r^2 := by ring
    _ = _ := by rw [cauchyPhase_sq_sign he,one_mul]

/-- At nonnegative heights the radial distance is strictly increasing:
the vertical coordinate is strictly increasing in modulus and the
nonnegative horizontal coordinate cannot decrease. -/
theorem CauchyPhaseTipGraphData.radius_strictMono {x v : ℝ → ℝ} {L B e : ℝ}
    (D : CauchyPhaseTipGraphData x v L B) (he : e = 1 ∨ e = -1) (z : ℂ) :
    StrictMonoOn (fun r => ‖cauchyPhaseTipPoint z e x r-z‖) (Icc 0 L) := by
  intro r hr t ht hrt
  apply lt_of_not_ge
  intro hh
  have H := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [cauchyPhaseTip_radius_sq z he,cauchyPhaseTip_radius_sq z he] at H
  have hx := pow_le_pow_left₀ (D.horizontal_nonneg hr) (D.monotoneOn hr ht hrt.le) 2
  have hr' : 0 ≤ r := hr.1
  have hs : r^2 < t^2 := by nlinarith only [hrt,hr',mul_pos (sub_pos.mpr hrt) (by linarith : 0 < t+r)]
  linarith only [H,hx,hs]

/-- One, and only one, intersection with the radius-ρ circle. Its
height from the tip is between ρ/(1+B) and ρ. -/
theorem CauchyPhaseTipGraphData.circle_intersection {x v : ℝ → ℝ} {L B e ρ : ℝ}
    (D : CauchyPhaseTipGraphData x v L B) (he : e = 1 ∨ e = -1) (z : ℂ)
    (hρ : 0 < ρ) (hL : ρ ≤ L) :
    ∃ r : ℝ, r ∈ Icc 0 L ∧ ρ/(1+B) ≤ r ∧ r ≤ ρ ∧
      ‖cauchyPhaseTipPoint z e x r-z‖ = ρ ∧
      ∀ t ∈ Icc 0 L, ‖cauchyPhaseTipPoint z e x t-z‖ = ρ → t = r := by
  let R (t : ℝ) := ‖cauchyPhaseTipPoint z e x t-z‖
  have h0 : R 0 = 0 := by simp [R,cauchyPhaseTip_horizontal_anchor D.anchor]
  have hC : ContinuousOn R (Icc 0 L) := fun r hr =>
    ((cauchyPhaseTipPoint_hasDerivAt (D.deriv r hr) z e).continuousAt.sub continuousAt_const).norm.continuousWithinAt
  have hR : ρ ≤ R L := by
    have H := (D.point_chord he z ⟨le_rfl,D.length_nonneg⟩ ⟨D.length_nonneg,le_rfl⟩).1
    rw [cauchyPhaseTip_horizontal_anchor D.anchor,sub_zero,abs_of_nonneg D.length_nonneg] at H
    exact hL.trans H
  obtain ⟨r,hr,hEq⟩ := intermediate_value_Icc D.length_nonneg hC
    (show ρ ∈ Icc (R 0) (R L) from ⟨h0.le.trans hρ.le,hR⟩)
  have H := D.point_chord he z ⟨le_rfl,D.length_nonneg⟩ hr
  rw [cauchyPhaseTip_horizontal_anchor D.anchor,sub_zero,abs_of_nonneg hr.1] at H
  change ‖cauchyPhaseTipPoint z e x r-z‖ = ρ at hEq
  rw [hEq] at H
  have hV : 0 < 1+B := by linarith only [D.bound_nonneg]
  exact ⟨r,hr,(div_le_iff₀ hV).2 (by linarith only [H.2]),H.1,hEq,
    fun t ht hT => (D.radius_strictMono he z).injOn ht hr (hT.trans hEq.symm)⟩

/-- Unit radius at the actual graph/circle intersection, expressed in
the original complex plane without choosing an argument. -/
def cauchyPhaseTipRadial (z : ℂ) (e : ℝ) (x : ℝ → ℝ) (ρ r : ℝ) : ℂ :=
  (ρ⁻¹ : ℝ) • (cauchyPhaseTipPoint z e x r-z)

theorem cauchyPhaseTipRadial_unit {z : ℂ} {e ρ r : ℝ} {x : ℝ → ℝ} (hρ : 0 < ρ)
    (hr : ‖cauchyPhaseTipPoint z e x r-z‖ = ρ) :
    ‖cauchyPhaseTipRadial z e x ρ r‖ = 1 := by
  rw [cauchyPhaseTipRadial,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ),hr,inv_mul_cancel₀ hρ.ne']

theorem cauchyPhaseTipRadial_patch_zero {z : ℂ} {e ρ r : ℝ} {x : ℝ → ℝ} (hρ : 0 < ρ)
    (η : ℝ) :
    cauchyCirclePatch z (cauchyPhaseTipRadial z e x ρ r) ρ η 0 =
      cauchyPhaseTipPoint z e x r := by
  simp only [cauchyCirclePatch,mul_zero,zero_div,cauchyCirclePoint,circleMap_zero,
    Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,cauchyPhaseTipRadial,
    Complex.real_smul,Complex.ofReal_inv]
  have h0 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  field_simp [h0]
  ring

private theorem cauchyPhase_projection_apply (u w : ℂ) :
    cauchyArcUnitProjection u w = u.re*w.re+u.im*w.im := by
  change (((starRingEnd ℂ) u)*w).re = _
  rw [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

/-- The two circle tangents have zero radial projection, while every
inward graph velocity in the controlled window has projection at least
r/ρ. After normalizing its speed this is at least (1+B)⁻² at the join. -/
theorem CauchyPhaseTipGraphData.transverse {x v : ℝ → ℝ} {L B e ρ r t : ℝ}
    (D : CauchyPhaseTipGraphData x v L B) (he : e = 1 ∨ e = -1)
    (z : ℂ) (hρ : 0 < ρ) (hr : r ∈ Icc 0 L) (ht : t ∈ Icc 0 L)
    (hmeet : ‖cauchyPhaseTipPoint z e x r-z‖ = ρ) (η : ℝ) :
    let u := cauchyPhaseTipRadial z e x ρ r
    ‖u‖ = 1 ∧ cauchyArcUnitProjection u (cauchyCirclePatchVel u ρ η 0) = 0 ∧
    r/ρ ≤ cauchyArcUnitProjection u (cauchyPhaseTipVel e v t) := by
  let u := cauchyPhaseTipRadial z e x ρ r
  refine ⟨cauchyPhaseTipRadial_unit hρ hmeet,?_,?_⟩
  · simp only [cauchyCirclePatchVel,mul_zero,zero_div,circleMap_zero,Complex.ofReal_one,
      Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,cauchyPhase_projection_apply,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
  · simp only [cauchyPhase_projection_apply,cauchyPhaseTipRadial,cauchyPhaseTipPoint,add_sub_cancel_left,
      Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      cauchyPhaseTipVel,zero_mul,sub_zero,add_zero]
    have hpos : 0 ≤ ρ⁻¹*x r*v t := by positivity [D.horizontal_nonneg hr,(D.slope t ht).1]
    have hE : ρ⁻¹*(e*r)*e = r/ρ := by
      calc
        _ = ρ⁻¹*r*(e^2) := by ring
        _ = _ := by rw [cauchyPhase_sq_sign he,mul_one,div_eq_mul_inv,mul_comm]
    linarith only [hpos,hE]

/-- For every point of the circle, the outward graph has a positive
radial separation measured from the contact. No lower bound is claimed
for the portion of the graph inside the disk. -/
theorem CauchyPhaseTipGraphData.radial_separation {x v : ℝ → ℝ} {L B e ρ r t : ℝ}
    (D : CauchyPhaseTipGraphData x v L B) (he : e = 1 ∨ e = -1)
    (z : ℂ) (hρ : 0 < ρ) (hr : r ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (hrt : r ≤ t)
    (hmeet : ‖cauchyPhaseTipPoint z e x r-z‖ = ρ) {w : ℂ} (hw : ‖w-z‖ = ρ) :
    (r/ρ)*(t-r) ≤ ‖cauchyPhaseTipPoint z e x t-w‖ := by
  let p := cauchyPhaseTipPoint z e x r
  let q := cauchyPhaseTipPoint z e x t
  let u := cauchyPhaseTipRadial z e x ρ r
  let P := cauchyArcUnitProjection u
  have hu : ‖u‖ = 1 := cauchyPhaseTipRadial_unit hρ hmeet
  have hcp : P (p-z) = ρ := by
    change cauchyArcUnitProjection u (p-z) = ρ
    rw [cauchyPhase_projection_apply]
    have H : ((ρ⁻¹ : ℝ) • (p-z)).re = ρ⁻¹*(p-z).re ∧
        ((ρ⁻¹ : ℝ) • (p-z)).im = ρ⁻¹*(p-z).im := by
      simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,add_zero,and_self]
    change ((ρ⁻¹ : ℝ) • (p-z)).re*(p-z).re+
      ((ρ⁻¹ : ℝ) • (p-z)).im*(p-z).im = ρ
    rw [H.1,H.2,show ρ⁻¹*(p-z).re*(p-z).re+
      ρ⁻¹*(p-z).im*(p-z).im = ρ⁻¹*Complex.normSq (p-z) by rw [Complex.normSq_apply]; ring,
      Complex.normSq_eq_norm_sq,show ‖p-z‖ = ρ from hmeet,pow_two,← mul_assoc,inv_mul_cancel₀ hρ.ne',one_mul]
  have hwP : P (w-z) ≤ ρ := (cauchyArcUnitProjection_le_norm u _ hu).trans_eq hw
  have hmov : (r/ρ)*(t-r) ≤ P (q-p) := by
    change (r/ρ)*(t-r) ≤ cauchyArcUnitProjection u (q-p)
    rw [cauchyPhase_projection_apply]
    have hure : u.re = ρ⁻¹*x r := by
      simp only [u,cauchyPhaseTipRadial,cauchyPhaseTipPoint,add_sub_cancel_left,
        Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have huim : u.im = ρ⁻¹*(e*r) := by
      simp only [u,cauchyPhaseTipRadial,cauchyPhaseTipPoint,add_sub_cancel_left,
        Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    have hqre : (q-p).re = x t-x r := by
      simp only [q,p,cauchyPhaseTipPoint,Complex.sub_re,Complex.add_re]; ring
    have hqim : (q-p).im = e*(t-r) := by
      simp only [q,p,cauchyPhaseTipPoint,Complex.sub_im,Complex.add_im]; ring
    rw [hure,huim,hqre,hqim]
    have hx : 0 ≤ ρ⁻¹*x r*(x t-x r) :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hρ.le) (D.horizontal_nonneg hr))
        (sub_nonneg.mpr (D.monotoneOn hr ht hrt))
    have hE : ρ⁻¹*(e*r)*(e*(t-r)) = (r/ρ)*(t-r) := by
      calc
        _ = (r/ρ)*(t-r)*e^2 := by rw [div_eq_mul_inv]; ring
        _ = _ := by rw [cauchyPhase_sq_sign he,mul_one]
    rw [hE]
    linarith only [hx]
  have hP : P (q-w) = P (q-p) + P (p-z) - P (w-z) := by
    simp only [map_sub]
    ring
  exact (by linarith only [hmov,hP,hcp,hwP] :
      (r/ρ)*(t-r) ≤ P (q-w)).trans
    (cauchyArcUnitProjection_le_norm u _ hu)

/-- Rewrite radial separation with a q-independent lower bound depending
only on the local slope bound. -/
theorem CauchyPhaseTipGraphData.circle_gap {x v : ℝ → ℝ} {L B e ρ r t : ℝ}
    (D : CauchyPhaseTipGraphData x v L B) (he : e = 1 ∨ e = -1)
    (z : ℂ) (hρ : 0 < ρ) (hr : r ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (hrt : r ≤ t)
    (hmeet : ‖cauchyPhaseTipPoint z e x r-z‖ = ρ) {w : ℂ} (hw : ‖w-z‖ = ρ) :
    t-r ≤ (1+B)*‖cauchyPhaseTipPoint z e x t-w‖ := by
  have hV : 0 < 1+B := by linarith only [D.bound_nonneg]
  have hgraph := (D.point_chord he z ⟨le_rfl,D.length_nonneg⟩ hr).2
  rw [cauchyPhaseTip_horizontal_anchor D.anchor,sub_zero,abs_of_nonneg hr.1,hmeet] at hgraph
  have hU : 1 ≤ (1+B)*(r/ρ) := by
    rw [← mul_div_assoc]
    exact (one_le_div hρ).2 hgraph
  have h := D.radial_separation he z hρ hr ht hrt hmeet hw
  calc
    _ ≤ ((1+B)*(r/ρ))*(t-r) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hU (sub_nonneg.mpr hrt)
    _ = (1+B)*((r/ρ)*(t-r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hV.le

private theorem cauchyPhaseTip_circle_chord_from_contact {x : ℝ → ℝ} {e ρ r s η : ℝ} (z : ℂ)
    (hρ : 0 < ρ) (hη : η = 1 ∨ η = -1)
    (hmeet : ‖cauchyPhaseTipPoint z e x r-z‖ = ρ)
    (hs : s ∈ Icc 0 (ρ*(Real.pi/4))) :
    s/2 ≤ ‖cauchyCirclePatch z (cauchyPhaseTipRadial z e x ρ r) ρ η s-
      cauchyPhaseTipPoint z e x r‖ := by
  let u := cauchyPhaseTipRadial z e x ρ r
  have hu : ‖u‖ = 1 := cauchyPhaseTipRadial_unit hρ hmeet
  have h0 : (0:ℝ) ∈ Icc 0 (ρ*(Real.pi/4)) := ⟨le_rfl,by positivity⟩
  rcases hη with rfl | rfl
  · have H := cauchyCirclePatch_adjoining_touching hu hρ z hs h0
    rw [cauchyPhaseTipRadial_patch_zero hρ] at H
    simpa only [add_zero,one_div,mul_comm,div_eq_mul_inv,one_mul] using H
  · have H := cauchyCirclePatch_adjoining_touching hu hρ z h0 hs
    rw [cauchyPhaseTipRadial_patch_zero hρ,norm_sub_rev] at H
    simpa only [zero_add,one_div,mul_comm,div_eq_mul_inv,one_mul] using H

/-- Touching separation for either short adjoining circle arc, with
`ell` any graph length bounded by the speed times the parameter change.
In particular it applies to the actual arclength of the graph. -/
theorem CauchyPhaseTipGraphData.touching_circle {x v : ℝ → ℝ}
    {L B e ρ r t s η ell : ℝ}
    (D : CauchyPhaseTipGraphData x v L B) (he : e = 1 ∨ e = -1)
    (z : ℂ) (hρ : 0 < ρ) (hr : r ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (hrt : r ≤ t)
    (hmeet : ‖cauchyPhaseTipPoint z e x r-z‖ = ρ) (hη : η = 1 ∨ η = -1)
    (hs : s ∈ Icc 0 (ρ*(Real.pi/4))) (hell : ell ≤ (1+B)*(t-r)) :
    (s+ell)/(2+3*(1+B)^2) ≤
      ‖cauchyPhaseTipPoint z e x t-
        cauchyCirclePatch z (cauchyPhaseTipRadial z e x ρ r) ρ η s‖ := by
  let u := cauchyPhaseTipRadial z e x ρ r
  let p := cauchyPhaseTipPoint z e x r
  let q := cauchyPhaseTipPoint z e x t
  let w := cauchyCirclePatch z u ρ η s
  let d := ‖q-w‖
  let V := 1+B
  have hV : 0 < V := by dsimp [V]; linarith only [D.bound_nonneg]
  have hw : ‖w-z‖ = ρ := cauchyCirclePoint_norm_sub_center (cauchyPhaseTipRadial_unit hρ hmeet) hρ.le z _
  have hD : t-r ≤ V*d := D.circle_gap he z hρ hr ht hrt hmeet hw
  have hG : ‖q-p‖ ≤ V*(t-r) := by
    simpa only [q,p,V,abs_of_nonneg (sub_nonneg.mpr hrt)] using (D.point_chord he z hr ht).2
  have hQ : V*(t-r) ≤ V^2*d := by
    simpa only [pow_two,mul_assoc] using mul_le_mul_of_nonneg_left hD hV.le
  have hS : s/2 ≤ ‖w-p‖ := cauchyPhaseTip_circle_chord_from_contact z hρ hη hmeet hs
  have htri := norm_sub_le (w-q) (p-q)
  rw [sub_sub_sub_cancel_right,norm_sub_rev w q,norm_sub_rev p q] at htri
  change (s+ell)/(2+3*V^2) ≤ d
  apply (div_le_iff₀ (by positivity : 0 < 2+3*V^2)).2
  have hbase : s/2 ≤ d + V^2*d := hS.trans (htri.trans (add_le_add (le_refl d) (hG.trans hQ)))
  have hl := hell.trans hQ
  linarith only [hbase,hl]

/-- At angular distance at least π/4 from the contact, the whole exterior
graph in the controlled window is separated by a fixed multiple of ρ. -/
theorem CauchyPhaseTipGraphData.distant_circle {x v : ℝ → ℝ}
    {L B e ρ r t θ : ℝ}
    (D : CauchyPhaseTipGraphData x v L B) (he : e = 1 ∨ e = -1)
    (z : ℂ) (hρ : 0 < ρ) (hr : r ∈ Icc 0 L) (ht : t ∈ Icc 0 L) (hrt : r ≤ t)
    (hmeet : ‖cauchyPhaseTipPoint z e x r-z‖ = ρ)
    (hθ₁ : Real.pi/4 ≤ |θ|) (hθ₂ : |θ| ≤ Real.pi) :
    ρ/(2*(1+(1+B)^2)) ≤ ‖cauchyPhaseTipPoint z e x t-
      cauchyCirclePoint z (cauchyPhaseTipRadial z e x ρ r) ρ θ‖ := by
  let u := cauchyPhaseTipRadial z e x ρ r
  let p := cauchyPhaseTipPoint z e x r
  let q := cauchyPhaseTipPoint z e x t
  let w := cauchyCirclePoint z u ρ θ
  let d := ‖q-w‖
  let V := 1+B
  have hV : 0 < V := by dsimp [V]; linarith only [D.bound_nonneg]
  have hu := cauchyPhaseTipRadial_unit hρ hmeet
  have hw : ‖w-z‖ = ρ := cauchyCirclePoint_norm_sub_center hu hρ.le _ _
  have hD : t-r ≤ V*d := D.circle_gap he z hρ hr ht hrt hmeet hw
  have hG : ‖q-p‖ ≤ V*(t-r) := by
    simpa only [q,p,V,abs_of_nonneg (sub_nonneg.mpr hrt)] using (D.point_chord he z hr ht).2
  have hQ : V*(t-r) ≤ V^2*d := by
    simpa only [pow_two,mul_assoc] using mul_le_mul_of_nonneg_left hD hV.le
  have hP : cauchyCirclePoint z u ρ 0 = p := by
    simpa only [cauchyCirclePatch,mul_zero,zero_div] using
      (cauchyPhaseTipRadial_patch_zero (z := z) (e := e) (x := x) (r := r) hρ 1)
  have hc : ρ/2 ≤ ‖w-p‖ := by
    have H := cauchyCirclePoint_nonneighbor_gap hu hρ.le z (θ := θ) (φ := 0)
      (by rwa [sub_zero]) (by rw [sub_zero]; linarith only [hθ₂,Real.pi_pos])
    rwa [hP] at H
  have htri := norm_sub_le (w-q) (p-q)
  rw [sub_sub_sub_cancel_right,norm_sub_rev w q,norm_sub_rev p q] at htri
  change ρ/(2*(1+V^2)) ≤ d
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*(1+V^2))).2
  have hbase : ρ/2 ≤ d + V^2*d := hc.trans (htri.trans (add_le_add (le_refl d) (hG.trans hQ)))
  linarith only [hbase]

/-- Outside the local window, vertical separation alone suffices.
In particular inward height at least ρ+cρ gives gap at least cρ,
regardless of the remaining slope of the graph. -/
theorem cauchyPhaseTip_vertical_gap {x : ℝ → ℝ} {e ρ t : ℝ}
    (he : e = 1 ∨ e = -1) (z : ℂ) (ht : 0 ≤ t) {w : ℂ} (hw : ‖w-z‖ = ρ) :
    t-ρ ≤ ‖cauchyPhaseTipPoint z e x t-w‖ := by
  let q := cauchyPhaseTipPoint z e x t
  have hnorm := Complex.abs_im_le_norm (q-z)
  have heq : |(q-z).im| = t := by
    simp only [q,cauchyPhaseTipPoint,add_sub_cancel_left,abs_mul,cauchyPhase_abs_sign he,one_mul,
      abs_of_nonneg ht]
  rw [heq] at hnorm
  have H := norm_sub_le (q-w) (z-w)
  rw [sub_sub_sub_cancel_right,norm_sub_rev z w,hw] at H
  linarith only [H,hnorm]

/-- For C² graph data on a neighborhood, the existing arclength machinery
applies on the entire trimmed graph with explicit speed and curvature
bounds: speed in [1,1+B] and curvature at most 2M. -/
theorem CauchyPhaseTipGraphData.regularCurve {x v w : ℝ → ℝ} {L B e lo r t hi M : ℝ}
    (D : CauchyPhaseTipGraphData x v L B) (he : e = 1 ∨ e = -1) (z : ℂ)
    (hlo : lo < r) (hrt : r ≤ t) (hhi : t < hi)
    (hr : r ∈ Icc 0 L) (ht : t ∈ Icc 0 L)
    (hγ : ∀ s ∈ Ioo lo hi, HasDerivAt x (v s) s)
    (hv : ∀ s ∈ Ioo lo hi, HasDerivAt v (w s) s)
    (hM : ∀ s ∈ Icc r t, |w s| ≤ M) :
    CauchyRegularCurveData (cauchyPhaseTipPoint z e x) (cauchyPhaseTipVel e v)
      (fun s => (w s : ℂ)) lo r t hi 1 M (1+B) := by
  refine ⟨hlo,hrt,hhi,fun s hs => cauchyPhaseTipPoint_hasDerivAt (hγ s hs) z e,?_,?_,
    zero_lt_one,?_,?_,?_⟩
  · intro s hs
    have H := (hv s hs).ofReal_comp.add_const ((e : ℂ) * Complex.I)
    have hfun (u : ℝ) : (v u : ℂ)+(e : ℂ)*Complex.I = cauchyPhaseTipVel e v u := by
      apply Complex.ext <;> simp [cauchyPhaseTipVel]
    simpa only [hfun] using H
  · intro s _
    have H := Complex.abs_im_le_norm (cauchyPhaseTipVel e v s)
    rw [show (cauchyPhaseTipVel e v s).im = e from rfl,cauchyPhase_abs_sign he] at H
    exact norm_ne_zero_iff.mp (zero_lt_one.trans_le H).ne'
  · intro s hs
    exact (cauchyPhaseTip_graphSpeed he (D.slope s ⟨hr.1.trans hs.1,hs.2.trans ht.2⟩)).1
  · intro s hs
    exact (cauchyPhaseTip_graphSpeed he (D.slope s ⟨hr.1.trans hs.1,hs.2.trans ht.2⟩)).2
  · intro s hs
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hM s hs

/-- Touching bound in actual arclength coordinates on both pieces,
rather than only in inward height on the graph. -/
theorem CauchyPhaseTipGraphData.touching_circle_arclength {x v : ℝ → ℝ} {w : ℝ → ℂ}
    {L B e ρ r t lo hi M s graphS η : ℝ}
    (D : CauchyPhaseTipGraphData x v L B) (he : e = 1 ∨ e = -1)
    (z : ℂ) (hρ : 0 < ρ) (hr : r ∈ Icc 0 L) (ht : t ∈ Icc 0 L)
    (hmeet : ‖cauchyPhaseTipPoint z e x r-z‖ = ρ) (hη : η = 1 ∨ η = -1)
    (hs : s ∈ Icc 0 (ρ*(Real.pi/4)))
    (Reg : CauchyRegularCurveData (cauchyPhaseTipPoint z e x) (cauchyPhaseTipVel e v) w
      lo r t hi 1 M (1+B))
    (hS : graphS ∈ Icc 0 (cauchyCurveArclength (cauchyPhaseTipVel e v) r t)) :
    (s+graphS)/(2+3*(1+B)^2) ≤
      ‖cauchyCurveArclengthParam (cauchyPhaseTipPoint z e x) (cauchyPhaseTipVel e v) r lo hi graphS -
        cauchyCirclePatch z (cauchyPhaseTipRadial z e x ρ r) ρ η s‖ := by
  let y := cauchyCurveArclengthInv (cauchyPhaseTipVel e v) r lo hi graphS
  have hy : y ∈ Icc r t := Reg.inverse_mem hS
  have hY : y ∈ Icc 0 L := ⟨hr.1.trans hy.1,hy.2.trans ht.2⟩
  have RegY : CauchyRegularCurveData (cauchyPhaseTipPoint z e x) (cauchyPhaseTipVel e v) w
      lo r y hi 1 M (1+B) :=
    ⟨Reg.left_open,hy.1,hy.2.trans_lt Reg.right_open,Reg.curve_deriv,Reg.velocity_deriv,Reg.regular,
      Reg.speed_pos,
      fun u hu => Reg.speed_lower u ⟨hu.1,hu.2.trans hy.2⟩,
      fun u hu => Reg.speed_upper u ⟨hu.1,hu.2.trans hy.2⟩,
      fun u hu => Reg.acceleration_upper u ⟨hu.1,hu.2.trans hy.2⟩⟩
  have hlen : graphS ≤ (1+B)*(y-r) := by
    rw [← Reg.arclength_inverse hS]
    exact RegY.length_bounds.2
  exact D.touching_circle he z hρ hr hY hy.1 hmeet hη hs hlen

/-- Local coordinates for the actual graph y ↦ χ(y)+iy at the upper and
lower centers from the endpoint-circle construction. -/
def d8PhaseTipSign (p : Bool) : ℝ := if p then -1 else 1

theorem d8PhaseTipSign_eq (p : Bool) : d8PhaseTipSign p = 1 ∨ d8PhaseTipSign p = -1 := by
  cases p <;> simp [d8PhaseTipSign]

def d8PhaseGraphPoint (χ : ℝ → ℝ) (y : ℝ) : ℂ := ⟨χ y,y⟩

def d8PhaseTipHeight (b : ℝ) (p : Bool) (r : ℝ) : ℝ :=
  (d8CircleCenter 0 b p).im + d8PhaseTipSign p*r

def d8PhaseTipOffset (χ : ℝ → ℝ) (a b : ℝ) (p : Bool) (r : ℝ) : ℝ :=
  χ (d8PhaseTipHeight b p r)-a

theorem d8PhaseTipPoint_eq_graph (χ : ℝ → ℝ) (a b : ℝ) (p : Bool) (r : ℝ) :
    cauchyPhaseTipPoint (d8CircleCenter a b p) (d8PhaseTipSign p)
      (d8PhaseTipOffset χ a b p) r = d8PhaseGraphPoint χ (d8PhaseTipHeight b p r) := by
  cases p <;> apply Complex.ext <;>
    simp [cauchyPhaseTipPoint,d8PhaseTipOffset,d8PhaseTipHeight,d8PhaseTipSign,d8PhaseGraphPoint,
      d8CircleCenter,cauchyD8CircleCenter]

/-- A positive inward horizontal derivative is compatible with the
actual signs of the physical height chart: χ′≤0 at the upper tip and
χ′≥0 at the lower tip. The caller must certify this derivative bound. -/
theorem d8PhaseTipGraphData_of_vertical_deriv {χ dχ : ℝ → ℝ} {L B : ℝ}
    (a b : ℝ) (p : Bool) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (ha : χ (d8PhaseTipHeight b p 0) = a)
    (hχ : ∀ r ∈ Icc 0 L, HasDerivAt χ (dχ (d8PhaseTipHeight b p r)) (d8PhaseTipHeight b p r))
    (hSlope : ∀ r ∈ Icc 0 L, 0 ≤ d8PhaseTipSign p * dχ (d8PhaseTipHeight b p r) ∧
      d8PhaseTipSign p * dχ (d8PhaseTipHeight b p r) ≤ B) :
    CauchyPhaseTipGraphData (d8PhaseTipOffset χ a b p)
      (fun r => d8PhaseTipSign p * dχ (d8PhaseTipHeight b p r)) L B := by
  refine ⟨hL,hB,by simp [d8PhaseTipOffset,ha],?_,hSlope⟩
  intro r hr
  have hg : HasDerivAt (d8PhaseTipHeight b p) (d8PhaseTipSign p) r := by
    unfold d8PhaseTipHeight
    simpa only [mul_one] using
      (((hasDerivAt_id' r).const_mul (d8PhaseTipSign p)).const_add (d8CircleCenter 0 b p).im)
  unfold d8PhaseTipOffset
  simpa only [Function.comp_def,mul_comm] using ((hχ r hr).comp r hg).sub_const a

/-- Unique local physical cut/circle intersection at either endpoint.
Membership in the circle is the exact radius equality, not just
intersection with a chosen angular chart. -/
theorem d8PhaseGraph_circle_intersection (χ : ℝ → ℝ) {v : ℝ → ℝ} (a b : ℝ) (p : Bool)
    {L B ρ : ℝ} (D : CauchyPhaseTipGraphData (d8PhaseTipOffset χ a b p) v L B)
    (hρ : 0 < ρ) (hL : ρ ≤ L) :
    ∃ r : ℝ, r ∈ Icc 0 L ∧ ρ/(1+B) ≤ r ∧ r ≤ ρ ∧
      ‖d8PhaseGraphPoint χ (d8PhaseTipHeight b p r)-d8CircleCenter a b p‖ = ρ ∧
      ∀ t ∈ Icc 0 L,
        ‖d8PhaseGraphPoint χ (d8PhaseTipHeight b p t)-d8CircleCenter a b p‖ = ρ → t = r := by
  simpa only [d8PhaseTipPoint_eq_graph] using
    D.circle_intersection (d8PhaseTipSign_eq p) (d8CircleCenter a b p) hρ hL

/-- A positive inward tip tangent and a second derivative bound give a
concrete monotone window: if M L ≤ v(0)/2, the entire slope lies between
v(0)/2 and 3 v(0)/2. This is how an endpoint tangent may be upgraded to
the finite-window hypothesis; the endpoint angle alone would not suffice. -/
theorem cauchyPhaseTipGraph_of_endpoint_slope {x v w : ℝ → ℝ} {L M : ℝ}
    (hL : 0 ≤ L) (hx : x 0 = 0) (hV : 0 < v 0)
    (hD : ∀ r ∈ Icc 0 L, HasDerivAt x (v r) r)
    (hD2 : ∀ r ∈ Icc 0 L, HasDerivAt v (w r) r)
    (hM : ∀ r ∈ Icc 0 L, |w r| ≤ M) (hML : M*L ≤ v 0/2) :
    CauchyPhaseTipGraphData x v L (3*v 0/2) := by
  refine ⟨hL,by positivity,hx,hD,fun r hr => ?_⟩
  have H := (convex_Icc (0:ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hD2 r hr).hasDerivWithinAt)
    (fun r hr => by simpa only [Real.norm_eq_abs] using hM r hr)
    (show (0:ℝ) ∈ Icc 0 L from ⟨le_rfl,hL⟩) hr
  have hP : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl,hL⟩)
  rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr.1] at H
  have hF := abs_le.mp (H.trans ((mul_le_mul_of_nonneg_left hr.2 hP).trans hML))
  constructor <;> linarith only [hF.1,hF.2,hV]

/-- Quantitative angle in unit tangents. The scalar tested is the
projection on the circle normal, so this bounds the sine of the acute
angle between the two unoriented tangent lines. -/
theorem CauchyPhaseTipGraphData.transverse_unit {x v : ℝ → ℝ} {L B e ρ r : ℝ}
    (D : CauchyPhaseTipGraphData x v L B) (he : e = 1 ∨ e = -1)
    (z : ℂ) (hρ : 0 < ρ) (hr : r ∈ Icc 0 L) (hlo : ρ/(1+B) ≤ r)
    (hmeet : ‖cauchyPhaseTipPoint z e x r-z‖ = ρ) :
    ((1+B)^2)⁻¹ ≤ cauchyArcUnitProjection (cauchyPhaseTipRadial z e x ρ r)
      (cauchyCurveUnitTangent (cauchyPhaseTipVel e v r)) := by
  let V := 1+B
  let vs := cauchyPhaseTipVel e v r
  let P := cauchyArcUnitProjection (cauchyPhaseTipRadial z e x ρ r)
  have hV : 0 < V := by dsimp [V]; linarith only [D.bound_nonneg]
  have hpr : r/ρ ≤ P vs := (D.transverse he z hρ hr hr hmeet 1).2.2
  have hspeed := cauchyPhaseTip_graphSpeed he (D.slope r hr)
  have hv : 0 < ‖vs‖ := zero_lt_one.trans_le hspeed.1
  have hR : V⁻¹ ≤ r/ρ := by
    apply (le_div_iff₀ hρ).2
    simpa only [div_eq_mul_inv,mul_comm] using hlo
  change (V^2)⁻¹ ≤ P (cauchyCurveUnitTangent vs)
  rw [cauchyCurveUnitTangent,map_smul,smul_eq_mul,← inv_pow,pow_two]
  exact mul_le_mul (inv_anti₀ hv hspeed.2) (hR.trans hpr)
    (inv_nonneg.mpr hV.le) (inv_nonneg.mpr hv.le)

/-- No second circle intersection can occur later than the controlled
window: after height ρ, even an arbitrarily bending continuation of
this vertical graph is already outside the circle. -/
theorem d8PhaseGraph_unique_circleAngle (χ : ℝ → ℝ) {v : ℝ → ℝ} (a b : ℝ) (p : Bool)
    {L B ρ : ℝ} (D : CauchyPhaseTipGraphData (d8PhaseTipOffset χ a b p) v L B)
    (hρ : 0 < ρ) (hL : ρ ≤ L) :
    ∃ r : ℝ, ρ/(1+B) ≤ r ∧ r ≤ ρ ∧
      (∃ θ, |θ| ≤ Real.pi ∧
        cauchyCirclePoint (d8CircleCenter a b p) (d8CircleRadial p) ρ θ =
          d8PhaseGraphPoint χ (d8PhaseTipHeight b p r)) ∧
      ∀ t ≥ 0, ‖d8PhaseGraphPoint χ (d8PhaseTipHeight b p t)-d8CircleCenter a b p‖ = ρ → t = r := by
  obtain ⟨r,hr,hlo,hhi,hM,hUnique⟩ := d8PhaseGraph_circle_intersection χ a b p D hρ hL
  refine ⟨r,hlo,hhi,cauchyCirclePoint_exists_angle (d8CircleRadial_unit p) hM,fun t ht hT => ?_⟩
  have he := d8PhaseTipSign_eq p
  have hnorm := Complex.abs_im_le_norm
    (cauchyPhaseTipPoint (d8CircleCenter a b p) (d8PhaseTipSign p)
      (d8PhaseTipOffset χ a b p) t-d8CircleCenter a b p)
  rw [show |(cauchyPhaseTipPoint (d8CircleCenter a b p) (d8PhaseTipSign p)
      (d8PhaseTipOffset χ a b p) t-d8CircleCenter a b p).im| = t by
      simp only [cauchyPhaseTipPoint,add_sub_cancel_left,abs_mul,cauchyPhase_abs_sign he,one_mul,
        abs_of_nonneg ht],d8PhaseTipPoint_eq_graph,hT] at hnorm
  exact hUnique t ⟨ht,hnorm.trans hL⟩ hT

/-- The actual two exterior vertical rays are separated from every point
of the central phase graph, without any condition on its slope. -/
theorem d8PhaseGraph_exteriorRays_gap (χ : ℝ → ℝ) (a b ρ y t : ℝ)
    (hy : y ∈ Icc (-b) b) :
    ρ+t ≤ ‖cauchyD8UpperOutRay a b ρ t-d8PhaseGraphPoint χ y‖ ∧
    ρ+t ≤ ‖d8PhaseGraphPoint χ y-cauchyD8LowerOutRay a b ρ t‖ := by
  constructor
  · have H := Complex.im_le_norm (cauchyD8UpperOutRay a b ρ t-d8PhaseGraphPoint χ y)
    rw [cauchyD8UpperOutRay_eq] at H ⊢
    simp only [cauchyUpperRay,one_mul,zero_add,Complex.sub_im,d8PhaseGraphPoint] at H ⊢
    linarith only [H,hy.2]
  · have H := Complex.im_le_norm (d8PhaseGraphPoint χ y-cauchyD8LowerOutRay a b ρ t)
    rw [cauchyD8LowerOutRay_eq] at H ⊢
    simp only [cauchyLowerRay,one_mul,zero_add,Complex.sub_im,d8PhaseGraphPoint] at H ⊢
    linarith only [H,hy.1]

end Nuttall.DeficitI
