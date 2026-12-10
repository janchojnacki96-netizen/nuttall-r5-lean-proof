import Nuttall.DeficitICauchyLensCircleMeet

/-!
# Three physical endpoint nodes and a circle partition

The direction of the positive chart axis is at relative angle +2θ/3
from the outward vertical at the upper tip (§6), and its reflected angle
at the lower tip. Since |2θ/3| ≤ π/3, the vertical ray has positive
projection on the chart's physical positive axis whereas the Airy lens
rays have negative projection. The argument does not assume that both
physical lens tangents point downward.
-/

noncomputable section

open Set Metric
open scoped BigOperators RealInnerProductSpace

namespace Nuttall.DeficitI

private theorem cauchyLensPartition_projection_inner (x y : ℂ) :
    cauchyArcUnitProjection x y = @inner ℝ ℂ _ x y := by
  change (((starRingEnd ℂ) x)*y).re = _
  rw [Complex.inner,mul_comm]

private theorem cauchyLensPartition_projection_rotate {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) :
    cauchyArcUnitProjection u (u*w) = w.re := by
  change (((starRingEnd ℂ) u)*(u*w)).re = w.re
  rw [← mul_assoc,Complex.conj_mul',hu,pow_two,Complex.ofReal_one,one_mul,one_mul]

private theorem cauchyLensPartition_unit_scale {a : ℂ} (ha : a ≠ 0) :
    (‖a‖ : ℝ) • cauchyCurveUnitTangent a = a := by
  rw [cauchyCurveUnitTangent,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha),one_smul]

/-- Scalar form of the outward direction premise. It is the cosine of
the relative angle between the chart's physical positive axis and the
outward vertical, which is positive on both reflected endpoints. -/
theorem cauchyLens_outwardProjection_of_chart_angle {a o : ℂ} {δ : ℝ}
    (ha : a ≠ 0) (ho : ‖o‖ = 1) (hδ : |δ| ≤ Real.pi/3)
    (haxis : a = (‖a‖ : ℝ) • (o*circleMap 0 1 δ)) :
    1/2 ≤ cauchyArcUnitProjection (cauchyCurveUnitTangent a) o := by
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hU : cauchyCurveUnitTangent a = o*circleMap 0 1 δ := by
    unfold cauchyCurveUnitTangent
    calc
      (‖a‖⁻¹ : ℝ) • a = (‖a‖⁻¹ : ℝ) • ((‖a‖ : ℝ) • (o*circleMap 0 1 δ)) :=
        congrArg (fun w : ℂ => (‖a‖⁻¹ : ℝ) • w) haxis
      _ = _ := by rw [smul_smul,inv_mul_cancel₀ hn,one_smul]
  rw [hU,cauchyLensPartition_projection_inner,real_inner_comm,
    ← cauchyLensPartition_projection_inner,cauchyLensPartition_projection_rotate ho,
    circleMap_zero_re,one_mul,← Real.cos_abs]
  have H := Real.antitoneOn_cos
    (show |δ| ∈ Icc 0 Real.pi from ⟨abs_nonneg _,hδ.trans (by linarith only [Real.pi_pos])⟩)
    (show Real.pi/3 ∈ Icc 0 Real.pi from ⟨by positivity,by linarith only [Real.pi_pos]⟩)
    hδ
  rwa [Real.cos_pi_div_three] at H

/-- At each endpoint, the entire outward vertical part is separated from
either local exterior lens part. In fact the estimate also holds for
all points of the local lens ray from the tip onward. The perturbation
reduces the exact lens projection from -|a|r/2 to at most -3|a|r/8. -/
theorem cauchyAiryLens_verticalRay_gap {Z W : ℂ → ℂ} {z a o : ℂ} {L ρ r t : ℝ}
    (hL : 0 ≤ L) (ha : a ≠ 0) (hz : Z 0 = z)
    (hZW : ∀ w ∈ closedBall (0 : ℂ) L, HasDerivAt Z (W w) w)
    (hW : ∀ w ∈ closedBall (0 : ℂ) L, ‖W w-a‖ ≤ ‖a‖/8)
    (haxis : 1/2 ≤ cauchyArcUnitProjection (cauchyCurveUnitTangent a) o)
    (hρ : 0 ≤ ρ) (hr : r ∈ Icc 0 L) (ht : 0 ≤ t) (j : Bool) :
    (ρ+t)/2+(3/8 : ℝ)*‖a‖*r ≤
      ‖cauchyCircleOutRay z o ρ t-Z (cauchyAiryLensDirection j*(r : ℂ))‖ := by
  let u := cauchyAiryLensDirection j
  let a₁ := cauchyCurveUnitTangent a
  let P := cauchyArcUnitProjection a₁
  let g := Z (u * (r : ℂ))
  have hu : ‖u‖ = 1 := cauchyAiryLensDirection_unit j
  have ha₁ : ‖a₁‖ = 1 := cauchyCurveUnitTangent_norm _ ha
  have D := cauchyLensRayData_of_chart hL ha hu hz hZW hW
  have he := D.displacement_error hr
  change ‖g-z-r • (a*u)‖ ≤ (‖a*u‖/8)*r at he
  rw [norm_mul,hu,mul_one] at he
  have hPu : P (a*u) = -‖a‖/2 := by
    change cauchyArcUnitProjection a₁ (a*u) = _
    have hs : a*u = (‖a‖ : ℝ) • (a₁*u) := by
      calc
        a*u = ((‖a‖ : ℝ) • a₁)*u :=
          congrArg (fun w : ℂ => w*u) (cauchyLensPartition_unit_scale ha).symm
        _ = _ := by simp only [Complex.real_smul,mul_assoc]
    rw [hs,map_smul,smul_eq_mul,cauchyLensPartition_projection_rotate ha₁]
    change ‖a‖*(-1/2) = -‖a‖/2
    ring
  have hE := (cauchyArcUnitProjection_le_norm a₁ (g-z-r • (a*u)) ha₁).trans he
  have hG : P (g-z) ≤ -(3/8 : ℝ)*‖a‖*r := by
    change P (g-z-r • (a*u)) ≤ _ at hE
    rw [map_sub,map_smul,smul_eq_mul,hPu] at hE
    nlinarith only [hE]
  have hRel : P (cauchyCircleOutRay z o ρ t-g) = (ρ+t)*P o - P (g-z) := by
    rw [show cauchyCircleOutRay z o ρ t-g = (ρ+t) • o-(g-z) by
      simp only [cauchyCircleOutRay,Complex.real_smul]; ring,map_sub,map_smul,smul_eq_mul]
  have hs : (ρ+t)/2 ≤ (ρ+t)*P o := by
    simpa only [div_eq_mul_inv,one_div,one_mul,mul_comm (2:ℝ)⁻¹] using
      mul_le_mul_of_nonneg_left haxis (add_nonneg hρ ht)
  exact (by linarith only [hRel,hG,hs] :
      (ρ+t)/2+(3/8 : ℝ)*‖a‖*r ≤ P (cauchyCircleOutRay z o ρ t-g)).trans
    (cauchyArcUnitProjection_le_norm a₁ _ ha₁)

/-- The three physical nodes on one endpoint circle are pairwise at
least ρ/2 apart: its two lens exits and its vertical-ray attachment. -/
theorem cauchyAiryLens_vertical_three_nodes {Z W : ℂ → ℂ} {z a o : ℂ} {L ρ C₁ : ℝ}
    (hL : 0 ≤ L) (ha : a ≠ 0) (ho : ‖o‖ = 1) (hz : Z 0 = z)
    (hZW : ∀ w ∈ closedBall (0 : ℂ) L, HasDerivAt Z (W w) w)
    (hW : ∀ w ∈ closedBall (0 : ℂ) L, ‖W w-a‖ ≤ ‖a‖/8)
    (haxis : 1/2 ≤ cauchyArcUnitProjection (cauchyCurveUnitTangent a) o)
    (hρ : 0 < ρ) (hcut : C₁*ρ ≤ L) (hC : 1 < (7/8 : ℝ)*‖a‖*C₁) :
    ∃ r : Bool → ℝ,
      ‖cauchyCircleOutRay z o ρ 0-z‖ = ρ ∧
      (∀ j, 0 < r j ∧ r j < C₁*ρ ∧ ‖Z (cauchyAiryLensDirection j*(r j : ℂ))-z‖ = ρ) ∧
      (∀ j, ρ/2 ≤ ‖cauchyCircleOutRay z o ρ 0-Z (cauchyAiryLensDirection j*(r j : ℂ))‖) ∧
      ρ/2 ≤ ‖Z (cauchyAiryLensDirection true*(r true : ℂ))-
        Z (cauchyAiryLensDirection false*(r false : ℂ))‖ := by
  obtain ⟨r,hr,hpp⟩ := cauchyAiryLensRays_circle_exits hL ha hz hZW hW hρ hcut hC
  have h0 : ‖cauchyCircleOutRay z o ρ 0-z‖ = ρ := by
    rw [cauchyCircleOutRay,add_zero,add_sub_cancel_left,norm_mul,ho,one_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hρ]
  refine ⟨r,h0,fun j => ⟨(hr j).1,(hr j).2.1,(hr j).2.2.2.1⟩,fun j => ?_,hpp⟩
  have hj : r j ∈ Icc 0 L := ⟨(hr j).1.le,(hr j).2.1.le.trans hcut⟩
  have h := cauchyAiryLens_verticalRay_gap hL ha hz hZW hW haxis hρ.le hj le_rfl j
  have hnon : 0 ≤ (3/8 : ℝ)*‖a‖*r j := by positivity [(hr j).1]
  linarith only [h,hnon]

/-- Lift the circle once from angle 0 at the vertical attachment. -/
theorem cauchyLensCirclePoint_Ico_cover {z o p : ℂ} {ρ : ℝ}
    (ho : ‖o‖ = 1) (hp : ‖p-z‖ = ρ) :
    ∃ θ ∈ Ico 0 (2*Real.pi), cauchyCirclePoint z o ρ θ = p := by
  obtain ⟨θ,hθ,hE⟩ := cauchyCirclePoint_exists_angle ho hp
  rcases le_or_gt 0 θ with h₁ | h₂
  · have hh := (le_abs_self θ).trans hθ
    exact ⟨θ,⟨h₁,by linarith only [hh,Real.pi_pos]⟩,hE⟩
  · have hh := (neg_le_abs θ).trans hθ
    refine ⟨θ+2*Real.pi,⟨by linarith only [hh,Real.pi_pos],by linarith only [h₂]⟩,?_⟩
    unfold cauchyCirclePoint
    rw [periodic_circleMap]
    exact hE

theorem cauchyLensCirclePoint_Ico_injOn {z o : ℂ} {ρ : ℝ}
    (ho : ‖o‖ = 1) (hρ : 0 < ρ) :
    InjOn (cauchyCirclePoint z o ρ) (Ico 0 (2*Real.pi)) := by
  intro θ hθ φ hφ H
  have hn : o ≠ 0 := norm_ne_zero_iff.mp (by rw [ho]; norm_num)
  unfold cauchyCirclePoint at H
  have h := mul_left_cancel₀ hn (add_left_cancel H)
  exact injOn_circleMap_of_abs_sub_le' hρ.ne' (by rw [sub_zero]) hθ hφ h

private theorem cauchyLensCirclePoint_period {z o : ℂ} {ρ : ℝ} :
    cauchyCirclePoint z o ρ (2*Real.pi) = cauchyCirclePoint z o ρ 0 := by
  unfold cauchyCirclePoint
  rw [← zero_add (2*Real.pi),periodic_circleMap]

private theorem cauchyLensCirclePoint_chord_upper {z o : ℂ} {ρ θ φ : ℝ}
    (ho : ‖o‖ = 1) (hρ : 0 ≤ ρ) :
    ‖cauchyCirclePoint z o ρ θ-cauchyCirclePoint z o ρ φ‖ ≤ ρ*|θ-φ| := by
  rw [cauchyCirclePoint_chord ho hρ]
  have H := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := (θ-φ)/2)) (by positivity : 0 ≤ 2*ρ)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at H
  exact H.trans_eq (by ring)

/-- Consecutive sectors from the attachment origin have positive angular
length, uniformly from below. -/
structure CauchyLensCircleAngles (α β : ℝ) : Prop where
  first : 1/2 ≤ α
  middle : 1/2 ≤ β-α
  last : 1/2 ≤ 2*Real.pi-β

/-- Pairwise physical separation ρ/2 gives a half-radian lower bound on
all three ordered sectors, including the wrap-around sector. -/
theorem cauchyLensCircleAngles_of_nodes {z o p q : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (ho : ‖o‖ = 1) (hp : ‖p-z‖ = ρ) (hq : ‖q-z‖ = ρ)
    (hpq : ρ/2 ≤ ‖p-q‖) (hV₁ : ρ/2 ≤ ‖cauchyCircleOutRay z o ρ 0-p‖)
    (hV₂ : ρ/2 ≤ ‖cauchyCircleOutRay z o ρ 0-q‖) :
    ∃ α β : ℝ, CauchyLensCircleAngles α β ∧
      ((cauchyCirclePoint z o ρ α = p ∧ cauchyCirclePoint z o ρ β = q) ∨
       (cauchyCirclePoint z o ρ α = q ∧ cauchyCirclePoint z o ρ β = p)) := by
  obtain ⟨θ,hθ,pE⟩ := cauchyLensCirclePoint_Ico_cover ho hp
  obtain ⟨φ,hφ,qE⟩ := cauchyLensCirclePoint_Ico_cover ho hq
  have horigin : cauchyCirclePoint z o ρ 0 = cauchyCircleOutRay z o ρ 0 := by
    have H := cauchyCircleOutRay_eq_patch_zero z o ρ 1
    simpa only [cauchyCirclePatch,mul_zero,zero_div] using H.symm
  have H (s t : ℝ) (hs : s ∈ Ico 0 (2*Real.pi)) (ht : t ∈ Ico 0 (2*Real.pi)) (hst : s ≤ t)
      (hS : ρ/2 ≤ ‖cauchyCircleOutRay z o ρ 0-cauchyCirclePoint z o ρ s‖)
      (hT : ρ/2 ≤ ‖cauchyCircleOutRay z o ρ 0-cauchyCirclePoint z o ρ t‖)
      (hD : ρ/2 ≤ ‖cauchyCirclePoint z o ρ s-cauchyCirclePoint z o ρ t‖) :
      CauchyLensCircleAngles s t := by
    have hx := cauchyLensCirclePoint_chord_upper (z := z) ho hρ.le (θ := s) (φ := 0)
    rw [horigin,sub_zero,abs_of_nonneg hs.1,norm_sub_rev] at hx
    have hm := cauchyLensCirclePoint_chord_upper (z := z) ho hρ.le (θ := s) (φ := t)
    rw [abs_of_nonpos (sub_nonpos.mpr hst),neg_sub] at hm
    have hy := cauchyLensCirclePoint_chord_upper (z := z) ho hρ.le (θ := 2*Real.pi) (φ := t)
    rw [cauchyLensCirclePoint_period,horigin,abs_of_nonneg (sub_nonneg.mpr ht.2.le)] at hy
    refine ⟨?_,?_,?_⟩ <;> apply (le_of_mul_le_mul_left ?_ hρ)
    · simpa only [mul_comm ρ,one_div,div_eq_mul_inv,one_mul] using hS.trans hx
    · simpa only [mul_comm ρ,one_div,div_eq_mul_inv,one_mul] using hD.trans hm
    · simpa only [mul_comm ρ,one_div,div_eq_mul_inv,one_mul] using hT.trans hy
  rcases le_total θ φ with hh | hh
  · exact ⟨θ,φ,H θ φ hθ hφ hh (pE ▸ hV₁) (qE ▸ hV₂) (pE ▸ qE ▸ hpq),Or.inl ⟨pE,qE⟩⟩
  · refine ⟨φ,θ,H φ θ hφ hθ hh (qE ▸ hV₂) (pE ▸ hV₁) ?_,Or.inr ⟨qE,pE⟩⟩
    rw [qE,pE,norm_sub_rev]
    exact hpq

/-- Divide each of the three true consecutive sectors into eight equal
pieces. Exact total count is 24, regardless of the scale ρ. -/
def cauchyLensCircleStep (α β : ℝ) (j : ℕ) : ℝ :=
  if j < 8 then α/8 else if j < 16 then (β-α)/8 else (2*Real.pi-β)/8

def cauchyLensCircleCut (α β : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, cauchyLensCircleStep α β k

theorem cauchyLensCircleCut_step (α β : ℝ) (j : ℕ) :
    cauchyLensCircleCut α β (j+1) = cauchyLensCircleCut α β j + cauchyLensCircleStep α β j :=
  Finset.sum_range_succ ..

theorem cauchyLensCircleCut_nodes (α β : ℝ) :
    cauchyLensCircleCut α β 0 = 0 ∧ cauchyLensCircleCut α β 8 = α ∧
      cauchyLensCircleCut α β 16 = β ∧ cauchyLensCircleCut α β 24 = 2*Real.pi := by
  constructor
  · rfl
  · refine ⟨?_,?_,?_⟩ <;>
      norm_num [cauchyLensCircleCut,cauchyLensCircleStep,Finset.sum_range_succ] <;> ring

theorem CauchyLensCircleAngles.step_bounds {α β : ℝ}
    (A : CauchyLensCircleAngles α β) (j : ℕ) :
    (1/16 : ℝ) ≤ cauchyLensCircleStep α β j ∧ cauchyLensCircleStep α β j ≤ Real.pi/4 := by
  unfold cauchyLensCircleStep
  split_ifs <;> constructor <;> linarith only [A.first,A.middle,A.last]

/-- At least a sixteenth of a radian per traversed cell. -/
theorem CauchyLensCircleAngles.cut_gap {α β : ℝ} (A : CauchyLensCircleAngles α β)
    {i j : ℕ} (hij : i ≤ j) :
    ((j-i : ℕ) : ℝ)/16 ≤ cauchyLensCircleCut α β j-cauchyLensCircleCut α β i := by
  have H := Finset.sum_le_sum (s := Finset.Ico i j)
    (fun k _ => (A.step_bounds k).1)
  rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Finset.sum_Ico_eq_sub _ hij] at H
  simpa only [cauchyLensCircleCut,div_eq_mul_inv,one_div,one_mul] using H

theorem CauchyLensCircleAngles.cut_monotone {α β : ℝ} (A : CauchyLensCircleAngles α β) :
    Monotone (cauchyLensCircleCut α β) :=
  fun i j h => sub_nonneg.mp ((show (0:ℝ) ≤ ((j-i : ℕ):ℝ)/16 by positivity).trans (A.cut_gap h))

/-- The actual half-open arclength pieces cover the circle exactly and
have disjoint supports. The half-open convention only excludes one
copy of each vertex, including 0=2π. -/
def cauchyLensCircleAngularCell (α β : ℝ) (j : Fin 24) : Set ℝ :=
  Ico (cauchyLensCircleCut α β j.val) (cauchyLensCircleCut α β (j.val+1))

theorem CauchyLensCircleAngles.cell_subset {α β : ℝ} (A : CauchyLensCircleAngles α β)
    (j : Fin 24) : cauchyLensCircleAngularCell α β j ⊆ Ico 0 (2*Real.pi) := by
  intro θ hθ
  have hlo := A.cut_monotone (Nat.zero_le j.val)
  have hhi := A.cut_monotone (Nat.succ_le_of_lt j.isLt)
  rw [(cauchyLensCircleCut_nodes α β).1] at hlo
  rw [(cauchyLensCircleCut_nodes α β).2.2.2] at hhi
  exact ⟨hlo.trans hθ.1,hθ.2.trans_le hhi⟩

theorem CauchyLensCircleAngles.cells_cover {α β : ℝ} (A : CauchyLensCircleAngles α β) :
    (⋃ j : Fin 24, cauchyLensCircleAngularCell α β j) = Ico 0 (2*Real.pi) := by
  ext θ
  constructor
  · intro hθ
    obtain ⟨j,hj⟩ := mem_iUnion.mp hθ
    exact A.cell_subset j hj
  · intro hθ
    have H := Ico_subset_biUnion_Ico 24 (cauchyLensCircleCut α β)
    rw [(cauchyLensCircleCut_nodes α β).1,(cauchyLensCircleCut_nodes α β).2.2.2] at H
    obtain ⟨j,hj⟩ := mem_iUnion.mp (H hθ)
    obtain ⟨hj24,hj'⟩ := mem_iUnion.mp hj
    exact mem_iUnion_of_mem ⟨j,Finset.mem_range.mp hj24⟩ hj'

theorem CauchyLensCircleAngles.cells_disjoint {α β : ℝ} (A : CauchyLensCircleAngles α β)
    {i j : Fin 24} (hij : i ≠ j) :
    Disjoint (cauchyLensCircleAngularCell α β i) (cauchyLensCircleAngularCell α β j) := by
  have H (s t : Fin 24) (hst : s < t) :
      Disjoint (cauchyLensCircleAngularCell α β s) (cauchyLensCircleAngularCell α β t) := by
    refine disjoint_left.2 fun θ hs ht => ?_
    have h := A.cut_monotone (Nat.succ_le_of_lt (show s.val < t.val from hst))
    exact (lt_irrefl θ) (hs.2.trans_le (h.trans ht.1))
  rcases lt_or_gt_of_ne hij with h | h
  · exact H i j h
  · exact (H j i h).symm

def cauchyLensCircleCell (z o : ℂ) (ρ α β : ℝ) (j : Fin 24) : Set ℂ :=
  cauchyCirclePoint z o ρ '' cauchyLensCircleAngularCell α β j

theorem CauchyLensCircleAngles.physical_cells_cover {α β ρ : ℝ} {z o : ℂ}
    (A : CauchyLensCircleAngles α β) (ho : ‖o‖ = 1) (hρ : 0 ≤ ρ) :
    (⋃ j : Fin 24, cauchyLensCircleCell z o ρ α β j) = {p : ℂ | ‖p-z‖ = ρ} := by
  ext p
  constructor
  · intro hp
    obtain ⟨j,θ,hθ,rfl⟩ := mem_iUnion.mp hp
    exact cauchyCirclePoint_norm_sub_center ho hρ z θ
  · intro hp
    obtain ⟨θ,hθ,H⟩ := cauchyLensCirclePoint_Ico_cover ho hp
    rw [← A.cells_cover] at hθ
    obtain ⟨j,hj⟩ := mem_iUnion.mp hθ
    exact mem_iUnion_of_mem j ⟨θ,hj,H⟩

theorem CauchyLensCircleAngles.physical_cells_disjoint {α β ρ : ℝ} {z o : ℂ}
    (A : CauchyLensCircleAngles α β) (ho : ‖o‖ = 1) (hρ : 0 < ρ)
    {i j : Fin 24} (hij : i ≠ j) :
    Disjoint (cauchyLensCircleCell z o ρ α β i) (cauchyLensCircleCell z o ρ α β j) := by
  refine disjoint_left.2 ?_
  rintro p ⟨θ,hθ,rfl⟩ ⟨φ,hφ,h⟩
  have he := cauchyLensCirclePoint_Ico_injOn ho hρ (A.cell_subset j hφ) (A.cell_subset i hθ) h
  subst φ
  exact disjoint_left.1 (A.cells_disjoint hij) hθ hφ

def cauchyLensCircleCellLen (ρ α β : ℝ) (j : Fin 24) : ℝ :=
  ρ*cauchyLensCircleStep α β j.val

def cauchyLensCircleCellRadial (o : ℂ) (α β : ℝ) (j : Fin 24) : ℂ :=
  o*circleMap 0 1 (cauchyLensCircleCut α β j.val)

def cauchyLensCircleCellPatch (z o : ℂ) (ρ α β : ℝ) (j : Fin 24) : ℝ → ℂ :=
  cauchyCirclePatch z (cauchyLensCircleCellRadial o α β j) ρ 1

theorem cauchyLensCircleCellPatch_angular (z o : ℂ)
    (ρ α β : ℝ) (j : Fin 24) (s : ℝ) :
    cauchyLensCircleCellPatch z o ρ α β j s =
      cauchyCirclePoint z o ρ (cauchyLensCircleCut α β j.val + s/ρ) := by
  rw [cauchyLensCircleCellPatch,cauchyCirclePatch,one_mul,cauchyLensCircleCellRadial,cauchyCirclePoint_rotate]

theorem CauchyLensCircleAngles.cell_length_bounds {ρ α β : ℝ} (A : CauchyLensCircleAngles α β)
    (hρ : 0 ≤ ρ) (j : Fin 24) :
    ρ/16 ≤ cauchyLensCircleCellLen ρ α β j ∧ cauchyLensCircleCellLen ρ α β j ≤ ρ*(Real.pi/4) := by
  exact ⟨by simpa only [cauchyLensCircleCellLen,div_eq_mul_inv,one_div,one_mul] using
      mul_le_mul_of_nonneg_left (A.step_bounds j.val).1 hρ,
    mul_le_mul_of_nonneg_left (A.step_bounds j.val).2 hρ⟩

/-- Each new arclength cell still fits the checked diagonal Cauchy
operator, with the original physical curvature 1/ρ. -/
theorem CauchyLensCircleAngles.cell_shortArc {ρ α β : ℝ} {z o : ℂ}
    (A : CauchyLensCircleAngles α β) (hρ : 0 < ρ) (ho : ‖o‖ = 1) (j : Fin 24) :
    CauchyArcData (cauchyLensCircleCellPatch z o ρ α β j)
      (cauchyCirclePatchVel (cauchyLensCircleCellRadial o α β j) ρ 1)
      ρ⁻¹ (cauchyLensCircleCellLen ρ α β j) := by
  have h := A.cell_length_bounds hρ.le j
  have hu : ‖cauchyLensCircleCellRadial o α β j‖ = 1 := by
    simp [cauchyLensCircleCellRadial,ho]
  have G := cauchyCirclePatch_shortData hu (Or.inl rfl) hρ z
  have hb : ∀ s ∈ Icc 0 (cauchyLensCircleCellLen ρ α β j), s ∈ Icc 0 (ρ*(Real.pi/4)) :=
    fun s hs => ⟨hs.1,hs.2.trans h.2⟩
  obtain ⟨b,hb',hc⟩ := G.tangentDeriv
  exact ⟨G.curvature_nonneg,(by positivity : 0 ≤ ρ/16).trans h.1,
    (mul_le_mul_of_nonneg_left h.2 G.curvature_nonneg).trans G.short,
    fun s hs => G.curveDeriv s (hb s hs),
    ⟨b,fun s hs => hb' s (hb s hs),fun s hs => hc s (hb s hs)⟩,
    fun s hs => G.unit s (hb s hs)⟩

/-- Exact physical arclength image, retaining the half-open partition. -/
theorem cauchyLensCircleCellPatch_image {ρ α β : ℝ} {z o : ℂ}
    (hρ : 0 < ρ) (j : Fin 24) :
    cauchyLensCircleCellPatch z o ρ α β j '' Ico 0 (cauchyLensCircleCellLen ρ α β j) =
      cauchyLensCircleCell z o ρ α β j := by
  let k := cauchyLensCircleCut α β j.val
  let l := cauchyLensCircleStep α β j.val
  have hk : cauchyLensCircleCut α β (j.val+1) = k+l := cauchyLensCircleCut_step α β j.val
  ext p
  constructor
  · rintro ⟨s,hs,rfl⟩
    refine ⟨k+s/ρ,?_ ,(cauchyLensCircleCellPatch_angular z o ρ α β j s).symm⟩
    change k ≤ k+s/ρ ∧ k+s/ρ < cauchyLensCircleCut α β (j.val+1)
    rw [hk]
    exact ⟨le_add_of_nonneg_right (div_nonneg hs.1 hρ.le),
      add_lt_add_of_le_of_lt (le_refl k)
        ((div_lt_iff₀ hρ).2 (by simpa only [cauchyLensCircleCellLen,l,mul_comm] using hs.2))⟩
  · rintro ⟨θ,hθ,rfl⟩
    change k ≤ θ ∧ θ < cauchyLensCircleCut α β (j.val+1) at hθ
    rw [hk] at hθ
    refine ⟨ρ*(θ-k),⟨by positivity [sub_nonneg.mpr hθ.1],
      mul_lt_mul_of_pos_left (by linarith only [hθ.2] : θ-k < l) hρ⟩,?_⟩
    rw [cauchyLensCircleCellPatch_angular,show k+(ρ*(θ-k))/ρ = θ by field_simp [hρ.ne']; ring]

/-- Touching-operator geometry for ordinary neighbors and the cyclic
last/first pair. The first coordinate is reversed away from the node,
so the estimate is in the correct positive length on both pieces. -/
theorem CauchyLensCircleAngles.cell_adjacent_touching {ρ α β : ℝ} {z o : ℂ}
    (A : CauchyLensCircleAngles α β) (hρ : 0 < ρ) (ho : ‖o‖ = 1)
    {i j : Fin 24} (hij : j.val = i.val+1 ∨ (i.val = 23 ∧ j.val = 0))
    {s t : ℝ} (hs : s ∈ Icc 0 (cauchyLensCircleCellLen ρ α β i))
    (ht : t ∈ Icc 0 (cauchyLensCircleCellLen ρ α β j)) :
    (1/2 : ℝ)*(s+t) ≤
      ‖cauchyLensCircleCellPatch z o ρ α β i (cauchyLensCircleCellLen ρ α β i-s)-
        cauchyLensCircleCellPatch z o ρ α β j t‖ := by
  let k := cauchyLensCircleCut α β (i.val+1)
  let u := o*circleMap 0 1 k
  have hu : ‖u‖ = 1 := by simp [u,ho]
  have hs' : s ∈ Icc 0 (ρ*(Real.pi/4)) := ⟨hs.1,hs.2.trans (A.cell_length_bounds hρ.le i).2⟩
  have ht' : t ∈ Icc 0 (ρ*(Real.pi/4)) := ⟨ht.1,ht.2.trans (A.cell_length_bounds hρ.le j).2⟩
  have hi : cauchyLensCircleCellPatch z o ρ α β i (cauchyLensCircleCellLen ρ α β i-s) =
      cauchyCirclePatch z u ρ (-1) s := by
    dsimp only [u]
    rw [cauchyLensCircleCellPatch_angular,cauchyCirclePatch,cauchyCirclePoint_rotate]
    congr 1
    rw [cauchyLensCircleCellLen,sub_div, mul_comm ρ, mul_div_cancel_right₀ _ hρ.ne']
    dsimp only [k]
    rw [cauchyLensCircleCut_step]
    ring
  have hj : cauchyLensCircleCellPatch z o ρ α β j t = cauchyCirclePatch z u ρ 1 t := by
    dsimp only [u]
    rw [cauchyLensCircleCellPatch_angular,cauchyCirclePatch,cauchyCirclePoint_rotate,one_mul]
    dsimp only [k]
    rcases hij with hh | ⟨hi',hj'⟩
    · rw [hh]
    · rw [hi',hj',(cauchyLensCircleCut_nodes α β).1,(cauchyLensCircleCut_nodes α β).2.2.2,
        zero_add,add_comm (2*Real.pi)]
      unfold cauchyCirclePoint
      rw [periodic_circleMap]
  rw [hi,hj,norm_sub_rev,add_comm]
  exact cauchyCirclePatch_adjoining_touching hu hρ z ht' hs'

private theorem CauchyLensCircleAngles.cut_gap_one {α β : ℝ} (A : CauchyLensCircleAngles α β)
    {i j : ℕ} (hij : i < j) : (1/16 : ℝ) ≤
        cauchyLensCircleCut α β j-cauchyLensCircleCut α β i := by
  have H := A.cut_gap hij.le
  have hk : 1 ≤ j-i := by omega
  have hk' : (1:ℝ) ≤ ((j-i : ℕ) : ℝ) := by exact_mod_cast hk
  linarith only [H,hk']

theorem cauchyLensCirclePoint_cyclic_gap {z o : ℂ} {ρ θ φ : ℝ}
    (ho : ‖o‖ = 1) (hρ : 0 ≤ ρ) (hlo : (1/16 : ℝ) ≤ φ-θ) (hhi : φ-θ ≤ 2*Real.pi-1/16) :
    ρ/32 ≤ ‖cauchyCirclePoint z o ρ θ-cauchyCirclePoint z o ρ φ‖ := by
  rw [norm_sub_rev,cauchyCirclePoint_chord ho hρ]
  let q := (φ-θ)/2
  have hq₁ : (1/32 : ℝ) ≤ q := by dsimp [q]; linarith only [hlo]
  have hq₂ : q ≤ Real.pi-1/32 := by dsimp [q]; linarith only [hhi]
  have H (y : ℝ) (hy₁ : (1/32 : ℝ) ≤ y) (hy₂ : y ≤ Real.pi/2) : (1/64 : ℝ) ≤ Real.sin y := by
    have hπ : (1/2 : ℝ) ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).2
      (by linarith only [Real.pi_lt_four])
    have hh := Real.mul_le_sin (by linarith only [hy₁]) hy₂
    exact (by norm_num : (1/64 : ℝ) = (1/2)*(1/32)).le.trans
      ((mul_le_mul hπ hy₁ (by norm_num) (by positivity)).trans hh)
  have hS : (1/64 : ℝ) ≤ Real.sin q := by
    by_cases h : q ≤ Real.pi/2
    · exact H q hq₁ h
    · rw [← Real.sin_pi_sub]
      exact H (Real.pi-q) (by linarith only [hq₂]) (by linarith only [lt_of_not_ge h])
  change ρ/32 ≤ 2*ρ*|Real.sin q|
  calc
    _ = 2*ρ*(1/64) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hS.trans (le_abs_self _)) (by positivity)

/-- Non-neighboring cells, including possible separation through the
wrap, have gap at least ρ/32 even on their closed arcs. The same
inequality is available with source and target swapped by norm symmetry. -/
theorem CauchyLensCircleAngles.cell_nonneighbor_gap {α β ρ : ℝ} {z o : ℂ}
    (A : CauchyLensCircleAngles α β) (ho : ‖o‖ = 1) (hρ : 0 ≤ ρ) {i j : Fin 24}
    (hij : i.val+1 < j.val) (hwrap : 0 < i.val ∨ j.val+1 < 24)
    {θ φ : ℝ}
    (hθ : θ ∈ Icc (cauchyLensCircleCut α β i.val) (cauchyLensCircleCut α β (i.val+1)))
    (hφ : φ ∈ Icc (cauchyLensCircleCut α β j.val) (cauchyLensCircleCut α β (j.val+1))) :
    ρ/32 ≤ ‖cauchyCirclePoint z o ρ θ-cauchyCirclePoint z o ρ φ‖ := by
  have hlo := A.cut_gap_one hij
  have hsep : (1/16 : ℝ) ≤ φ-θ := by linarith only [hlo,hθ.2,hφ.1]
  have hlo' := A.cut_monotone (Nat.zero_le i.val)
  have hhi' := A.cut_monotone (Nat.succ_le_of_lt j.isLt)
  rw [(cauchyLensCircleCut_nodes α β).1] at hlo'
  rw [(cauchyLensCircleCut_nodes α β).2.2.2] at hhi'
  have hsep' : φ-θ ≤ 2*Real.pi-1/16 := by
    rcases hwrap with h | h
    · have hG := A.cut_gap_one h
      rw [(cauchyLensCircleCut_nodes α β).1,sub_zero] at hG
      linarith only [hG,hhi',hθ.1,hφ.2]
    · have hG := A.cut_gap_one h
      rw [(cauchyLensCircleCut_nodes α β).2.2.2] at hG
      linarith only [hG,hlo',hθ.1,hφ.2]
  exact cauchyLensCirclePoint_cyclic_gap ho hρ hsep hsep'

/-- For a closed circle cell not adjoining the vertical vertex, the
vertical-ray gap survives cuts much shorter than an octant. -/
theorem cauchyLensPartition_vertical_distancedCircle {z o : ℂ} {ρ θ t : ℝ}
    (ho : ‖o‖ = 1) (hρ : 0 ≤ ρ) (ht : 0 ≤ t)
    (hθ₁ : (1/16 : ℝ) ≤ θ) (hθ₂ : θ ≤ 2*Real.pi-1/16) :
    ρ/64 ≤ ‖cauchyCircleOutRay z o ρ t-cauchyCirclePoint z o ρ θ‖ := by
  let p := cauchyCircleOutRay z o ρ 0
  let q := cauchyCircleOutRay z o ρ t
  let w := cauchyCirclePoint z o ρ θ
  have Hp : cauchyCirclePoint z o ρ 0 = p := by
    simpa only [p,cauchyCirclePatch,mul_zero,zero_div] using
      (cauchyCircleOutRay_eq_patch_zero z o ρ 1).symm
  have hC := cauchyLensCirclePoint_cyclic_gap (z := z) (θ := 0) (φ := θ) ho hρ (by rwa [sub_zero]) (by rwa [sub_zero])
  rw [Hp] at hC
  have hnorm : ‖p-q‖ = t := by
    simp only [p,q,cauchyCircleOutRay,add_zero,add_sub_add_left_eq_sub,← mul_sub]
    rw [show (ρ : ℂ) - ((ρ+t : ℝ) : ℂ) = - (t : ℂ) by push_cast; ring]
    simp [ho,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  have hT := (cauchyCirclePoint_ray_projections ho hρ z θ t).1
  have hR : t ≤ ‖q-w‖ := by
    have H := mul_nonneg hρ (sub_nonneg.mpr (Real.cos_le_one θ))
    linarith only [hT,H]
  have htri := norm_sub_le (p-q) (w-q)
  rw [sub_sub_sub_cancel_right,hnorm,norm_sub_rev w q] at htri
  linarith only [hC,hR,htri]

/-- A non-adjoining cell measured on the physical circle inherits the
lens/circle gap even if the partition was refined below π/4. -/
theorem CauchyLensRayData.distanced_circle_cell {γ v : ℝ → ℂ} {z d w : ℂ} {L ρ r t : ℝ}
    (D : CauchyLensRayData γ v z d L) (hρ : 0 < ρ)
    (hr : r ∈ Icc 0 L) (hrp : 0 < r) (ht : t ∈ Icc 0 L) (hrt : r ≤ t)
    (hmeet : ‖γ r-z‖ = ρ) (hw : ‖w-z‖ = ρ) (hn : ρ/32 ≤ ‖w-γ r‖) :
    ρ/104 ≤ ‖γ t-w‖ := by
  have hD := D.circle_gap hρ hr hrp ht hrt hmeet hw
  have hA := D.chord_error hr ht
  rw [abs_of_nonneg (sub_nonneg.mpr hrt)] at hA
  have hB := norm_add_le (γ t-γ r-(t-r) • d) ((t-r) • d)
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hrt)] at hB
  have hT := norm_sub_le (w-γ t) (γ r-γ t)
  rw [sub_sub_sub_cancel_right,norm_sub_rev w (γ t),norm_sub_rev (γ r) (γ t)] at hT
  nlinarith only [hD,hA,hB,hT,hn]

/-- The non-adjoining cells at any named cut are separated angularly
on both cyclic routes. The two sides of the wrap node are excluded. -/
theorem CauchyLensCircleAngles.node_cell_angular_gap {α β : ℝ}
    (A : CauchyLensCircleAngles α β) {k : ℕ} (hk : k = 0 ∨ k = 8 ∨ k = 16)
    (j : Fin 24) (hj : j.val+1 ≠ k ∧ j.val ≠ k ∧ (k = 0 → j.val+1 ≠ 24))
    {θ : ℝ}
    (hθ : θ ∈ Icc (cauchyLensCircleCut α β j.val) (cauchyLensCircleCut α β (j.val+1))) :
    (1/16 : ℝ) ≤ |θ-cauchyLensCircleCut α β k| ∧
      |θ-cauchyLensCircleCut α β k| ≤ 2*Real.pi-1/16 := by
  have hz := (cauchyLensCircleCut_nodes α β).1
  have hp := (cauchyLensCircleCut_nodes α β).2.2.2
  have hθ0 := A.cut_monotone (Nat.zero_le j.val)
  have hθ2 := A.cut_monotone (Nat.succ_le_of_lt j.isLt)
  rw [hz] at hθ0
  rw [hp] at hθ2
  by_cases h : k < j.val
  · have hG := A.cut_gap_one h
    have he : |θ-cauchyLensCircleCut α β k| = θ-cauchyLensCircleCut α β k :=
      abs_of_nonneg (by linarith only [hG,hθ.1])
    rw [he]
    constructor
    · linarith only [hG,hθ.1]
    · rcases hk with hk | hk | hk
      · rw [hk,hz,sub_zero]
        have hN : j.val+1 < 24 := lt_of_le_of_ne (Nat.succ_le_of_lt j.isLt) (hj.2.2 hk)
        have hR := A.cut_gap_one hN
        rw [hp] at hR
        linarith only [hθ.2,hR]
      · have hk' : 0 < k := by omega
        have hR := A.cut_gap_one hk'
        rw [hz,sub_zero] at hR
        linarith only [hθ.2,hθ2,hR]
      · have hk' : 0 < k := by omega
        have hR := A.cut_gap_one hk'
        rw [hz,sub_zero] at hR
        linarith only [hθ.2,hθ2,hR]
  · have hji : j.val+1 < k := by omega
    have hG := A.cut_gap_one hji
    have he : |θ-cauchyLensCircleCut α β k| = cauchyLensCircleCut α β k-θ := by
      rw [abs_of_nonpos (by linarith only [hG,hθ.2]),neg_sub]
    rw [he]
    constructor
    · linarith only [hG,hθ.2]
    · have hN : k < 24 := by omega
      have hR := A.cut_gap_one hN
      rw [hp] at hR
      linarith only [hθ0,hθ.1,hR]

/-- A complete local partition of one endpoint circle with the actual
vertical node and both actual Airy exits among its cut points. -/
theorem cauchyAiryLens_vertical_circle_partition {Z W : ℂ → ℂ} {z a o : ℂ} {L ρ C₁ : ℝ}
    (hL : 0 ≤ L) (ha : a ≠ 0) (ho : ‖o‖ = 1) (hz : Z 0 = z)
    (hZW : ∀ w ∈ closedBall (0 : ℂ) L, HasDerivAt Z (W w) w)
    (hW : ∀ w ∈ closedBall (0 : ℂ) L, ‖W w-a‖ ≤ ‖a‖/8)
    (haxis : 1/2 ≤ cauchyArcUnitProjection (cauchyCurveUnitTangent a) o)
    (hρ : 0 < ρ) (hcut : C₁*ρ ≤ L) (hC : 1 < (7/8 : ℝ)*‖a‖*C₁) :
    ∃ (r : Bool → ℝ) (α β : ℝ), CauchyLensCircleAngles α β ∧
      (∀ j, 0 < r j ∧ r j < C₁*ρ ∧ ‖Z (cauchyAiryLensDirection j*(r j : ℂ))-z‖ = ρ) ∧
      cauchyLensCircleCellPatch z o ρ α β 0 0 = cauchyCircleOutRay z o ρ 0 ∧
      (∃ i : Bool, cauchyLensCircleCellPatch z o ρ α β 8 0 =
          Z (cauchyAiryLensDirection i*(r i : ℂ)) ∧
        cauchyLensCircleCellPatch z o ρ α β 16 0 = Z (cauchyAiryLensDirection (!i)*(r (!i) : ℂ))) ∧
      (⋃ j : Fin 24, cauchyLensCircleCell z o ρ α β j) = {p : ℂ | ‖p-z‖ = ρ} ∧
      (∀ i j : Fin 24, i ≠ j →
        Disjoint (cauchyLensCircleCell z o ρ α β i) (cauchyLensCircleCell z o ρ α β j)) := by
  obtain ⟨r,_,hr,hR,hPP⟩ :=
    cauchyAiryLens_vertical_three_nodes hL ha ho hz hZW hW haxis hρ hcut hC
  obtain ⟨α,β,A,hNodes⟩ :=
    cauchyLensCircleAngles_of_nodes hρ ho (hr true).2.2 (hr false).2.2 hPP (hR true) (hR false)
  have hZ : cauchyLensCircleCellPatch z o ρ α β 0 0 = cauchyCircleOutRay z o ρ 0 := by
    rw [cauchyLensCircleCellPatch_angular]
    change cauchyCirclePoint z o ρ (cauchyLensCircleCut α β 0 + 0/ρ) = _
    rw [(cauchyLensCircleCut_nodes α β).1,zero_div,add_zero]
    simpa only [cauchyCirclePatch,mul_zero,zero_div] using (cauchyCircleOutRay_eq_patch_zero z o ρ 1).symm
  refine ⟨r,α,β,A,hr,hZ,?_,A.physical_cells_cover ho hρ.le,fun _ _ hij => A.physical_cells_disjoint ho hρ hij⟩
  have h8 : cauchyLensCircleCellPatch z o ρ α β 8 0 = cauchyCirclePoint z o ρ α := by
    rw [cauchyLensCircleCellPatch_angular]
    change cauchyCirclePoint z o ρ (cauchyLensCircleCut α β 8 + 0/ρ) = _
    rw [(cauchyLensCircleCut_nodes α β).2.1,zero_div,add_zero]
  have h16 : cauchyLensCircleCellPatch z o ρ α β 16 0 = cauchyCirclePoint z o ρ β := by
    rw [cauchyLensCircleCellPatch_angular]
    change cauchyCirclePoint z o ρ (cauchyLensCircleCut α β 16 + 0/ρ) = _
    rw [(cauchyLensCircleCut_nodes α β).2.2.1,zero_div,add_zero]
  rcases hNodes with ⟨hP,hQ⟩ | ⟨hQ,hP⟩
  · exact ⟨true,h8.trans hP,h16.trans hQ⟩
  · exact ⟨false,h8.trans hQ,h16.trans hP⟩

theorem cauchyLensCirclePoint_cyclic_abs_gap {z o : ℂ} {ρ θ φ : ℝ}
    (ho : ‖o‖ = 1) (hρ : 0 ≤ ρ) (hlo : (1/16 : ℝ) ≤ |φ-θ|) (hhi : |φ-θ| ≤ 2*Real.pi-1/16) :
    ρ/32 ≤ ‖cauchyCirclePoint z o ρ θ-cauchyCirclePoint z o ρ φ‖ := by
  rcases le_total θ φ with hh | hh
  · rw [abs_of_nonneg (sub_nonneg.mpr hh)] at hlo hhi
    exact cauchyLensCirclePoint_cyclic_gap ho hρ hlo hhi
  · rw [abs_of_nonpos (sub_nonpos.mpr hh),neg_sub] at hlo hhi
    rw [norm_sub_rev]
    exact cauchyLensCirclePoint_cyclic_gap ho hρ hlo hhi

/-- Generic closed non-adjoining cell estimate for the actual lens ray,
expressed so the match is determined by the cut, not by an ad hoc angle. -/
theorem CauchyLensCircleAngles.lens_cell_separated {α β ρ L r t : ℝ} {γ v : ℝ → ℂ} {z d o : ℂ}
    (A : CauchyLensCircleAngles α β) (ho : ‖o‖ = 1) (hρ : 0 < ρ)
    (D : CauchyLensRayData γ v z d L) (hr : r ∈ Icc 0 L) (hrp : 0 < r)
    (ht : t ∈ Icc 0 L) (hrt : r ≤ t)
    {k : ℕ} (hk : k = 0 ∨ k = 8 ∨ k = 16)
    (hjoin : γ r = cauchyCirclePoint z o ρ (cauchyLensCircleCut α β k))
    (j : Fin 24) (hj : j.val+1 ≠ k ∧ j.val ≠ k ∧ (k = 0 → j.val+1 ≠ 24))
    {θ : ℝ}
    (hθ : θ ∈ Icc (cauchyLensCircleCut α β j.val) (cauchyLensCircleCut α β (j.val+1))) :
    ρ/104 ≤ ‖γ t-cauchyCirclePoint z o ρ θ‖ := by
  have H := A.node_cell_angular_gap hk j hj hθ
  have hD := cauchyLensCirclePoint_cyclic_abs_gap (z := z) ho hρ.le H.1 H.2
  rw [← hjoin,norm_sub_rev] at hD
  have hmeet : ‖γ r-z‖ = ρ := by
    rw [hjoin]
    exact cauchyCirclePoint_norm_sub_center ho hρ.le _ _
  exact D.distanced_circle_cell hρ hr hrp ht hrt hmeet
    (cauchyCirclePoint_norm_sub_center ho hρ.le _ _) hD

/-- Generic closed non-adjoining cell estimate for the vertical ray. -/
theorem CauchyLensCircleAngles.vertical_cell_separated {α β ρ t : ℝ} {z o : ℂ}
    (A : CauchyLensCircleAngles α β) (ho : ‖o‖ = 1) (hρ : 0 ≤ ρ) (ht : 0 ≤ t)
    (j : Fin 24) (hj₀ : j.val ≠ 0) (hj₂₃ : j.val+1 ≠ 24)
    {θ : ℝ}
    (hθ : θ ∈ Icc (cauchyLensCircleCut α β j.val) (cauchyLensCircleCut α β (j.val+1))) :
    ρ/64 ≤ ‖cauchyCircleOutRay z o ρ t-cauchyCirclePoint z o ρ θ‖ := by
  have Hj := A.node_cell_angular_gap (k := 0) (Or.inl rfl) j
    ⟨Nat.succ_ne_zero _,hj₀,fun _ => hj₂₃⟩ hθ
  have hQ := A.cut_monotone (Nat.zero_le j.val)
  rw [(cauchyLensCircleCut_nodes α β).1] at hQ Hj
  rw [sub_zero,abs_of_nonneg (hQ.trans hθ.1)] at Hj
  exact cauchyLensPartition_vertical_distancedCircle ho hρ ht Hj.1 Hj.2

/-- The second arclength orientation of a cell based at its terminal
vertex. This gives the checked touching operator at any actual exit
which is an endpoint, not just at a prescribed uniform-grid node. -/
theorem cauchyLensCircleCellPatch_from_end {ρ : ℝ} (hρ : 0 < ρ) (z o : ℂ)
    (α β : ℝ) (i : Fin 24) (s : ℝ) :
    cauchyLensCircleCellPatch z o ρ α β i (cauchyLensCircleCellLen ρ α β i-s) =
      cauchyCirclePatch z (o*circleMap 0 1 (cauchyLensCircleCut α β (i.val+1))) ρ (-1) s := by
  rw [cauchyLensCircleCellPatch_angular,cauchyCirclePatch,cauchyCirclePoint_rotate]
  congr 1
  rw [cauchyLensCircleCellLen,sub_div,mul_comm ρ,mul_div_cancel_right₀ _ hρ.ne']
  rw [cauchyLensCircleCut_step]
  ring

/-- At each actual lens exit, attach the two adjacent partition cells
with the correct arclength orientation. -/
theorem CauchyLensCircleAngles.lens_cell_touching {α β ρ L r t s ell : ℝ} {γ v : ℝ → ℂ} {z d o : ℂ}
    (A : CauchyLensCircleAngles α β) (ho : ‖o‖ = 1) (hρ : 0 < ρ)
    (D : CauchyLensRayData γ v z d L) (hr : r ∈ Icc 0 L) (hrp : 0 < r)
    (ht : t ∈ Icc 0 L) (hrt : r ≤ t)
    (j : Fin 24) (rev : Bool)
    (hjoin : γ r =
      cauchyCirclePoint z o ρ (cauchyLensCircleCut α β (if rev then j.val+1 else j.val)))
    (hs : s ∈ Icc 0 (cauchyLensCircleCellLen ρ α β j))
    (hell : ell ≤ (9/8 : ℝ)*‖d‖*(t-r)) :
    (s+ell)/9 ≤ ‖γ t-
      cauchyLensCircleCellPatch z o ρ α β j (if rev then cauchyLensCircleCellLen ρ α β j-s else s)‖ := by
  let k := if rev then j.val+1 else j.val
  let u := o*circleMap 0 1 (cauchyLensCircleCut α β k)
  have hmeet : ‖γ r-z‖ = ρ := by
    rw [hjoin]
    exact cauchyCirclePoint_norm_sub_center ho hρ.le _ _
  have hU : cauchyCurveUnitTangent (γ r-z) = u := by
    rw [cauchyCurveUnitTangent,hmeet,hjoin]
    change (ρ⁻¹ : ℝ) • (cauchyCirclePoint z o ρ (cauchyLensCircleCut α β k)-z) = u
    simp only [cauchyCirclePoint,add_sub_cancel_left,circleMap_zero,Complex.real_smul,Complex.ofReal_inv]
    have hn : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    unfold u
    simp only [circleMap_zero,Complex.ofReal_one,one_mul]
    field_simp [hn]
  have hs' : s ∈ Icc 0 (ρ*(Real.pi/4)) := ⟨hs.1,hs.2.trans (A.cell_length_bounds hρ.le j).2⟩
  cases rev
  · simpa only [k,u,cauchyLensCircleCellPatch,cauchyLensCircleCellRadial,Bool.false_eq_true,ite_false,hU] using
      D.touching_circle hρ hr hrp ht hrt hmeet (Or.inl rfl) hs' hell
  · simp only [eq_self,ite_true]
    rw [cauchyLensCircleCellPatch_from_end hρ]
    simpa only [k,u,eq_self,ite_true,hU] using
      D.touching_circle hρ hr hrp ht hrt hmeet (Or.inr rfl) hs' hell

/-- The two actual circle cells adjoining the vertical vertex, with
length increasing away from the contact on both sides. -/
theorem CauchyLensCircleAngles.vertical_cells_touching {α β ρ s t : ℝ} {z o : ℂ}
    (A : CauchyLensCircleAngles α β) (ho : ‖o‖ = 1) (hρ : 0 < ρ) (ht : 0 ≤ t)
    (hs : s ∈ Icc 0 (cauchyLensCircleCellLen ρ α β 0)) :
    (1/3 : ℝ)*(s+t) ≤ ‖cauchyCircleOutRay z o ρ t-cauchyLensCircleCellPatch z o ρ α β 0 s‖ := by
  have hs' : s ∈ Icc 0 (ρ*(Real.pi/4)) := ⟨hs.1,hs.2.trans (A.cell_length_bounds hρ.le 0).2⟩
  have hI : cauchyLensCircleCellRadial o α β 0 = o := by
    change o*circleMap 0 1 (cauchyLensCircleCut α β 0) = o
    rw [(cauchyLensCircleCut_nodes α β).1]
    simp only [circleMap_zero,Complex.ofReal_one,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
  simpa only [cauchyLensCircleCellPatch,hI] using
    cauchyCirclePatch_outRay_touching ho hρ (Or.inl rfl) z hs' ht

theorem CauchyLensCircleAngles.vertical_lastCell_touching {α β ρ s t : ℝ} {z o : ℂ}
    (A : CauchyLensCircleAngles α β) (ho : ‖o‖ = 1) (hρ : 0 < ρ) (ht : 0 ≤ t)
    (hs : s ∈ Icc 0 (cauchyLensCircleCellLen ρ α β 23)) :
    (1/3 : ℝ)*(s+t) ≤
      ‖cauchyCircleOutRay z o ρ t-cauchyLensCircleCellPatch z o ρ α β 23
        (cauchyLensCircleCellLen ρ α β 23-s)‖ := by
  have hs' : s ∈ Icc 0 (ρ*(Real.pi/4)) := ⟨hs.1,hs.2.trans (A.cell_length_bounds hρ.le 23).2⟩
  have hI : o*circleMap 0 1 (cauchyLensCircleCut α β ((23 : Fin 24).val+1)) = o := by
    change o*circleMap 0 1 (cauchyLensCircleCut α β 24) = o
    rw [(cauchyLensCircleCut_nodes α β).2.2.2]
    have hperiod : circleMap (0 : ℂ) 1 (2*Real.pi) = circleMap 0 1 0 := by
      conv_lhs => rw [← zero_add (2*Real.pi)]
      rw [periodic_circleMap]
    rw [hperiod]
    simp only [circleMap_zero,Complex.ofReal_one,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
  rw [cauchyLensCircleCellPatch_from_end hρ,hI]
  exact cauchyCirclePatch_outRay_touching ho hρ (Or.inr rfl) z hs' ht

end Nuttall.DeficitI
