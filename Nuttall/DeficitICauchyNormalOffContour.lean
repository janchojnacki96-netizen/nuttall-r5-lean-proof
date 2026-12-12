import Nuttall.DeficitICauchyAnalyticRow
import Mathlib.Order.Filter.Finite

/-!
Physical normal paths avoid the closed contour eventually. The
diagonal argument uses the checked short-arc or affine geometry;
off-diagonal pieces are excluded by positive-distance or closed-set
tests at a fixed interior target. No uniform displacement at vertices
is used, and the same result holds for the negative oriented normal.
-/

namespace Nuttall.DeficitI

open Complex Set MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

/-- A point gap on the source support also excludes its closed
physical image, irrespective of how the parameter support is closed. -/
theorem CauchyAnalyticSource.notMem_closedSource_of_lowerGap
    (A : CauchyAnalyticSource) {z : ℂ} {δ : ℝ} (hδ : 0<δ)
    (hgap : ∀ t∈A.support, δ≤‖A.point t-z‖) : z∉A.closedSource := by
  let S : Set ℂ := {w | δ≤‖w-z‖}
  have hc : IsClosed S := isClosed_le continuous_const ((continuous_id.sub continuous_const).norm)
  have he : A.closedSource⊆S := closure_minimal (by
    rintro w ⟨t,ht,rfl⟩
    exact hgap t ht) hc
  intro hz
  have H : δ≤‖z-z‖ := he hz
  exact (not_le_of_gt hδ) (by simpa only [sub_self,norm_zero] using H)

/-- A nonzero normal displacement misses the whole physical image
of a short unit-speed piece, even if its support omits the endpoints.
The prior denominator estimate handles t≠s; the normal itself handles
t=s. The compact ambient interval takes care of closure. -/
theorem CauchyAnalyticSource.normal_shortArc_miss
    (A : CauchyAnalyticSource) {γ v : ℝ → ℂ} {κ L s h : ℝ}
    (D : CauchyArcData γ v κ L) (hS : A.support⊆Icc 0 L)
    (hγ : EqOn A.point γ A.support) (hv : EqOn A.tangent v A.support)
    (hs : s∈A.support) (hh : h≠0) :
    A.point s+(h:ℂ)*I*A.tangent s∉A.closedSource := by
  let K := γ '' Icc (0:ℝ) L
  have hc : ContinuousOn γ (Icc 0 L) := fun t ht =>
    (D.curveDeriv t ht).continuousAt.continuousWithinAt
  have hK : IsClosed K := (isCompact_Icc.image_of_continuousOn hc).isClosed
  have hsub : A.closedSource⊆K := closure_minimal (by
    rintro w ⟨t,ht,rfl⟩
    exact ⟨t,hS ht,(hγ ht).symm⟩) hK
  rw [hγ hs,hv hs]
  intro hMem
  obtain ⟨t,ht,hEq⟩ := hsub hMem
  by_cases he : t=s
  · subst t
    have H : (h:ℂ)*I*v s=0 := by
      calc
        _ = γ s+(h:ℂ)*I*v s-γ s := (add_sub_cancel_left _ _).symm
        _ = 0 := by rw [← hEq,sub_self]
    have hv0 : v s ≠ 0 := norm_ne_zero_iff.mp (by rw [D.unit s (hS hs)]; norm_num)
    exact (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hh) I_ne_zero) hv0) H
  · obtain ⟨b,hb,hbnd⟩ := D.tangentDeriv
    have H := (cauchyArcPhysicalError_bounds D.curvature_nonneg D.short (hS hs) ht he
      D.curveDeriv hb hbnd D.unit h).1
    apply H
    rw [hEq,add_sub_cancel_left,sub_self]

/-- An affine ray's closed physical image is contained in the full
affine line. The signed normal has normalized imaginary component h,
so it is not on that line for either nonzero sign. -/
theorem CauchyAnalyticSource.normal_affine_miss
    (A : CauchyAnalyticSource) {s h : ℝ} {u : ℂ} (hu : u≠0) (hh : h≠0)
    (hcol : ∀ t∈A.support, A.point t-A.point s=((t-s:ℝ):ℂ)*u)
    (hv : A.tangent s=u) :
    A.point s+(h:ℂ)*I*A.tangent s∉A.closedSource := by
  let K : Set ℂ := {w | ((w-A.point s)/u).im=0}
  have hc : IsClosed K := by
    change IsClosed {w : ℂ | ((w-A.point s)/u).im=0}
    exact isClosed_eq (by fun_prop) continuous_const
  have hK : A.closedSource⊆K := closure_minimal (by
    rintro w ⟨t,ht,rfl⟩
    change ((A.point t-A.point s)/u).im=0
    rw [hcol t ht,mul_div_cancel_right₀ _ hu,ofReal_im]) hc
  intro hM
  have H : ((A.point s+(h:ℂ)*I*A.tangent s-A.point s)/u).im=0 := hK hM
  rw [hv,add_sub_cancel_left,mul_div_cancel_right₀ _ hu] at H
  exact hh (by simpa only [mul_im,I_im,I_re,ofReal_re,ofReal_im,mul_one,mul_zero,add_zero] using H)

/-- The physical off-contour hypothesis in the boundary equation.
The normal uses ε times the outward derivative and the approach
label τ (normally ±1). The finite intersection of neighborhoods
need not give a single radius uniform along the contour. -/
theorem cauchyFiniteSources_normal_eventuallyOffContour
    {ι : Type*} [Fintype ι] (A : ι → CauchyAnalyticSource) (ε : ι → ℝ)
    (τ : ℝ) (i : ι) (hε : ε i≠0) (hτ : τ≠0)
    (hDiag : ∀ᵐ s ∂volume.restrict (A i).support,
      ∀ h : ℝ, h≠0 → (A i).point s+(h:ℂ)*I*(A i).tangent s∉(A i).closedSource)
    (hOff : ∀ j, j≠i → ∀ᵐ s ∂volume.restrict (A i).support,
      (A i).point s∉(A j).closedSource) :
    ∀ᵐ s ∂volume.restrict (A i).support, ∀ᶠ h in 𝓝[>] (0:ℝ),
      (A i).point s+((((ε i*τ)*h:ℝ):ℂ)*I)*(A i).tangent s
        ∉ ⋃ j, (A j).closedSource := by
  classical
  have hA : ∀ᵐ s ∂volume.restrict (A i).support, ∀ j, j≠i →
      (A i).point s∉(A j).closedSource := by
    refine ae_all_iff.2 (fun j => ?_)
    by_cases hj : j=i
    · exact ae_of_all _ (fun _ hj' => (hj' hj).elim)
    · exact (hOff j hj).mono (fun _ H _ => H)
  filter_upwards [hDiag,hA] with s hD hA
  let z : ℝ → ℂ := fun h =>
    (A i).point s+((((ε i*τ)*h:ℝ):ℂ)*I)*(A i).tangent s
  have hz : Continuous z := by unfold z; fun_prop
  have hlim : Tendsto z (𝓝[>] (0:ℝ)) (𝓝 ((A i).point s)) := by
    have E : z 0=(A i).point s := by simp [z]
    exact E ▸ (hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have H : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j, z h∉(A j).closedSource := by
    apply eventually_all.2
    intro j
    by_cases hj : j=i
    · subst j
      filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with h hh
      exact hD ((ε i*τ)*h) (mul_ne_zero (mul_ne_zero hε hτ) (ne_of_gt hh))
    · exact hlim.eventually ((A j).isClosed_closedSource.isOpen_compl.mem_nhds (hA j hj))
  exact H.mono (fun _ hh hz => by
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hz
    exact hh j hj)

/-- The closed-image contact of distinct pieces is harmless at almost
every target if the checked geometric pair tests give a gap. This
converts positive-separation and interior touching bounds without
reconstructing their case splits. -/
theorem cauchyFiniteSources_normal_eventuallyOffContour_of_gap
    {ι : Type*} [Fintype ι] (A : ι → CauchyAnalyticSource) (ε : ι → ℝ)
    (τ : ℝ) (i : ι) (hε : ε i≠0) (hτ : τ≠0)
    (hDiag : ∀ᵐ s ∂volume.restrict (A i).support,
      ∀ h : ℝ, h≠0 → (A i).point s+(h:ℂ)*I*(A i).tangent s∉(A i).closedSource)
    (hOff : ∀ j, j≠i → ∀ᵐ s ∂volume.restrict (A i).support,
      ∃ δ>0, ∀ t∈(A j).support, δ≤‖(A j).point t-(A i).point s‖) :
    ∀ᵐ s ∂volume.restrict (A i).support, ∀ᶠ h in 𝓝[>] (0:ℝ),
      (A i).point s+((((ε i*τ)*h:ℝ):ℂ)*I)*(A i).tangent s
        ∉ ⋃ j, (A j).closedSource :=
  cauchyFiniteSources_normal_eventuallyOffContour A ε τ i hε hτ hDiag
    (fun j hj => (hOff j hj).mono fun _ ⟨_δ,hδ,hgap⟩ =>
      (A j).notMem_closedSource_of_lowerGap hδ hgap)

/-- Fully instantiated for the two circles and two rays of D18.
For the final lens contour use the same adapter with the remaining
piece-pair gaps; D18 alone does not include that contour. -/
theorem d8CRPhysicalNormalPoint_eventuallyOffContour (a : ℝ) {b ρ : ℝ}
    (hρ : 0<ρ) (hbr : ρ≤b/2) (ε : CauchyD8CircleRayPiece→ℝ) (τ : ℝ)
    (i : CauchyD8CircleRayPiece) (hε : ε i≠0) (hτ : τ≠0) :
    ∀ᵐ s ∂volume.restrict (d8CRSupport ρ i), ∀ᶠ h in 𝓝[>] (0:ℝ),
      d8CRPhysicalNormalPoint a b ρ ε τ h i s∉
        ⋃ j, (d8CRAnalyticSource a b hρ j).closedSource := by
  let A := d8CRAnalyticSource a b hρ
  have hS (j) : (A j).support=d8CRSupport ρ j := d8CRAnalyticSource_support a b hρ j
  have hP (j) : (A j).point=d8CRPoint a b ρ j := d8CRAnalyticSource_point a b hρ j
  have hV (j) : (A j).tangent=d8CRVel ρ j := d8CRAnalyticSource_tangent a b hρ j
  have hD : ∀ᵐ s ∂volume.restrict (A i).support,
      ∀ h : ℝ, h≠0 → (A i).point s+(h:ℂ)*I*(A i).tangent s∉(A i).closedSource := by
    filter_upwards [ae_restrict_mem (A i).support_measurable] with s hs
    intro h hh
    rcases i with ⟨p,k⟩ | p
    · have hData : CauchyArcData (A (.inl (p,k))).point (A (.inl (p,k))).tangent
          ρ⁻¹ (d8OctantWidth ρ) := by
        rw [hP,hV]
        exact d8Octant_shortData a b hρ p k
      have hR : (A (.inl (p,k))).support⊆Icc 0 (d8OctantWidth ρ) := by
        rw [hS]
      exact (A (.inl (p,k))).normal_shortArc_miss hData hR (fun _ _ => rfl) (fun _ _ => rfl) hs hh
    · have hu : d8CircleRadial p≠0 := norm_ne_zero_iff.mp (by rw [d8CircleRadial_unit]; norm_num)
      apply (A (.inr p)).normal_affine_miss hu hh ?_ ?_
      · intro t _
        rw [hP]
        exact cauchyCircleOutRay_sub (d8CircleCenter a b p) (d8CircleRadial p) ρ s t
      · rw [hV]
  have hG (j) (hj : j≠i) : ∀ᵐ s ∂volume.restrict (A i).support,
      ∃ δ>0, ∀ t∈(A j).support, δ≤‖(A j).point t-(A i).point s‖ := by
    rw [hS i,← d8CRInterior_ae ρ i]
    filter_upwards [ae_restrict_mem (d8CRInterior_measurable ρ i)] with s hs
    obtain ⟨δ,hδ,hgap⟩ := d8CR_offdiag_closedSource_gap a hρ hbr (Ne.symm hj) hs
    exact ⟨δ,hδ,fun t ht => by rw [hP,hP]; exact hgap t (subset_closure ((hS j) ▸ ht))⟩
  have H := cauchyFiniteSources_normal_eventuallyOffContour_of_gap A ε τ i hε hτ hD hG
  rw [hS i] at H
  simpa only [hP,hV,d8CRPhysicalNormalPoint,A] using H

/-- Upward traversal uses ε=-1 in the lower outward coordinate.
Both rays then displace by −τh horizontally: left is west on both,
right is east on both. -/
theorem d8CRPhysicalNormalPoint_upward_ray (a b ρ τ h s : ℝ)
    (ε : CauchyD8CircleRayPiece→ℝ) (p : Bool)
    (hε : ε (.inr p) = if p then 1 else -1) :
    d8CRPhysicalNormalPoint a b ρ ε τ h (.inr p) s =
      d8CircleRay a b ρ p s - ((τ*h:ℝ):ℂ) := by
  cases p <;> simp only [d8CRPhysicalNormalPoint,d8CRPoint,d8CRVel,d8CircleRadial,hε,ite_true,
    ite_false,Bool.false_eq_true,one_mul,neg_mul,ofReal_neg,ofReal_mul,sub_eq_add_neg]
  · ring_nf
    rw [I_sq]
    ring
  · ring_nf
    rw [I_sq]
    ring

end

end Nuttall.DeficitI
