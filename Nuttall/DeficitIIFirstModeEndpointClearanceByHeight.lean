import Nuttall.DeficitIIFirstModeNegativeAxisHeightMargin
import Nuttall.DeficitILensActualEndpointSupport

namespace Nuttall.DeficitII
open Complex Set Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot LensCommonCollar
noncomputable section

/-- On the full signed chart disk, a slit-model point that lies before
the final inward height cannot be on the physical K. This avoids
requiring the entire bank to fit in the much smaller graph collar. -/
theorem firstMode_endpoint_slit_image_avoids_cut_before_axis_end
    (Q : Scales) (tip : Bool) {a b : ℝ} {χ : ℝ → ℝ}
    {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    (C : Chart Q (cartPoint a (if tip then b else -b)) F F₁ F₂ Z Z₁ (if tip then 1 else -1))
    (hK : ∀ t∈Icc 0 Q.S, Z (-(t:ℂ))∈curvedCut b χ)
    (P : Set ℂ)
    (hP : P ⊆ closedBall (0:ℂ) Q.S ∩ Complex.slitPlane)
    (hBefore : ∀ l ∈ P, (-(if tip then (1:ℝ) else -1))*(Z l).im <
      (-(if tip then (1:ℝ) else -1))*(Z (-(Q.S:ℂ))).im) :
    Disjoint (Z '' P) (curvedCut b χ) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨l,hl,rfl⟩ hz
  let A := cartPoint a (if tip then b else -b)
  let σ : ℝ := if tip then 1 else -1
  have hS : 0 < Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  obtain ⟨hDisk,hSlit⟩ := hP hl
  have hAxis (t : ℝ) (ht : t∈Icc 0 Q.S) (he : Z (-(t:ℂ))=Z l) : False := by
    have hh : -(t:ℂ) ∈ closedBall (0:ℂ) Q.S := by
      simpa only [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht.1] using ht.2
    have hEq : l = -(t:ℂ) :=
      (C.right l hDisk).symm.trans ((congrArg F he).symm.trans (C.right _ hh))
    rw [hEq] at hSlit
    exact (Complex.mem_slitPlane_iff.mp hSlit).elim
      (fun h => by simp only [Complex.neg_re,Complex.ofReal_re] at h; linarith only [h,ht.1])
      (fun h => by simp at h)
  have hDom : (Z l).im∈Icc (-b) b := hz.1
  by_cases hEq : (Z l).im=A.im
  · have hK0 := (hK 0 ⟨le_rfl,hS.le⟩).2
    rw [Complex.ofReal_zero,neg_zero,C.zero] at hK0
    have hZ : Z l=A := Complex.ext (hz.2.trans ((congrArg χ hEq).trans hK0.symm)) hEq
    exact hAxis 0 ⟨le_rfl,hS.le⟩ (by simpa only [Complex.ofReal_zero,neg_zero,C.zero] using hZ.symm)
  · have hAfter : (-σ)*A.im < (-σ)*(Z l).im := by
      cases tip
      · have hb' : (Z l).im ≠ -b := by simpa [A,cartPoint_im] using hEq
        have hlt : -b < (Z l).im := lt_of_le_of_ne hDom.1 (Ne.symm hb')
        simpa [σ,A,cartPoint_im] using hlt
      · have hb' : (Z l).im ≠ b := by simpa [A,cartPoint_im] using hEq
        have hlt : (Z l).im < b := lt_of_le_of_ne hDom.2 hb'
        simpa [σ,A,cartPoint_im,neg_lt_neg_iff] using hlt
    obtain ⟨t,ht,he,_⟩ := C.actual_cut_lifts_between_endpoint_heights hS le_rfl hK hz hAfter (hBefore l hl)
    exact hAxis t ⟨ht.1.le,ht.2.le⟩ he

end
end Nuttall.DeficitII
