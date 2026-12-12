import Nuttall.DeficitIActualNativeRayHeightBandRows


namespace Nuttall.DeficitI
open Complex Set TruncatedDeformation
noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- On an active regular band the exact affine arclength inverse of the
physical outgoing ray is positive. Its sign is the native ray sign,
not the CCW orientation of the face. -/
theorem actual_native_ray_active_height_inverse
    (E : CauchyLensEndpointAssemblyData) (tip : Bool)
    (hOut : E.o = if tip then I else -I)
    {lo hi anchor : ℝ} (ha : anchor ∈ Ioo lo hi) {H : Set ℝ}
    (hGap : Disjoint (Ioo lo hi) H) (hEvent : (E.outRay 0).im ∈ H)
    (hActive : if tip then (E.outRay 0).im ≤ anchor else anchor ≤ (E.outRay 0).im) :
    let A := E.analyticSource (Sum.inr none)
    let c := (E.outRay 0).im
    let inv : ℝ → ℝ := if tip then (fun y => y - c) else (fun y => c - y)
    ∀ y ∈ Ioo lo hi, inv y ∈ A.support ∧
      A.point (inv y) = cartPoint E.chart.tip.re y ∧
      (A.tangent (inv y)).re = 0 ∧ (A.tangent (inv y)).im ≠ 0 ∧
      HasDerivAt inv ((A.tangent (inv y)).im)⁻¹ y := by
  let c := (E.outRay 0).im
  have hc : c ∉ Ioo lo hi := fun hz => Set.disjoint_left.mp hGap hz hEvent
  intro A c' inv y hy
  have hA : A.support = Ioi (0 : ℝ) := by
    change (E.analyticSource (Sum.inr none)).support = _
    rw [E.analyticSource_support]
    rfl
  cases tip
  · have hcy : y < c := by
      have hac : anchor ≤ c := by simpa [c] using hActive
      by_contra hn
      exact hc ⟨ha.1.trans_le hac,(le_of_not_gt hn).trans_lt hy.2⟩
    have hp : inv y ∈ A.support := by
      rw [hA]
      change 0 < c-y
      linarith
    have hps : inv y ∈ E.support (Sum.inr none) :=
      E.analyticSource_support (Sum.inr none) ▸ hp
    have hPoint := E.analyticSource_point (Sum.inr none) hps
    have hVel := E.analyticSource_tangent (Sum.inr none) hps
    change A.point (inv y) = E.outRay (inv y) at hPoint
    change A.tangent (inv y) = E.o at hVel
    refine ⟨hp, hPoint.trans ?_, ?_⟩
    · apply Complex.ext
      · simp [CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,hOut,cartPoint_re,
          Complex.add_re,Complex.mul_re]
      · rw [cartPoint_im]
        change (E.outRay (c-y)).im = y
        simp [c,CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,hOut,
          Complex.add_im,Complex.mul_im] <;> ring
    · rw [hVel]
      simp only [hOut,Bool.false_eq_true,ite_false,Complex.neg_re,Complex.neg_im,
        Complex.I_re,Complex.I_im,neg_zero,inv_neg,inv_one]
      refine ⟨True.intro, neg_ne_zero.mpr one_ne_zero, ?_⟩
      change HasDerivAt (fun x : ℝ => c - x) (-1) y
      have h : HasDerivAt ((fun _ : ℝ => c) - id) (0 - 1) y :=
        (hasDerivAt_const y c).sub (hasDerivAt_id y)
      have he : ((fun _ : ℝ => c) - id) = (fun x : ℝ => c - x) := by
        funext x
        simp only [Pi.sub_apply, id_eq]
      rw [he, zero_sub] at h
      exact h
  · have hcy : c < y := by
      have hac : c ≤ anchor := by simpa [c] using hActive
      by_contra hn
      exact hc ⟨hy.1.trans_le (le_of_not_gt hn),hac.trans_lt ha.2⟩
    have hp : inv y ∈ A.support := by
      rw [hA]
      change 0 < y-c
      linarith
    have hps : inv y ∈ E.support (Sum.inr none) :=
      E.analyticSource_support (Sum.inr none) ▸ hp
    have hPoint := E.analyticSource_point (Sum.inr none) hps
    have hVel := E.analyticSource_tangent (Sum.inr none) hps
    change A.point (inv y) = E.outRay (inv y) at hPoint
    change A.tangent (inv y) = E.o at hVel
    refine ⟨hp,hPoint.trans ?_,?_⟩
    · apply Complex.ext
      · simp [CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,hOut,cartPoint_re,
          Complex.add_re,Complex.mul_re]
      · rw [cartPoint_im]
        change (E.outRay (y-c)).im = y
        simp [c,CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,hOut,
          Complex.add_im,Complex.mul_im] <;> ring
    · rw [hVel]
      simp only [hOut,ite_true,Complex.I_re,Complex.I_im,inv_one]
      refine ⟨True.intro, one_ne_zero, ?_⟩
      change HasDerivAt (fun x : ℝ => x - c) 1 y
      have h : HasDerivAt (id - (fun _ : ℝ => c)) (1 - 0) y :=
        (hasDerivAt_id y).sub (hasDerivAt_const y c)
      have he : (id - (fun _ : ℝ => c)) = (fun x : ℝ => x - c) := by
        funext x
        simp only [Pi.sub_apply, id_eq]
      rw [he, sub_zero] at h
      exact h

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_native_ray_active_height_inverse
