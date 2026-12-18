import Nuttall.DeficitIActualInternalAiryAxisClippedParam
import Nuttall.DeficitIActualNativeObliqueCollarFiniteStationary
import Nuttall.DeficitICauchyActualInternalAirySectorInterfaces

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar
noncomputable section

def actualInternalAiryDirection (j : Bool ⊕ Bool) : ℂ :=
  Sum.elim (fun t : Bool => if t then 1 else -1) cauchyAiryLensDirection j

private theorem actualInternalAiryDirection_unit (j : Bool ⊕ Bool) :
    ‖actualInternalAiryDirection j‖ = 1 := by
  cases j with
  | inl k => cases k <;> simp [actualInternalAiryDirection]
  | inr k => exact cauchyAiryLensDirection_unit k

/-- The actual four clipped model trajectories at an endpoint admit
one finite set of endpoint/critical physical heights. The chart is
the same Z of the stopped native frame, and the exact clipped radius
of each artificial trajectory is the first circle contact. -/
theorem actual_internalAiry_finite_critical_and_endpoint_heights
    (E : CauchyLensEndpointAssemblyData) (Q : Scales)
    {L : ℂ→ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip L Q.R Q.S dlo dhi Q.K)
    (hZ : E.chart.Z=D.Z) (hRadius : E.chart.R=Q.S)
    (hdhi : 0 < dhi) (hC : 2*dhi ≤ Q.C₁)
    (hCut : Q.C₁*E.ρ < Q.S)
    (hSeed : ∀ k : Bool, ∃ r : ℝ, r∈Ioo (-E.chart.R) E.chart.R ∧
      (E.chart.velocity k r).im≠0) :
    ∃ exit : (Bool⊕Bool)→ℝ, ∃ H : Set ℝ,
      H.Finite ∧
      (∀ j, exit j∈Ioo 0 (Q.C₁*E.ρ) ∧
        (D.Z (actualInternalAiryDirection j*(exit j:ℂ))).im∈H ∧
        d8InternalAiryUnitAxis D (actualInternalAiryDirection j) Q.C₁ E.ρ =
          (fun t : ℝ => D.Z (actualInternalAiryDirection j*(t:ℂ))) '' Icc 0 (exit j)) ∧
      E.chart.tip.im∈H ∧
      (∀ (k : Bool) t, t∈Icc 0 (exit (Sum.inr k)) → (E.chart.velocity k t).im=0 →
        (E.chart.point k t).im∈H) ∧
      (∀ (k : Bool) t, t∈Icc 0 (exit (Sum.inr k)) →
        HasDerivAt (fun x : ℝ => (D.Z (actualInternalAiryDirection (Sum.inr k)*(x:ℂ))).im)
          ((E.chart.velocity k t).im) t) := by
  classical
  have hClip (j : Bool⊕Bool) := actual_internalAiry_unitAxis_exact_parameter_clip D
    (actualInternalAiryDirection j) (actualInternalAiryDirection_unit j)
    E.ρ_pos hdhi hC hCut.le
  choose exit hExit hSphere hImage using hClip
  let K (b : Bool) := {t∈Icc 0 (exit (Sum.inr b)) | (E.chart.velocity b t).im=0}
  let φ (j : Bool⊕Bool) := (D.Z (actualInternalAiryDirection j*(exit j:ℂ))).im
  let H := ({E.chart.tip.im} : Set ℝ) ∪ range φ ∪
    ⋃ k : Bool, (fun t => (E.chart.point k t).im) '' K k
  have hm (j : Bool) : Icc 0 (exit (Sum.inr j))⊆Ioo (-E.chart.R) E.chart.R := by
    intro t ht
    rw [hRadius]
    have hS : 0 < Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
    exact ⟨(neg_lt_zero.mpr hS).trans_le ht.1,
      ht.2.trans_lt ((hExit (Sum.inr j)).2.trans hCut)⟩
  have hK (b : Bool) : ((fun t => (E.chart.point b t).im) '' K b).Finite := by
    obtain ⟨t,ht,hv⟩ := hSeed b
    exact (actual_oblique_chart_compact_finite_stationary_heights_of_anchor E.chart b (hm b) ht hv).2
  have hFin : H.Finite := ((finite_singleton _).union (finite_range _)).union (finite_iUnion hK)
  have hTip : E.chart.tip.im∈H := Or.inl (Or.inl (mem_singleton _))
  refine ⟨exit,H,hFin,?_,hTip,?_,?_⟩
  · intro j
    exact ⟨hExit j,Or.inl (Or.inr ⟨j,rfl⟩),hImage j⟩
  · intro k t ht hv
    exact Or.inr (mem_iUnion_of_mem k ⟨t,⟨ht,hv⟩,rfl⟩)
  · intro k t ht
    let v := cauchyAiryLensDirection k
    have hModel : v*(t:ℂ)∈closedBall (0:ℂ) E.chart.R := by
      rw [mem_closedBall,dist_zero_right,Complex.norm_mul,cauchyAiryLensDirection_unit,one_mul,
        Complex.norm_of_nonneg ht.1,hRadius]
      exact ht.2.trans ((hExit (Sum.inr k)).2.le.trans hCut.le)
    have hLin : HasDerivAt (fun x : ℝ => v*(x:ℂ)) v t := by
      have hc : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t :=
        Complex.ofRealCLM.hasFDerivAt.hasDerivAt
      simpa only [mul_one] using hc.const_mul v
    have hZ' : HasDerivAt (fun x : ℝ => E.chart.Z (v*(x:ℂ))) (E.chart.velocity k t) t := by
      have h := (E.chart.deriv _ hModel).scomp t hLin
      change HasDerivAt (fun x : ℝ => E.chart.Z (v*(x:ℂ))) (E.chart.W (v*(t:ℂ))*v) t
      simpa only [Function.comp_def,smul_eq_mul,mul_comm] using h
    have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hZ'
    simpa only [Function.comp_def,Complex.imCLM_apply,hZ,actualInternalAiryDirection,Sum.elim_inr,v] using hi

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_internalAiry_finite_critical_and_endpoint_heights
