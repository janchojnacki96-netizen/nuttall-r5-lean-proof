import Nuttall.DeficitICauchyNativeFrameInternalContacts

/-! Actual extra model axes of the in-disk sector evaluator: both
arg=0 and the principal negative-real slit. These are clipped genuine
inverse-chart arcs, not extrapolated physical lines or a surrogate for K. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open LensEndpointAngles LensEndpointActualExit

noncomputable section
set_option autoImplicit false

def d8InternalAiryUnitAxis {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K) (u : ℂ) (C₁ ρ : ℝ) : Set ℂ :=
  ((fun t : ℝ => D.Z (u*(t:ℂ))) '' Icc 0 (C₁*ρ)) ∩ closedBall A ρ

def d8InternalAiryRealAxes {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K) (C₁ ρ : ℝ) : Set ℂ :=
  d8InternalAiryUnitAxis D 1 C₁ ρ ∪ d8InternalAiryUnitAxis D (-1) C₁ ρ

theorem d8InternalAiryOblique_eq_unitAxis
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (bank : Bool) (C₁ ρ : ℝ) :
    d8InternalAiryOblique D bank C₁ ρ = d8InternalAiryUnitAxis D (cauchyAiryLensDirection bank) C₁ ρ := by
  have he : (D.Z ∘ lensRay bank) '' Icc 0 (C₁*ρ) =
      (fun t : ℝ => D.Z (cauchyAiryLensDirection bank*(t:ℂ))) '' Icc 0 (C₁*ρ) :=
    Set.image_congr (fun t _ => congrArg D.Z (airyDirection_mul_eq_lensRay bank t).symm)
  exact congrArg (fun X : Set ℂ => X ∩ closedBall A ρ) he

/-- On the true admitted physical disk every model real-axis point is on
one of its two literal clipped inverse arcs. This includes exactly zero
at the physical tip; no branch value is claimed there. -/
theorem d8ActualRealModelAxes_admission
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (hρ : 0<ρ) (hdhi : 0<dhi) (hC : 2*dhi≤C₁)
    (hR : ρ≤r) (hS : 0≤S) {z : ℂ} (hz : z∈closedBall A ρ)
    (hm : L (z-A)∈closedBall (0:ℂ) S) (hIm : (L (z-A)).im=0) :
    z∈d8InternalAiryRealAxes D C₁ ρ := by
  let l := L (z-A)
  have hZ : D.Z l=z := D.left z (mem_closedBall.mpr ((mem_closedBall.mp hz).trans hR)) hm
  have hDist := (D.distortion 0 (mem_closedBall_self hS) l hm).1
  rw [sub_zero,D.zero,hZ] at hDist
  have hDen : 0<(10/9:ℝ)*dhi := by positivity
  have hl : ‖l‖≤((10/9:ℝ)*dhi)*ρ := by
    have hz' : ‖z-A‖≤ρ := by simpa only [dist_eq_norm] using mem_closedBall.mp hz
    have H := (div_le_iff₀ hDen).mp (hDist.trans hz')
    exact H.trans_eq (mul_comm ρ ((10/9:ℝ)*dhi))
  have hl' : ‖l‖≤C₁*ρ := hl.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hdhi,hC]) hρ.le)
  have hR₀ : l=(l.re:ℂ) := by
    apply Complex.ext
    · simp
    · simpa only [Complex.ofReal_im] using hIm
  have hNorm : ‖l‖=|l.re| := by
    calc
      ‖l‖ = ‖(l.re:ℂ)‖ := congrArg norm hR₀
      _ = |l.re| := by rw [Complex.norm_real,Real.norm_eq_abs]
  have hChoose (u : ℂ) (hu : u*(‖l‖:ℂ)=l) : z∈d8InternalAiryUnitAxis D u C₁ ρ :=
    ⟨⟨‖l‖,⟨norm_nonneg l,hl'⟩,by change D.Z (u*(‖l‖:ℂ))=z; rw [hu,hZ]⟩,hz⟩
  by_cases hRe : 0≤l.re
  · left
    apply hChoose
    rw [one_mul,hNorm,abs_of_nonneg hRe]
    exact hR₀.symm
  · right
    apply hChoose
    rw [neg_one_mul,hNorm,abs_of_neg (lt_of_not_ge hRe),Complex.ofReal_neg,neg_neg]
    exact hR₀.symm

theorem d8InternalAiryUnitAxis_isCompact
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (u : ℂ) (hu : ‖u‖=1) (hCut : C₁*ρ≤S) :
    IsCompact (d8InternalAiryUnitAxis D u C₁ ρ) := by
  have hcont : ContinuousOn (fun t : ℝ => D.Z (u*(t:ℂ))) (Icc 0 (C₁*ρ)) := by
    intro t ht
    have htD : u*(t:ℂ)∈closedBall (0:ℂ) S := by
      rw [mem_closedBall,dist_zero_right,norm_mul,hu,one_mul,Complex.norm_of_nonneg ht.1]
      exact ht.2.trans hCut
    have hc : Continuous (fun t : ℝ => u*(t:ℂ)) := continuous_const.mul Complex.continuous_ofReal
    have hi : ContinuousAt (fun v : ℝ => u*(v:ℂ)) t := hc.continuousAt
    have ha : ContinuousAt D.Z (u*(t:ℂ)) := (D.analytic _ htD).continuousAt
    have hab : ContinuousAt (D.Z ∘ (fun v : ℝ => u*(v:ℂ))) t :=
      ContinuousAt.comp_of_eq ha hi rfl
    exact hab.continuousWithinAt
  exact (isCompact_Icc.image_of_continuousOn hcont).inter_right isClosed_closedBall

theorem d8InternalAiryUnitAxis_circle_singleton
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (u : ℂ) (hu : ‖u‖=1)
    (hρ : 0<ρ) (hdhi : 0<dhi) (hC : 2*dhi≤C₁) (hCut : C₁*ρ≤S) :
    ∃ t ∈ Ioo 0 (C₁*ρ),
      d8InternalAiryUnitAxis D u C₁ ρ ∩ {z : ℂ | ‖z-A‖=ρ}={D.Z (u*(t:ℂ))} := by
  have hCpos : 0<C₁ := (by positivity : 0<2*dhi).trans_le hC
  have hS : 0≤S := (mul_pos hCpos hρ).le.trans hCut
  let a := D.Z₁ 0
  have ha : 0<‖a‖ := (inv_pos.mpr hdhi).trans_le D.centerSpeedLower
  have hLin := cauchyLensRayData_of_chart hS (norm_pos_iff.mp ha) hu
    D.zero (fun w hw => (D.first w hw).1) D.relativeFirst
  have hCd : 2≤dhi⁻¹*C₁ := by
    have hh := mul_le_mul_of_nonneg_left hC (inv_nonneg.mpr hdhi.le)
    have he : dhi⁻¹*(2*dhi)=2 := by field_simp [hdhi.ne'] <;> ring
    simpa only [he] using hh
  have hCa : 2≤‖a‖*C₁ :=
    hCd.trans (mul_le_mul_of_nonneg_right D.centerSpeedLower hCpos.le)
  have hGate : 1<(7/8:ℝ)*‖a*u‖*C₁ := by
    rw [norm_mul,hu,mul_one]
    nlinarith only [hCa]
  obtain ⟨t,ht₀,ht₁,_,_,he,_,_,hUnique⟩ := hLin.first_exit hρ hCut hGate
  refine ⟨t,⟨ht₀,ht₁⟩,Set.Subset.antisymm ?_ ?_⟩
  · rintro z ⟨⟨⟨v,hv,rfl⟩,_⟩,hSphere⟩
    have hv' : v=t := hUnique v ⟨hv.1,hv.2.trans hCut⟩ hSphere
    exact mem_singleton_iff.mpr (congrArg (fun x : ℝ => D.Z (u*(x:ℂ))) hv')
  · intro z hz
    rw [mem_singleton_iff.mp hz]
    refine ⟨⟨⟨t,⟨ht₀.le,ht₁.le⟩,rfl⟩,?_⟩,he⟩
    exact mem_closedBall.mpr (by rw [dist_eq_norm]; exact he.le)

theorem d8InternalAiryRealAxes_isCompact
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K C₁ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K) (hCut : C₁*ρ≤S) :
    IsCompact (d8InternalAiryRealAxes D C₁ ρ) :=
  (d8InternalAiryUnitAxis_isCompact D 1 norm_one hCut).union
    (d8InternalAiryUnitAxis_isCompact D (-1) (by rw [norm_neg,norm_one]) hCut)

theorem CauchyLensEndpointAssemblyData.nativeFrame_realModelAxes_finite_contacts
    (E : CauchyLensEndpointAssemblyData) (p : CauchyLensEndpointPiece)
    {L : ℂ→ℂ} {r S dlo dhi K C₁ : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip L r S dlo dhi K)
    (hdhi : 0<dhi) (hC : 2*dhi≤C₁) (hCut : C₁*E.ρ≤S) :
    ((E.analyticSource p).closedSource ∩ d8InternalAiryRealAxes D C₁ E.ρ).Finite := by
  have hEach (u : ℂ) (hu : ‖u‖=1) :
      ((E.analyticSource p).closedSource ∩ d8InternalAiryUnitAxis D u C₁ E.ρ).Finite := by
    obtain ⟨t,_,h⟩ := d8InternalAiryUnitAxis_circle_singleton D u hu E.ρ_pos hdhi hC hCut
    apply (finite_singleton (D.Z (u*(t:ℂ)))).subset
    intro z hz
    rw [← h]
    have hA : ‖z-E.chart.tip‖≤E.ρ := by
      simpa only [dist_eq_norm] using mem_closedBall.mp hz.2.2
    exact ⟨hz.2,le_antisymm hA (E.nativeFrame_radius_lower p hz.1)⟩
  rw [d8InternalAiryRealAxes,inter_union_distrib_left]
  exact (hEach 1 norm_one).union (hEach (-1) (by rw [norm_neg,norm_one]))

end
end Nuttall.DeficitI
