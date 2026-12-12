import Nuttall.DeficitIActualOutgoingVerticalChartRadiusSq
import Nuttall.DeficitILensActualCircleExitWedge
import Nuttall.DeficitIPhysicalUpperPolarWedgeCoverage

namespace Nuttall.DeficitI
open Complex Set Filter Metric LensCommonCollar LensHorizontalOverlap
open scoped Topology ComplexConjugate
noncomputable section

set_option maxHeartbeats 2200000 in
/-- Use the checked local polar comparison at the *unique* physical
same-radius reference. The actual wedge quantifies over its whole
(0,2ρ) ray, not just the old local reference interval. -/
theorem actual_upper_sameRadius_exit_wedge_eq_west_near_outgoing_vertical
    {Q : Scales} {A : ℂ} {L F F₁ F₂ : ℂ → ℂ} {dlo dhi ρ μ t₀ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ 1)
    (hdhi : 0<dhi) (ht₀ : t₀∈Ioo 0 ρ)
    (hR : 2*ρ≤Q.R) (hS : Q.U*(2*ρ)≤Q.S)
    (hSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hμ : 0<μ) (hAxis : μ*‖D.Z₁ 0‖≤(-D.Z₁ 0).re)
    (hAngle : Q.K*(2*ρ)<μ/Q.V) :
    let W := fun t : ℝ => A+t•I
    let w := W t₀
    ∀ᶠ z in 𝓝 w, physicalSameRadiusExitWedge F A I 1 (2*ρ) z ↔ z.re<A.re := by
  intro W w
  let g := fun t : ℝ => F (W t)
  have hρ : 0<ρ := ht₀.1.trans ht₀.2
  have ht : t₀∈Ioo 0 (2*ρ) := ⟨ht₀.1,by linarith only [ht₀.2,hρ]⟩
  have hC : Chart Q A F F₁ F₂ D.Z D.Z₁ (sideSign true) := C
  have hPacket := actual_outgoing_vertical_chart_regular_radius_packet hC hρ hR hS hμ hAxis hAngle t₀ ht
  have hG₀ : g t₀∈ball (0:ℂ) Q.S ∧ 0<(g t₀).re ∧ (g t₀).im<0 ∧
      D.Z (g t₀)=w ∧ 0<(D.Z₁ (g t₀)*g t₀).im ∧
      (∀ᶠ t : ℝ in 𝓝 t₀, ContinuousAt g t ∧ D.Z (g t)=W t ∧
        ∃ c>0, HasDerivAt (fun v => Complex.normSq (g v)) c t) := by
    simpa only [g,w,W,sideSign,if_true,one_mul,Complex.real_smul] using hPacket
  have hRe (t : ℝ) : (W t).re=A.re := by
    simp [W,Complex.real_smul,Complex.add_re,Complex.mul_re]
  have hActual : ∀ᶠ t in 𝓝 t₀, ContinuousAt g t ∧ (D.Z (g t)).re=A.re ∧
      ∃ c>0, HasDerivAt (fun v => Complex.normSq (g v)) c t := by
    filter_upwards [hG₀.2.2.2.2.2] with t ht
    exact ⟨ht.1,(congrArg Complex.re ht.2.1).trans (hRe t),ht.2.2⟩
  obtain ⟨tL,tR,htLR,hPolar⟩ := physical_upper_polar_wedge_eq_west_near
    D hG₀.1 hG₀.2.1 hG₀.2.2.1 hG₀.2.2.2.2.1 hActual
  have hw : ‖w-A‖=t₀ := by
    change ‖A+t₀•I-A‖=t₀
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht₀.1,Complex.norm_I,mul_one]
  obtain ⟨τ,hτ,hRef⟩ := actual_circle_continuous_same_radius_anchor D C hdhi ht₀.1
    (by linarith only [ht₀.2,hR])
    ((mul_le_mul_of_nonneg_left (by linarith only [ht₀.2] : 2*t₀≤2*ρ) Q.U_pos.le).trans hS)
    ((mul_le_mul_of_nonneg_left (by linarith only [ht₀.2] : 2*t₀≤2*ρ) Q.K_nonneg).trans hSmall)
    Complex.norm_I hw
  have hMono : StrictMonoOn (fun t : ℝ => ‖F (W t)‖) (Icc 0 (2*ρ)) :=
    actual_forward_ray_radius_strictMono D C hdhi Complex.norm_I (by positivity) hR hSmall
  have hRef' : ∀ᶠ z : ℂ in 𝓝 w, τ z∈Ioo 0 (2*ρ) ∧ ‖g (τ z)‖=‖F z‖ :=
    hRef.mono (fun z hz => ⟨⟨hz.1.1,hz.1.2.trans (by linarith only [ht₀.2])⟩,hz.2⟩)
  have hRef₀ := hRef'.self_of_nhds
  have hτ₀ : τ w=t₀ := hMono.injOn (Ioo_subset_Icc_self hRef₀.1)
    (Ioo_subset_Icc_self ht) hRef₀.2
  have hRefLR : ∀ᶠ z : ℂ in 𝓝 w, τ z∈Ioo tL tR := hτ.eventually
    (by rw [hτ₀]; exact Ioo_mem_nhds htLR.1 htLR.2)
  have hwR : w∈ball A Q.R := by
    rw [mem_ball,dist_eq_norm,hw]
    linarith only [ht₀.2,hρ,hR]
  have hF : ContinuousAt F w := (C.forward _ (ball_subset_closedBall hwR)).1.continuousAt
  have hLocal : ∀ᶠ z : ℂ in 𝓝 w,
      ∀ t∈Ioo tL tR, Complex.normSq (g t)=Complex.normSq (F z) →
        ((g t).arg < (F z).arg ∧ (F z).arg < 0 ↔ (D.Z (F z)).re<A.re) := by
    have h := hF.eventually hPolar
    exact h.mono (fun _ hz => hz.2)
  have hInv : ∀ᶠ z : ℂ in 𝓝 w, D.Z (F z)=z := by
    have hz : ∀ᶠ z : ℂ in 𝓝 w, z∈ball A Q.R := isOpen_ball.mem_nhds hwR
    have hFz : ∀ᶠ z : ℂ in 𝓝 w, F z∈ball (0:ℂ) Q.S :=
      hF.eventually (isOpen_ball.mem_nhds (show F w∈ball (0:ℂ) Q.S from hG₀.1))
    filter_upwards [hz,hFz] with z h₁ h₂
    exact C.left z (ball_subset_closedBall h₁) (ball_subset_closedBall h₂)
  filter_upwards [hRef',hRefLR,hLocal,hInv] with z hRefz hLR hLoc hIz
  have hRad : Complex.normSq (g (τ z))=Complex.normSq (F z) := by
    rw [←Complex.sq_norm,←Complex.sq_norm,hRefz.2]
  have hCmp := hLoc (τ z) hLR hRad
  rw [hIz] at hCmp
  constructor
  · rintro ⟨t,ht',hrad,hα,hβ⟩
    have he : t=τ z := hMono.injOn (Ioo_subset_Icc_self ht')
      (Ioo_subset_Icc_self hRefz.1) (hrad.trans hRefz.2.symm)
    rw [he] at hα
    exact hCmp.mp (by simpa only [g,W,one_mul] using And.intro hα hβ)
  · intro h
    have hh := hCmp.mpr h
    exact ⟨τ z,hRefz.1,hRefz.2,by simpa only [g,W,one_mul] using hh.1,
      by simpa only [one_mul] using hh.2⟩


/-- Reflection preserves the literal signed exit-wedge decision at
the lower outgoing vertical, using the same forward chart on the
admitted ray and near the center. The positive model real part
avoids the exceptional principal-argument value π. -/
theorem actual_lower_sameRadius_exit_wedge_eq_west_of_forward_reflection
    {A w : ℂ} {Fupper Flower : ℂ → ℂ} {ρ : ℝ}
    (hWest : ∀ᶠ z in 𝓝 w,
      physicalSameRadiusExitWedge Fupper A I 1 (2*ρ) z ↔ z.re<A.re)
    (hForward : ∀ᶠ z in 𝓝 (conj w), Flower z=conj (Fupper (conj z)))
    (hRay : ∀ t∈Ioo 0 (2*ρ),
      Flower (conj A+t•(-I))=conj (Fupper (A+t•I)))
    (hPos : ∀ᶠ z in 𝓝 w, 0<(Fupper z).re)
    (hRayPos : ∀ t∈Ioo 0 (2*ρ), 0<(Fupper (A+t•I)).re) :
    ∀ᶠ z in 𝓝 (conj w), physicalSameRadiusExitWedge Flower (conj A) (-I) (-1) (2*ρ) z ↔
      z.re<(conj A).re := by
  have hArg (z : ℂ) (hz : 0<z.re) : (conj z).arg = -z.arg := by
    have hN : z.arg ≠ Real.pi := by
      intro he
      have h := (abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hz.le)).2
      rw [he] at h
      linarith only [h,Real.pi_pos]
    rw [Complex.arg_conj,if_neg hN]
  have hConj : Tendsto conj (𝓝 (conj w)) (𝓝 w) := by
    simpa only [Complex.conj_conj] using (Complex.continuous_conj.continuousAt
      (x:=conj w)).tendsto
  filter_upwards [hConj.eventually hWest,hConj.eventually hPos,hForward] with z hz hp hf
  have hOther : physicalSameRadiusExitWedge Flower (conj A) (-I) (-1) (2*ρ) z ↔
      physicalSameRadiusExitWedge Fupper A I 1 (2*ρ) (conj z) := by
    constructor
    · rintro ⟨t,ht,hrad,hα,hβ⟩
      rw [hRay t ht,hf,Complex.norm_conj,Complex.norm_conj] at hrad
      rw [hRay t ht,hf,hArg _ (hRayPos t ht),hArg _ hp] at hα
      rw [hf,hArg _ hp] at hβ
      exact ⟨t,ht,hrad,by simpa only [neg_one_mul,neg_neg,one_mul] using hα,
        by simpa only [neg_one_mul,neg_neg,one_mul] using hβ⟩
    · rintro ⟨t,ht,hrad,hα,hβ⟩
      refine ⟨t,ht,?_,?_,?_⟩
      · rw [hRay t ht,hf,Complex.norm_conj,Complex.norm_conj]; exact hrad
      · rw [hRay t ht,hf,hArg _ (hRayPos t ht),hArg _ hp]
        simpa only [neg_one_mul,neg_neg,one_mul] using hα
      · rw [hf,hArg _ hp]
        simpa only [neg_one_mul,neg_neg,one_mul] using hβ
  exact hOther.trans (by simpa only [Complex.conj_re] using hz)

end
end Nuttall.DeficitI
