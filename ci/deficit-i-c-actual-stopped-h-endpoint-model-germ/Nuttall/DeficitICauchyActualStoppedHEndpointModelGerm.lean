import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitILensEndpointActualExit

/-! Ambient actual stopped-H identification at an endpoint of the
same physical chart. The true forward/inverse identity gives the strict
chart guards; the two disk inequalities and the strict endpoint band
remain explicit geometric inputs. The last two lemmas produce the
strict own-disk receipts on the true collar/radial support. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter Metric
open LensCommonCollar LensEndpointAngles LensPhysicalOrientation LensEndpointActualExit LensHorizontalOverlap
open scoped Topology

set_option autoImplicit false

set_option maxHeartbeats 1300000 in
theorem d8ActualStoppedH_eventually_eq_endpointRaw_of_inverseModel
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ : Bool → ℂ→ℂ) (n p : ℕ) (a b u h R lam d ε ρ : ℝ)
    (χ : ℝ→ℝ) (c : Fin p→ℂ) (ell : ℂ) (tip : Bool)
    {Lc : ℂ→ℂ} {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate (E tip).chart.tip Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) D.Z D.Z₁ (sideSign tip))
    (hF : ∀ z, F tip z=Lc (z-(E tip).chart.tip))
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    {l : ℂ} (hl : ‖l‖<Q.S)
    (hBand : if tip then d8ActualStoppedLensSeam E Q true<(D.Z l).im
             else (D.Z l).im<d8ActualStoppedLensSeam E Q false)
    (hOut : ∀ e, (E e).ρ<‖D.Z l-(E e).chart.tip‖) :
    d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell =ᶠ[𝓝 (D.Z l)]
      (fun z => d8ActualMellinLipRawRow n p a b u h R lam d ε χ c ell
        (endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F tip z)) z) := by
  let v := D.Z l
  have hL : l∈closedBall (0:ℂ) Q.S := by
    simpa only [mem_closedBall,dist_zero_right] using hl.le
  obtain ⟨hB,hInverse⟩ := D.right l hL
  have hMetric : ‖v-(E tip).chart.tip‖<Q.R := by
    simpa only [mem_ball,dist_eq_norm] using hB
  have hModel : F tip v=l := (hF v).trans hInverse
  have hContF : ContinuousAt (F tip) v := ((C.forward v (ball_subset_closedBall hB)).1).continuousAt
  have hFS : ∀ᶠ z in 𝓝 v, ‖F tip z‖<Q.S :=
    hContF.norm.tendsto.eventually (Iio_mem_nhds (hModel.symm ▸ hl))
  have hRcont (e : Bool) : Continuous (fun z : ℂ => ‖z-(E e).chart.tip‖) :=
    (continuous_id.sub continuous_const).norm
  have hRB : ∀ᶠ z in 𝓝 v, ‖z-(E tip).chart.tip‖<Q.R :=
    (hRcont tip).continuousAt.tendsto.eventually (Iio_mem_nhds hMetric)
  have hBeyond (e : Bool) : ∀ᶠ z in 𝓝 v, (E e).ρ<‖z-(E e).chart.tip‖ :=
    (hRcont e).continuousAt.tendsto.eventually (Ioi_mem_nhds (hOut e))
  have hBandN : ∀ᶠ z : ℂ in 𝓝 v,
      if tip then d8ActualStoppedLensSeam E Q true<z.im
      else z.im<d8ActualStoppedLensSeam E Q false := by
    cases tip
    · exact Complex.continuous_im.continuousAt.tendsto.eventually (Iio_mem_nhds hBand)
    · exact Complex.continuous_im.continuousAt.tendsto.eventually (Ioi_mem_nhds hBand)
  filter_upwards [hBeyond false,hBeyond true,hBandN,hRB,hFS] with z hzL hzU hzB hzR hzS
  have hzOut (e : Bool) : (E e).ρ≤‖z-(E e).chart.tip‖ := by
    cases e
    · exact hzL.le
    · exact hzU.le
  rw [d8ActualStoppedH_outer E Q F n p a b u h R lam d ε ρ χ c ell hzOut,
    d8ActualStoppedOuterLensLabel_endpoint E Q F ρ χ tip hOrder hzB ⟨hzR,hzS⟩]

theorem actual_model_endpoint_outside_opposite_disk
    {Q : Scales} {A B l : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ b ρ : ℝ}
    (C : Chart Q A F F₁ F₂ Z Z₁ σ)
    (hTips : 2*b≤‖A-B‖) (hDepth : Q.V*Q.S≤b) (hρb : ρ<b)
    (hl : l∈closedBall (0:ℂ) Q.S) :
    ρ<‖Z l-B‖ := by
  have hS : 0≤Q.S := (Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)).le
  have H := C.distortion 0 (mem_closedBall_self hS) l hl
  rw [C.zero,sub_zero] at H
  have hL : ‖l‖≤Q.S := by simpa only [mem_closedBall,dist_zero_right] using hl
  have hA : ‖Z l-A‖≤b := H.trans ((mul_le_mul_of_nonneg_left hL Q.V_pos.le).trans hDepth)
  have hB := dist_triangle A (Z l) B
  simp only [dist_eq_norm] at hB
  rw [norm_sub_rev A (Z l)] at hB
  linarith only [hTips,hA,hB,hρb]

theorem actual_model_turn_parallel_outside_own_disk
    {Q : Scales} {A l : ℂ} {Lc : ℂ→ℂ} {dlo dhi ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A Lc Q.R Q.S dlo dhi Q.K)
    (hρ : 0<ρ) (hdhi : 0<dhi) (hC : 2*dhi≤Q.C₁)
    (hl : l∈closedBall (0:ℂ) Q.S) (hRadius : Q.C₁*ρ≤‖l‖) :
    ρ<‖D.Z l-A‖ := by
  have hS : 0≤Q.S := (Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)).le
  have hMetric := (D.distortion 0 (mem_closedBall_self hS) l hl).1
  rw [D.zero,sub_zero] at hMetric
  have hU : 0<(10/9:ℝ)*dhi := mul_pos (by norm_num) hdhi
  have hFar : ρ<‖l‖/((10/9:ℝ)*dhi) := by
    apply (lt_div_iff₀ hU).2
    calc
      _ < (2*dhi)*ρ := by nlinarith only [mul_pos hdhi hρ]
      _ ≤ Q.C₁*ρ := mul_le_mul_of_nonneg_right hC hρ.le
      _ ≤ ‖l‖ := hRadius
  exact hFar.trans_le hMetric

theorem actual_open_collar_outside_own_disk
    {Q : Scales} {A : ℂ} {Lc : ℂ→ℂ} {dlo dhi ρ rExit t : ℝ}
    (D : PhysicalEndpointInverseCertificate A Lc Q.R Q.S dlo dhi Q.K)
    (upper : Bool) (hdhi : 0<dhi) (hC : 2*dhi≤Q.C₁)
    (hρ : 0<ρ) (hCut : Q.C₁*ρ≤Q.S)
    (hExit : rExit∈Icc 0 (Q.C₁*ρ))
    (hHit : ‖D.Z (lensRay upper rExit)-A‖=ρ)
    (ht : t∈Ioo rExit (Q.C₁*ρ)) :
    ρ<‖D.Z (lensRay upper t)-A‖ := by
  obtain ⟨e,_,_,_,_,_,_,hAfter,hUnique⟩ :=
    physical_lens_ray_first_exit D upper hdhi hC hρ hCut
  have hE : rExit=e := hUnique rExit ⟨hExit.1,hExit.2.trans hCut⟩ hHit
  exact hAfter t ⟨hExit.1.trans ht.1.le,ht.2.le.trans hCut⟩ (hE ▸ ht.1)

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedH_eventually_eq_endpointRaw_of_inverseModel
#print axioms Nuttall.DeficitI.actual_model_endpoint_outside_opposite_disk
#print axioms Nuttall.DeficitI.actual_model_turn_parallel_outside_own_disk
#print axioms Nuttall.DeficitI.actual_open_collar_outside_own_disk
