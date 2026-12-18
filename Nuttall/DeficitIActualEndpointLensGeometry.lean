import Nuttall.DeficitILensActualEndpointSupport
import Nuttall.DeficitIPhysicalCutClearance
import Nuttall.DeficitIPhysicalChartQuantitativeInverse

/-! Metric clearance of the actual three-piece endpoint support, on
the same physical inverse and negative axis. Ray clearance starts at
the actual first physical exit; transition and horizontal clearances
use the exact lower distortion. -/
namespace Nuttall.DeficitI.ActualEndpointLensGeometry

open Complex Metric Set
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.LensEndpointAngles
open Nuttall.DeficitI.LensActualEndpointSupport

noncomputable section

private theorem recovery_endpoint_eq_cart (a b σ : ℝ) :
    endpointPoint a b σ = cartPoint a (σ*b) := by
  apply Complex.ext <;> simp [endpointPoint,cartPoint,Complex.mul_re,Complex.mul_im]

private theorem recovery_ray_norm (upper : Bool) {r : ℝ} (hr : 0≤r) :
    ‖lensRay upper r‖=r := by
  rw [lensRay,lensRayDir,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
    Complex.norm_of_nonneg hr]

private theorem recovery_transition_norm (ρ c₁ C₁ : ℝ) (upper : Bool)
    {r : ℝ} (hr : 0≤r) :
    ‖lensTransition ρ c₁ C₁ upper r‖=r :=
  lensPoint_norm r upper _ hr

private theorem recovery_horizontal_norm (m r : ℝ) (upper : Bool)
    (hm : 0≤m) (hmr : m<r) : ‖lensHorizontal m upper r‖=r := by
  rw [←lensBeta_polar_eq_horizontal m r upper hm hmr]
  exact lensPoint_norm r upper _ (lt_of_le_of_lt hm hmr).le

set_option maxHeartbeats 1400000 in
/-- The exact interface for the pointwise endpoint B43 application.
The short ray and transition use their physical tip as a tube witness;
the outer horizontal uses the negative-real projection on the same inverse.
The opposite-tip estimate only uses the bound V*s≤b. -/
theorem endpoint_support_point_tube_and_tip_distances
    {a b σ ρ c₁ C₁ rExit rEnd r s dlo dhi K M : ℝ} {χ : ℝ → ℝ}
    {L : ℂ → ℂ} (upper : Bool)
    (hσ : σ=1 ∨ σ= -1) (hρ : 0<ρ) (hρb : ρ≤b)
    (hc₁ : 0<c₁) (hC₁ : 0<C₁) (hsmall : 2*c₁≤C₁)
    (hExit₀ : 0<rExit) (hExit : rExit≤C₁*ρ) (hEnd : 2*(C₁*ρ)≤rEnd)
    (hEndS : rEnd≤s) (hdlo : 0<dlo) (hdhi : 0<dhi)
    (hU : (10/9:ℝ)*dhi≤C₁) (hYS : ((8/9:ℝ)*dlo)⁻¹*s≤b)
    (hM : 2*((8/9:ℝ)*dlo)⁻¹*C₁<M) :
    let A := endpointPoint a b σ
    let P := modelSupport ρ c₁ C₁ rExit rEnd upper
    ∀ D : PhysicalEndpointInverseCertificate A L r s dlo dhi K,
      (∀ t∈Icc 0 s, D.Z (-(t:ℂ))∈curvedCut b χ) →
      (∀ l∈P, D.Z l∉curvedCut b χ) →
      ‖D.Z (lensRay upper rExit)-A‖=ρ →
      (∀ t∈Icc 0 s, rExit<t → ρ<‖D.Z (lensRay upper t)-A‖) →
      ∀ l∈P, let w := D.Z l
        w∈physicalCutTube (curvedCut b χ) (M*ρ) ∧ w∉curvedCut b χ ∧
        ρ≤‖w-cartPoint a b‖ ∧ ρ≤‖w-cartPoint a (-b)‖ := by
  intro A P D hAxis hOff hCircle hAfter l hl w
  let V : ℝ := ((8/9:ℝ)*dlo)⁻¹
  let U : ℝ := (10/9:ℝ)*dhi
  have hV : 0<V := by unfold V; positivity
  have hUp : 0<U := by unfold U; positivity
  have hb : 0<b := hρ.trans_le hρb
  have hd := mul_pos hC₁ hρ
  have hd₂ : C₁*ρ≤2*(C₁*ρ) := by linarith only [hd]
  have hs : 0≤s := hExit₀.le.trans (hExit.trans (hd₂.trans (hEnd.trans hEndS)))
  have hAr : ‖l‖≤rEnd :=
    (modelSupport_slit_radius upper hρ hc₁ hC₁ hsmall hExit₀ hExit hEnd l hl).2.2
  have hld : l∈closedBall (0:ℂ) s := by
    rw [mem_closedBall,dist_zero_right]
    exact hAr.trans hEndS
  have hzero : (0:ℂ)∈closedBall 0 s := mem_closedBall_self hs
  have hDistL : ‖l‖/U ≤ ‖w-A‖ := by
    simpa only [U,w,D.zero,sub_zero] using (D.distortion 0 hzero l hld).1
  have hDistU : ‖w-A‖ ≤ V*‖l‖ := by
    simpa only [V,w,D.zero,sub_zero,div_eq_inv_mul] using (D.distortion 0 hzero l hld).2
  have hMove : ‖w-A‖≤b :=
    hDistU.trans ((mul_le_mul_of_nonneg_left (hAr.trans hEndS) hV.le).trans hYS)
  have hAin : A∈curvedCut b χ := by
    have J := hAxis 0 ⟨le_rfl,hs⟩
    simpa only [Complex.ofReal_zero,neg_zero,D.zero] using J
  have hTshort (hn : ‖l‖≤2*(C₁*ρ)) : w∈physicalCutTube (curvedCut b χ) (M*ρ) := by
    change infDist w (curvedCut b χ) < M*ρ
    apply (infDist_le_dist_of_mem (x:=w) hAin).trans_lt
    rw [dist_eq_norm]
    exact hDistU.trans_lt ((mul_le_mul_of_nonneg_left hn hV.le).trans_lt
      (by nlinarith only [mul_lt_mul_of_pos_right hM hρ]))
  have hLlong (hn : C₁*ρ≤‖l‖) : ρ≤‖w-A‖ := by
    have hstep : ρ*U≤‖l‖ := calc
      ρ*U = ((10/9:ℝ)*dhi)*ρ := by dsimp [U]; ring
      _ ≤ C₁*ρ := mul_le_mul_of_nonneg_right hU hρ.le
      _ ≤ ‖l‖ := hn
    exact ((le_div_iff₀ hUp).mpr hstep).trans hDistL
  have hlt : w∈physicalCutTube (curvedCut b χ) (M*ρ) ∧ ρ≤‖w-A‖ := by
    change l∈((lensRay upper '' Icc rExit (C₁*ρ)) ∪
      (lensTransition ρ c₁ C₁ upper '' Icc (C₁*ρ) (2*(C₁*ρ)))) ∪
        (lensHorizontal (c₁*ρ) upper '' Icc (2*(C₁*ρ)) rEnd) at hl
    rcases hl with hRT | hH
    · rcases hRT with ⟨t,ht,et⟩ | ⟨t,ht,et⟩
      · have ht₀ : 0<t := hExit₀.trans_le ht.1
        have hn : ‖l‖=t := by rw [←et,recovery_ray_norm upper ht₀.le]
        refine ⟨hTshort (hn.trans_le (ht.2.trans hd₂)),?_⟩
        rcases eq_or_lt_of_le ht.1 with ht'|ht'
        · change ρ≤‖D.Z l-A‖
          rw [←et,←ht',hCircle]
        · have htS : t∈Icc 0 s := ⟨ht₀.le,ht.2.trans (hd₂.trans (hEnd.trans hEndS))⟩
          simpa only [w,et] using (hAfter t htS ht').le
      · have hn : ‖l‖=t := by
          rw [←et,recovery_transition_norm ρ c₁ C₁ upper (hd.le.trans ht.1)]
        exact ⟨hTshort (hn.trans_le ht.2),hLlong (ht.1.trans_eq hn.symm)⟩
    · obtain ⟨t,ht,et⟩ := hH
      have hm := mul_pos hc₁ hρ
      have hmC := mul_le_mul_of_nonneg_right hsmall hρ.le
      have hmt : c₁*ρ<t := by nlinarith only [hm,hmC,ht.1]
      have hn : ‖l‖=t := by rw [←et,recovery_horizontal_norm _ _ upper hm.le hmt]
      refine ⟨?_,hLlong ((hd₂.trans ht.1).trans_eq hn.symm)⟩
      have hRe : l.re≤0 := by rw [←et,lensHorizontal_re]; exact neg_nonpos.mpr (Real.sqrt_nonneg _)
      let t₀ := -l.re
      have ht₀ : 0≤t₀ := neg_nonneg.mpr hRe
      have ht₀s : t₀≤s := calc
        _ = |l.re| := (abs_of_nonpos hRe).symm
        _ ≤ ‖l‖ := Complex.abs_re_le_norm _
        _ ≤ s := hAr.trans hEndS
      let z₀ := -(t₀:ℂ)
      have hz₀ : z₀∈closedBall (0:ℂ) s := by
        rw [mem_closedBall,dist_zero_right]
        simpa only [z₀,norm_neg,Complex.norm_of_nonneg ht₀] using ht₀s
      have hzK := hAxis t₀ ⟨ht₀,ht₀s⟩
      have hzRe : z₀ = (l.re:ℂ) := by simp [z₀,t₀]
      have he : l-z₀=(l.im:ℂ)*I := by
        rw [hzRe]
        apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
      have him : |l.im|=c₁*ρ := by
        rw [←et,lensHorizontal_im]
        cases upper <;> simp [lensHeight,abs_of_pos hm]
      have hnorm : ‖l-z₀‖=c₁*ρ := by rw [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,him]
      have H := (D.distortion z₀ hz₀ l hld).2
      rw [div_eq_inv_mul,hnorm] at H
      have hvm : V*(c₁*ρ)<M*ρ := by
        have hcC : c₁≤2*C₁ := by linarith only [hsmall,hC₁]
        have H₁ := mul_le_mul_of_nonneg_left hcC hV.le
        have H₂ := mul_lt_mul_of_pos_right hM hρ
        nlinarith only [H₂,mul_le_mul_of_nonneg_right H₁ hρ.le]
      change infDist w (curvedCut b χ)<M*ρ
      exact (infDist_le_dist_of_mem hzK).trans_lt (by rw [dist_eq_norm]; exact H.trans_lt hvm)
  let Aopp := endpointPoint a b (-σ)
  have hσabs : |σ| = 1 := by rcases hσ with hs|hs <;> simp [hs]
  have hAopp : ‖A-Aopp‖=2*b := by
    have E : A-Aopp=((2*σ*b:ℝ):ℂ)*I := by
      apply Complex.ext <;>
        simp [A,Aopp,recovery_endpoint_eq_cart,cartPoint,Complex.mul_re,Complex.mul_im] <;> ring
    rw [E,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),hσabs,abs_of_pos hb,mul_one]
  have hopp : ρ≤‖w-Aopp‖ := by
    have H := norm_add_le (A-w) (w-Aopp)
    rw [show A-w+(w-Aopp)=A-Aopp by ring,hAopp,norm_sub_rev A w] at H
    linarith only [H,hMove,hρb]
  refine ⟨hlt.1,hOff l hl,?_⟩
  rcases hσ with H|H
  · exact ⟨by simpa [A,recovery_endpoint_eq_cart,H] using hlt.2,
      by simpa [Aopp,recovery_endpoint_eq_cart,H,neg_mul] using hopp⟩
  · exact ⟨by simpa [Aopp,recovery_endpoint_eq_cart,H] using hopp,
      by simpa [A,recovery_endpoint_eq_cart,H,neg_mul] using hlt.2⟩

end
end Nuttall.DeficitI.ActualEndpointLensGeometry

#print axioms Nuttall.DeficitI.ActualEndpointLensGeometry.endpoint_support_point_tube_and_tip_distances
