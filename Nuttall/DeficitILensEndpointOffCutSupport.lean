import Nuttall.DeficitIRightStripGlobalGraphEnds
import Nuttall.DeficitICurvedRoot

/-!
Off-cut part of the physical C44 support adapter.  The same retained
inverse supplies both the point on the support and the inward graph
at the corresponding depth.  No bank sign or exclusion of the cut
is assumed, and neither the collar anchor nor branch transport is
an import.
-/

namespace Nuttall.DeficitI.LensEndpointOffCutSupport

open Complex Set Metric
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot

noncomputable section

set_option autoImplicit false

/-- The off-cut contradiction with all geometric inputs named
explicitly. Every model point retains the same explicit D, G and forward chart. -/
theorem actual_chart_support_avoids_cut_of_radius
    {b σ r s dlo dhi K T mx my V Acc depth radius : ℝ}
    {A : ℂ} {L : ℂ→ℂ} {χ : ℝ→ℝ} {γ v₁ v₂ : ℝ→ℂ} {P : Set ℂ}
    (D : PhysicalEndpointInverseCertificate A L r s dlo dhi K)
    (G : PhysicalInwardGraphCertificate γ v₁ v₂ A σ T mx my V Acc)
    (hσ : σ=1 ∨ σ= -1) (hAIm : A.im=σ*b)
    (hs : 0<s) (hden : 0<(8/9:ℝ)*dlo)
    (hDepthG : depth≤my*(T/2)) (hRadius : radius≤s) (hDepthV : radius/((8/9:ℝ)*dlo)≤depth)
    (hχ : ∀ y∈Icc 0 depth, G.X y=χ (A.im-σ*y))
    (hChart : ∀ y∈Icc 0 (my*(T/2)), L (γ (G.index y)-A)= -(G.index y:ℂ))
    (hP : P⊆closedBall (0:ℂ) radius ∩ Complex.slitPlane)
    (l : ℂ) (hl : l∈P) :
    D.Z l∉curvedCut b χ ∧ ‖D.Z l-A‖≤depth := by
  obtain ⟨hlDisk,hlSlit⟩ := hP hl
  let z := D.Z l
  have hlDiskS : l∈closedBall (0:ℂ) s := by
    rw [mem_closedBall] at hlDisk ⊢
    exact hlDisk.trans hRadius
  have hzNorm : ‖z-A‖≤depth := by
    have hlNorm : ‖l‖≤radius := by simpa only [mem_closedBall,dist_zero_right] using hlDisk
    have h := (D.distortion 0 (mem_closedBall_self hs.le) l hlDiskS).2
    rw [D.zero,sub_zero] at h
    exact h.trans ((div_le_div_of_nonneg_right hlNorm hden.le).trans hDepthV)
  refine ⟨?_,hzNorm⟩
  intro hk
  change z.im∈Icc (-b) b ∧ z.re=χ z.im at hk
  have hσsq : σ*σ=1 := by rcases hσ with e|e <;> rw [e] <;> norm_num
  have hσabs : |σ|=1 := by rcases hσ with e|e <;> simp [e]
  let y := σ*(A.im-z.im)
  have hy₀ : 0≤y := by
    dsimp only [y]
    rw [hAIm]
    rcases hσ with e|e <;> rw [e] <;> linarith only [hk.1.1,hk.1.2]
  have hyD : y≤depth := by
    calc
      y ≤ |y| := le_abs_self _
      _ = |z.im-A.im| := by
        change |σ*(A.im-z.im)|=|z.im-A.im|
        rw [abs_mul,hσabs,one_mul,abs_sub_comm]
      _ ≤ ‖z-A‖ := by simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z-A)
      _ ≤ depth := hzNorm
  have hy : y∈Icc 0 depth := ⟨hy₀,hyD⟩
  have hyG : y∈Icc 0 (my*(T/2)) := ⟨hy₀,hyD.trans hDepthG⟩
  have hyId : A.im-σ*y=z.im := by
    dsimp only [y]
    rw [←mul_assoc,hσsq,one_mul]
    ring
  have hGχ : G.X y=χ z.im := (hχ y hy).trans (congrArg χ hyId)
  have hzEq : γ (G.index y)=z := by
    calc
      γ (G.index y) = (G.X y:ℂ)+((A.im-σ*y:ℝ):ℂ)*I := G.point y hyG
      _ = z := by
        apply Complex.ext
        · simpa only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
            Complex.ofReal_im,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero] using
            hGχ.trans hk.2.symm
        · simp [Complex.mul_im,hyId]
  have hAxisEq : L (γ (G.index y)-A)=L (z-A) :=
    congrArg (fun w : ℂ => L (w-A)) hzEq
  have hlEq : l= -(G.index y:ℂ) :=
    (D.right l hlDiskS).2.symm.trans (hAxisEq.symm.trans (hChart y hyG))
  have hIndex : 0≤G.index y := (G.index_mem y hyG).1
  have hlRe : l.re= -G.index y := by
    simpa only [Complex.neg_re,Complex.ofReal_re] using congrArg Complex.re hlEq
  have hlIm : l.im=0 := by
    simpa only [Complex.neg_im,Complex.ofReal_im,neg_zero] using congrArg Complex.im hlEq
  exact (Complex.mem_slitPlane_iff.1 hlSlit).elim
    (not_lt_of_ge (hlRe.le.trans (neg_nonpos.mpr hIndex))) (fun hn => hn hlIm)

/-- Specialization to the whole inverse disk; the original interface is retained. -/
theorem actual_chart_support_avoids_cut
    {b σ r s dlo dhi K T mx my V Acc depth : ℝ}
    {A : ℂ} {L : ℂ→ℂ} {χ : ℝ→ℝ} {γ v₁ v₂ : ℝ→ℂ} {P : Set ℂ}
    (D : PhysicalEndpointInverseCertificate A L r s dlo dhi K)
    (G : PhysicalInwardGraphCertificate γ v₁ v₂ A σ T mx my V Acc)
    (hσ : σ=1 ∨ σ= -1) (hAIm : A.im=σ*b)
    (hs : 0<s) (hden : 0<(8/9:ℝ)*dlo)
    (hDepthG : depth≤my*(T/2)) (hDepthV : s/((8/9:ℝ)*dlo)≤depth)
    (hχ : ∀ y∈Icc 0 depth, G.X y=χ (A.im-σ*y))
    (hChart : ∀ y∈Icc 0 (my*(T/2)), L (γ (G.index y)-A)= -(G.index y:ℂ))
    (hP : P⊆closedBall (0:ℂ) s ∩ Complex.slitPlane)
    (l : ℂ) (hl : l∈P) :
    D.Z l∉curvedCut b χ ∧ ‖D.Z l-A‖≤depth :=
  actual_chart_support_avoids_cut_of_radius D G hσ hAIm hs hden hDepthG le_rfl
    hDepthV hχ hChart hP l hl

end

#print axioms Nuttall.DeficitI.LensEndpointOffCutSupport.actual_chart_support_avoids_cut

end Nuttall.DeficitI.LensEndpointOffCutSupport
