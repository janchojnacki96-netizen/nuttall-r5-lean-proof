import Nuttall.DeficitIPhysicalChartInwardCollar
import Nuttall.DeficitIRightStripGlobalGraphEnds
import Nuttall.DeficitICurvedRoot

/-!
The inward negative model ray lies in the actual closed physical cut.
This supplies the separate hAxis premise used by the endpoint tube
consumer.  D, its inward ray and its graph all share the same inverse.
-/
namespace Nuttall.DeficitI.LensEndpointInwardAxis

open Complex Metric Set
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot

noncomputable section

set_option autoImplicit false

/-- Convert an exact inward graph agreement into membership of the
entire certified negative model ray, including its tip. The restriction
to the inward graph is derived from the same distortion and speed
bounds, not assumed as an extra inequality on S. -/
theorem actual_inward_axis_mem_curvedCut
    {a b σ r S dlo dhi K T mx my Acc η : ℝ}
    {L : ℂ→ℂ} {χ : ℝ→ℝ}
    (D : PhysicalEndpointInverseCertificate (endpointPoint a b σ) L r S dlo dhi K)
    (ray : PhysicalInwardRayData
      (fun t => D.Z (-(t:ℂ))) (fun t => -D.Z₁ (-(t:ℂ))) (fun t => D.Z₂ (-(t:ℂ)))
      (endpointPoint a b σ) σ T mx my ((8/9:ℝ)*dlo)⁻¹ Acc)
    (G : PhysicalInwardGraphCertificate
      (fun t => D.Z (-(t:ℂ))) (fun t => -D.Z₁ (-(t:ℂ))) (fun t => D.Z₂ (-(t:ℂ)))
      (endpointPoint a b σ) σ T mx my ((8/9:ℝ)*dlo)⁻¹ Acc)
    (hSmall : ((8/9:ℝ)*dlo)⁻¹*S≤η)
    (hηb : η≤b) (hηT : η≤my*(T/2))
    (hχ : ∀ y∈Icc 0 η, G.X y=χ (σ*b-σ*y)) :
    ∀ t∈Icc 0 S, D.Z (-(t:ℂ))∈curvedCut b χ := by
  intro t ht
  let A := endpointPoint a b σ
  let V := ((8/9:ℝ)*dlo)⁻¹
  let γ := fun x : ℝ => D.Z (-(x:ℂ))
  let v := fun x : ℝ => -D.Z₁ (-(x:ℂ))
  let Y := physicalInwardHeight γ A σ
  have hV : 0<V := ray.speed_pos
  have hT := ray.radius_pos
  have hS : 0≤S := ht.1.trans ht.2
  have hσ : σ=1 ∨ σ= -1 := ray.sign
  have hσabs : |σ|=1 := by rcases hσ with e|e <;> simp [e]
  have h0 : (0:ℝ)∈Ioo (-T) T := ⟨neg_lt_zero.mpr hT,hT⟩
  have hmyV : my≤V := by
    calc
      my ≤ -σ*(v 0).im := ray.vertical 0 h0
      _ ≤ |-σ*(v 0).im| := le_abs_self _
      _ = |(v 0).im| := by rw [abs_mul,abs_neg,hσabs,one_mul]
      _ ≤ ‖v 0‖ := Complex.abs_im_le_norm _
      _ ≤ V := ray.speed 0 h0
  have hST : S≤T/2 := by
    have hm : V*S≤V*(T/2) :=
      hSmall.trans (hηT.trans (mul_le_mul_of_nonneg_right hmyV (by positivity)))
    by_contra! h
    exact (not_lt_of_ge hm) (mul_lt_mul_of_pos_left h hV)
  have htOpen : t∈Ioo (-T) T := ⟨(neg_lt_zero.mpr hT).trans_le ht.1,
    ht.2.trans_lt (by linarith only [hST,hT])⟩
  have hY (x : ℝ) (hx : x∈Ioo (-T) T) : HasDerivAt Y (-σ*(v x).im) x := by
    have H := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (ray.deriv x hx)
    change HasDerivAt (fun t : ℝ => σ*(A.im-(γ t).im)) (-σ*(v x).im) x
    simpa only [Complex.imCLM_apply,Function.comp_def,mul_neg,neg_mul] using
      (H.const_sub A.im).const_mul σ
  have hY0 : Y 0=0 := by
    change σ*(A.im-(γ 0).im)=0
    rw [show γ 0=A from ray.anchor,sub_self,mul_zero]
  have hMVT := (convex_Ioo (-T) T).mul_sub_le_image_sub_of_le_deriv (f:=Y) (C:=my)
    (fun x hx => (hY x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hY x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(hY x (interior_subset hx)).deriv]; exact ray.vertical x (interior_subset hx))
    0 h0 t htOpen ht.1
  have hy₀ : 0≤Y t := by
    have hlow : my*t≤Y t := by simpa only [hY0,sub_zero] using hMVT
    exact (mul_nonneg ray.y_pos.le ht.1).trans hlow
  have htDisk : -(t:ℂ)∈closedBall (0:ℂ) S := by
    simpa only [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht.1] using ht.2
  have hdist : ‖γ t-A‖≤V*t := by
    have hh := (D.distortion 0 (mem_closedBall_self hS) (-(t:ℂ)) htDisk).2
    rw [D.zero,sub_zero,norm_neg,Complex.norm_of_nonneg ht.1] at hh
    calc
      ‖γ t-A‖ ≤ t/((8/9:ℝ)*dlo) := hh
      _ = V*t := by simp [V,div_eq_mul_inv,mul_comm]
  have hyU : Y t≤η := by
    calc
      Y t ≤ |Y t| := le_abs_self _
      _ = |(γ t).im-A.im| := by
        change |σ*(A.im-(γ t).im)|=|(γ t).im-A.im|
        rw [abs_mul,hσabs,one_mul,abs_sub_comm]
      _ ≤ ‖γ t-A‖ := by simpa only [Complex.sub_im] using Complex.abs_im_le_norm (γ t-A)
      _ ≤ V*t := hdist
      _ ≤ V*S := mul_le_mul_of_nonneg_left ht.2 hV.le
      _ ≤ η := hSmall
  let y := Y t
  have hy : y∈Icc 0 η := ⟨hy₀,hyU⟩
  have hyG : y∈Icc 0 (my*(T/2)) := ⟨hy₀,hyU.trans hηT⟩
  have hleft : G.index y=t := G.left t htOpen
  have hAIm : A.im=σ*b := rfl
  have hyHeight : σ*b-σ*y∈Icc (-b) b := by
    have hyb : y≤b := hy.2.trans hηb
    have hb : 0≤b := hy.1.trans hyb
    rcases hσ with e|e <;> rw [e] <;> constructor <;>
      nlinarith only [hy.1,hyb,hb]
  have hpoint : γ t=cartPoint (χ (σ*b-σ*y)) (σ*b-σ*y) := by
    calc
      γ t = γ (G.index y) := congrArg γ hleft.symm
      _ = (G.X y:ℂ)+((A.im-σ*y:ℝ):ℂ)*I := G.point y hyG
      _ = _ := by rw [hAIm,hχ y hy]; simp [cartPoint,mul_comm]
  change γ t∈curvedCut b χ
  rw [hpoint]
  exact ⟨by simpa only [cartPoint_im] using hyHeight,
    by simp only [cartPoint_re,cartPoint_im]⟩

end

#print axioms Nuttall.DeficitI.LensEndpointInwardAxis.actual_inward_axis_mem_curvedCut

end Nuttall.DeficitI.LensEndpointInwardAxis
