import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitICurvedRoot
import Nuttall.DeficitILensActualCircleChartGuards

namespace Nuttall.DeficitI.LensCommonCollar
open Complex Metric Set TruncatedDeformation CurvedRoot

/-- The genuine mapped inward model ray sweeps the physical cut from
the tip through every sufficiently small inward height. The sharp
input is a (readily shrinkable) physical radius less than the actual
signed endpoint height drop, here majorized below by q.my*T. -/
theorem Chart.actual_cut_lifts_between_endpoint_heights
    {Q : Scales} {A : ℂ} {F FPrime FSecond Z ZPrime : ℂ→ℂ} {σ : ℝ}
    (D : Chart Q A F FPrime FSecond Z ZPrime σ) {b T : ℝ} {χ : ℝ→ℝ}
    (hT : 0<T) (hTS : T≤Q.S)
    (hCut : ∀ s∈Icc 0 Q.S, Z (-(s:ℂ)) ∈ curvedCut b χ)
    {w : ℂ} (hw : w∈curvedCut b χ)
    (hDepth : (-σ)*A.im < (-σ)*w.im)
    (hBefore : (-σ)*w.im < (-σ)*(Z (-(T:ℂ))).im) :
    ∃ t∈Ioo 0 T, Z (-(t:ℂ))=w ∧ F w=-(t:ℂ) := by
  let f : ℝ→ℝ := fun x => (-σ)*(Z (-(x:ℂ))).im
  have hxB (x : ℝ) (hx : x∈Icc 0 T) : (-(x:ℂ))∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg hx.1]
    exact hx.2.trans hTS
  have hF (x : ℝ) (hx : x∈Icc 0 T) :
      HasDerivAt f (σ*(ZPrime (-(x:ℂ))).im) x := by
    have hc : HasDerivAt (fun v : ℝ => (v:ℂ)) 1 x := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' x).ofReal_comp
    have hh := (D.inverse _ (hxB x hx)).1.comp x hc.neg
    have hh' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hh
    have hh'' : HasDerivAt (fun v : ℝ => (Z (-(v:ℂ))).im) (-(ZPrime (-(x:ℂ))).im) x := by
      simpa only [Function.comp_def,Complex.imCLM_apply,Pi.neg_apply,mul_neg,mul_one,Complex.neg_im] using hh'
    simpa only [f,neg_mul_neg] using hh''.const_mul (-σ)
  have hCont : ContinuousOn f (Icc 0 T) :=
    fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hDer (x : ℝ) (hx : x ∈ interior (Icc (0:ℝ) T)) : Q.my≤deriv f x := by
    rw [(hF x (interior_subset hx)).deriv]
    exact D.vertical (hxB x (interior_subset hx))
  have hInc (x y : ℝ) (hx : x∈Icc (0:ℝ) T) (hy : y∈Icc (0:ℝ) T) (hxy : x≤y) :
      Q.my*(y-x)≤f y-f x :=
    (convex_Icc (0:ℝ) T).mul_sub_le_image_sub_of_le_deriv hCont
      (fun t ht => (hF t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      hDer x hx y hy hxy
  have hMon : MonotoneOn f (Icc 0 T) := by
    intro x hx y hy hxy
    linarith only [hInc x y hx hy hxy,mul_nonneg Q.my_pos.le (sub_nonneg.mpr hxy)]
  have hf0 : f 0 = (-σ)*A.im := by simp only [f,ofReal_zero,neg_zero,D.zero]
  let yw := (-σ)*w.im
  have hLow : f 0<yw := by
    rw [hf0]
    exact hDepth
  have hHigh : yw<f T := hBefore
  have hImage : yw ∈ f '' Icc 0 T := by
    rw [hCont.image_Icc_of_monotoneOn hT.le hMon]
    exact ⟨hLow.le,hHigh.le⟩
  obtain ⟨t,ht,he⟩ := hImage
  have ht0 : 0<t := by
    apply lt_of_le_of_ne ht.1
    intro hh
    rw [← hh] at he
    exact hLow.ne he
  have htT : t<T := by
    apply lt_of_le_of_ne ht.2
    intro hh
    rw [hh] at he
    exact hHigh.ne he.symm
  have him : (Z (-(t:ℂ))).im=w.im := by
    change (-σ)*(Z (-(t:ℂ))).im=(-σ)*w.im at he
    rcases D.sign with h|h <;> rw [h] at he <;> linarith only [he]
  have htK := hCut t ⟨ht.1,ht.2.trans hTS⟩
  have hEq : Z (-(t:ℂ))=w := by
    apply Complex.ext
    · exact htK.2.trans ((congrArg χ him).trans hw.2.symm)
    · exact him
  refine ⟨t,⟨ht0,htT⟩,hEq,?_⟩
  rw [← hEq]
  exact D.right _ (hxB t ht)

/-- Same physical K and circle. The already proved unique intersection
rules out exiting and reentering this closed Airy disk as height varies.
The standard chart radius inequalities suffice; no extra my·S margin. -/
theorem actual_inside_disk_cut_negative_axis_of_single_contact
    {Q : Scales} {a b ρ : ℝ} {F FPrime FSecond Z ZPrime : ℂ→ℂ} {χ : ℝ→ℝ}
    (tip : Bool)
    (D : Chart Q (cartPoint a (if tip then b else -b)) F FPrime FSecond Z ZPrime
      (if tip then 1 else -1))
    (hρ : 0<ρ) (hR : 2*ρ≤Q.R) (hS : Q.U*(2*ρ)≤Q.S)
    (hb : 0<b) (hends : χ (-b)=a ∧ χ b=a)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hCut : ∀ s∈Icc 0 Q.S, Z (-(s:ℂ))∈curvedCut b χ)
    {w : ℂ} (hw : w∈curvedCut b χ)
    (hNear : ‖w-cartPoint a (if tip then b else -b)‖<ρ)
    (hNotTip : w≠cartPoint a (if tip then b else -b))
    (hSingle : ∃ v : ℂ, curvedCut b χ ∩
      {z : ℂ | ‖z-cartPoint a (if tip then b else -b)‖=ρ}={v}) :
    ∃ t∈Ioo 0 Q.S, Z (-(t:ℂ))=w ∧ F w=-(t:ℂ) := by
  let A := cartPoint a (if tip then b else -b)
  let σ : ℝ := if tip then 1 else -1
  let yA := if tip then b else -b
  let e := Z (-(Q.S:ℂ))
  let γ := fun y : ℝ => cartPoint (χ y) y
  let g := fun y : ℝ => ‖γ y-A‖
  have hA : A=γ yA := by
    cases tip
    · change cartPoint a (-b)=cartPoint (χ (-b)) (-b)
      rw [hends.1]
    · change cartPoint a b=cartPoint (χ b) b
      rw [hends.2]
  have hGraph {z : ℂ} (hz : z∈curvedCut b χ) : γ z.im=z := by
    apply Complex.ext
    · rw [show (γ z.im).re = χ z.im from cartPoint_re _ _]
      exact hz.2.symm
    · exact cartPoint_im _ _
  have hSpos : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have heK : e∈curvedCut b χ := hCut _ ⟨hSpos.le,le_rfl⟩
  have heFar : 2*ρ≤‖e-A‖ := by
    by_contra! hSmall
    have heB : e∈closedBall A Q.R := Metric.mem_closedBall.mpr
      (by rw [dist_eq_norm]; exact hSmall.le.trans hR)
    have hx : (-(Q.S:ℂ))∈closedBall (0:ℂ) Q.S := by
      rw [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg hSpos.le]
    have hF : F e=-(Q.S:ℂ) := D.right _ hx
    have H := D.forward_norm_le_dist_tip heB
    rw [hF,norm_neg,Complex.norm_of_nonneg hSpos.le] at H
    exact (not_lt_of_ge H) ((mul_lt_mul_of_pos_left hSmall Q.U_pos).trans_le hS)
  have hgA : g yA=0 := by
    change ‖γ yA-A‖=0
    rw [←hA,sub_self,norm_zero]
  have hgE : ρ<g e.im := by
    change ρ<‖γ e.im-A‖
    rw [hGraph heK]
    linarith only [heFar,hρ]
  have hgW : g w.im<ρ := by
    change ‖γ w.im-A‖<ρ
    rwa [hGraph hw]
  have hDomA : yA∈Icc (-b) b := by
    have h : -b≤b := by linarith only [hb]
    cases tip
    · exact ⟨le_rfl,h⟩
    · exact ⟨h,le_rfl⟩
  have hG : ContinuousOn g (Icc (-b) b) := by
    have hr : ContinuousOn (fun y : ℝ => ((χ y:ℝ):ℂ)) (Icc (-b) b) :=
      Complex.continuous_ofReal.comp_continuousOn hχ
    have hi : Continuous (fun y : ℝ => (y:ℂ)) := Complex.continuous_ofReal
    have hc : ContinuousOn γ (Icc (-b) b) := by
      change ContinuousOn (fun y : ℝ => ((χ y:ℝ):ℂ)+I*(y:ℂ)) (Icc (-b) b)
      exact hr.add (continuousOn_const.mul hi.continuousOn)
    exact (hc.sub continuousOn_const).norm
  have hBetween {x y : ℝ} (hx : x∈Icc (-b) b) (hy : y∈Icc (-b) b) :
      uIcc x y ⊆ Icc (-b) b := by
    intro t ht
    change t∈Icc (min x y) (max x y) at ht
    exact ⟨(le_min hx.1 hy.1).trans ht.1,ht.2.trans (max_le hx.2 hy.2)⟩
  have hIV (x y : ℝ) (hx : x∈Icc (-b) b) (hy : y∈Icc (-b) b) (hxl : g x<ρ) (hyr : ρ<g y) :
      ∃ u∈uIcc x y, g u=ρ ∧ u≠x ∧ u≠y := by
    have hInc : uIcc x y⊆Icc (-b) b := hBetween hx hy
    have hMid : ρ∈uIcc (g x) (g y) := by
      rw [uIcc_of_le (hxl.le.trans hyr.le)]
      exact ⟨hxl.le,hyr.le⟩
    obtain ⟨v,hv,he⟩ := intermediate_value_uIcc (hG.mono hInc) hMid
    exact ⟨v,hv,he,(fun h => hxl.ne (h ▸ he)),(fun h => hyr.ne (h ▸ he).symm)⟩
  have hK (y : ℝ) (hy : y∈Icc (-b) b) : γ y∈curvedCut b χ := by
    change (γ y).im∈Icc (-b) b ∧ (γ y).re=χ (γ y).im
    change (cartPoint (χ y) y).im∈Icc (-b) b ∧ (cartPoint (χ y) y).re=χ (cartPoint (χ y) y).im
    simp only [cartPoint_im,cartPoint_re]
    exact ⟨hy,True.intro⟩
  have hNotEnd : e.im ≠ yA := by
    intro he
    have h := hGraph heK
    rw [he,←hA] at h
    simp only [←h,sub_self,norm_zero] at heFar
    linarith only [heFar,hρ]
  have hNotW : w.im ≠ yA := by
    intro hwY
    apply hNotTip
    have H := hGraph hw
    rw [hwY,←hA] at H
    exact H.symm
  have hLow : (-σ)*A.im < (-σ)*w.im := by
    change (-σ)*(cartPoint a yA).im < (-σ)*w.im
    rw [cartPoint_im]
    have hW : w.im∈Icc (-b) b := hw.1
    cases tip
    · change (-(-1:ℝ))*(-b) < (-(-1:ℝ))*w.im
      have h := lt_of_le_of_ne hW.1 (Ne.symm hNotW)
      linarith only [h]
    · change (-(1:ℝ))*b < (-(1:ℝ))*w.im
      have h := lt_of_le_of_ne hW.2 hNotW
      linarith only [h]
  have hHigh : (-σ)*w.im < (-σ)*e.im := by
    by_contra! hBad
    have hga : g yA<ρ := by rwa [hgA]
    obtain ⟨l,hl,hgl,_,hle⟩ := hIV yA e.im hDomA heK.1 hga hgE
    obtain ⟨r,hr,hgr,_,hre⟩ := hIV w.im e.im hw.1 heK.1 hgW hgE
    have hDomL := hBetween hDomA heK.1 hl
    have hDomR := hBetween hw.1 heK.1 hr
    change ∃ v : ℂ, curvedCut b χ ∩ {z : ℂ | ‖z-A‖=ρ}={v} at hSingle
    obtain ⟨v,hUni⟩ := hSingle
    have hmL : γ l ∈ curvedCut b χ ∩ {z : ℂ | ‖z-A‖=ρ} := ⟨hK l hDomL,hgl⟩
    have hmR : γ r ∈ curvedCut b χ ∩ {z : ℂ | ‖z-A‖=ρ} := ⟨hK r hDomR,hgr⟩
    rw [hUni] at hmL hmR
    have hLR : l=r := by
      have H := congrArg Complex.im ((mem_singleton_iff.mp hmL).trans (mem_singleton_iff.mp hmR).symm)
      simpa only [γ,cartPoint_im] using H
    have hE : e.im∈Icc (-b) b := heK.1
    cases tip
    · change (-(-1:ℝ))*e.im ≤ (-(-1:ℝ))*w.im at hBad
      have hB : e.im≤w.im := by linarith only [hBad]
      change l∈uIcc (-b) e.im at hl
      rw [uIcc_of_le hE.1] at hl
      rw [uIcc_of_ge hB] at hr
      exact hle (le_antisymm hl.2 (hLR.symm ▸ hr.1))
    · change (-(1:ℝ))*e.im ≤ (-(1:ℝ))*w.im at hBad
      have hB : w.im≤e.im := by linarith only [hBad]
      change l∈uIcc b e.im at hl
      rw [uIcc_of_ge hE.2] at hl
      rw [uIcc_of_le hB] at hr
      exact hle (le_antisymm (hLR.symm ▸ hr.2) hl.1)
  exact D.actual_cut_lifts_between_endpoint_heights hSpos le_rfl hCut hw hLow hHigh

end Nuttall.DeficitI.LensCommonCollar

#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.actual_cut_lifts_between_endpoint_heights
#print axioms Nuttall.DeficitI.LensCommonCollar.actual_inside_disk_cut_negative_axis_of_single_contact
