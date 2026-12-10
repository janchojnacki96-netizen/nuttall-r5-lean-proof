import Nuttall.DeficitIPhysicalChartInwardCollar
import Nuttall.DeficitISzegoLocalTubeBound
import Nuttall.DeficitISzegoInfinity
import Nuttall.DeficitIOuterModel

/-!
Physical banks at a cut point on an endpoint circle. The upper endpoint
sends the left bank of the upward physical cut to the upper side of
the model negative ray; the lower endpoint sends it to the lower side.
The distinction is obtained from the actual forward derivative, not
chosen by the principal value on the ray. No circle operator is used.
-/

namespace Nuttall.DeficitI.AiryCircleCutBanks

open Complex Set Metric Filter
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedCauchyDeformation
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open scoped Topology

noncomputable section

/-- Apply the complex forward chart along a physical horizontal chord.
The intermediate point stays inside the same convex disk. -/
private theorem circle_bank_horizontal_mvt
    {F : ℂ → ℂ} {k w : ℂ} {e : ℝ} {χ : ℝ → ℝ}
    (hF : ∀ z∈ball k e, AnalyticAt ℂ F z)
    (hw : w∈ball k e)
    (hw₀ : cartPoint (χ w.im) w.im∈ball k e)
    (hzero : (F (cartPoint (χ w.im) w.im)).im=0) :
    ∃ z∈ball k e, (F w).im=(w.re-χ w.im)*(deriv F z).im := by
  let w₀ := cartPoint (χ w.im) w.im
  let p : ℝ → ℂ := AffineMap.lineMap w₀ w
  have hp (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : p t∈ball k e :=
    (convex_ball k e).lineMap_mem hw₀ hw ht
  have hdiff : w-w₀=((w.re-χ w.im:ℝ):ℂ) := by
    apply Complex.ext <;> simp [w₀,Complex.sub_re,Complex.sub_im]
  have hP (t : ℝ) : HasDerivAt p (w-w₀) t := by
    have hc : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have H := (hc.mul_const (w-w₀)).add_const w₀
    have e : p=(fun x : ℝ => (x:ℂ)*(w-w₀)+w₀) := by
      funext x
      simp [p,AffineMap.lineMap_apply_module',Complex.real_smul]
    rw [e]
    simpa only [one_mul] using H
  let g : ℝ → ℝ := fun t => (F (p t)).im
  let gD : ℝ → ℝ := fun t => (w.re-χ w.im)*(deriv F (p t)).im
  have hg (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (gD t) t := by
    have H := (hF _ (hp t ht)).differentiableAt.hasDerivAt.scomp t (hP t)
    have H' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t H
    simpa [g,gD,hdiff,Complex.mul_im,mul_comm,Function.comp_def,Complex.imCLM_apply] using H'
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope g gD (show (0:ℝ)<1 by norm_num)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => hg t (Ioo_subset_Icc_self ht))
  refine ⟨p t,hp t (Ioo_subset_Icc_self ht),?_⟩
  have hp0 : p 0=w₀ := AffineMap.lineMap_apply_zero _ _
  have hp1 : p 1=w := AffineMap.lineMap_apply_one _ _
  have hzero' : (F w₀).im=0 := hzero
  simpa only [g,gD,hp0,hp1,hzero',sub_zero,div_one] using he.symm

/-- Sign of the actual model imaginary coordinate on each physical bank.
Only a local existence of the forward derivative and the real inward-axis
identity are used. The result is deliberately an ambient neighbourhood
statement: it can be restricted to either actual oriented circle bank. -/
theorem circle_cut_chart_bank_sign
    {F : ℂ → ℂ} {χ : ℝ → ℝ} {y σ : ℝ}
    (hχ : ContinuousAt χ y)
    (hF : AnalyticAt ℂ F (cartPoint (χ y) y))
    (hD : σ*(deriv F (cartPoint (χ y) y)).im<0)
    (hzero : ∀ᶠ t in 𝓝 y, (F (cartPoint (χ t) t)).im=0) :
    ∀ᶠ w in 𝓝 (cartPoint (χ y) y),
      (0<σ*(F w).im ↔ w.re<χ w.im) ∧ (σ*(F w).im<0 ↔ χ w.im<w.re) := by
  let k := cartPoint (χ y) y
  let γ := fun t : ℝ => cartPoint (χ t) t
  have hk : k.im=y := cartPoint_im _ _
  have hγ : ContinuousAt γ y := by
    unfold γ cartPoint
    exact (Complex.continuous_ofReal.continuousAt.comp hχ).add
      (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
  have heD : ContinuousAt (fun z => σ*(deriv F z).im) k :=
    continuousAt_const.mul (Complex.continuous_im.continuousAt.comp hF.deriv.continuousAt)
  have he : ∀ᶠ z in 𝓝 k, AnalyticAt ℂ F z ∧ σ*(deriv F z).im<0 :=
    hF.eventually_analyticAt.and (heD.eventually_lt continuousAt_const hD)
  obtain ⟨e,hepos,heMem⟩ := Metric.mem_nhds_iff.mp he
  have him : Tendsto Complex.im (𝓝 k) (𝓝 y) := hk ▸ Complex.continuous_im.continuousAt.tendsto
  have heγ : ∀ᶠ w in 𝓝 k, γ w.im∈ball k e :=
    (hγ.tendsto.comp him).eventually (Metric.ball_mem_nhds k hepos)
  filter_upwards [Metric.ball_mem_nhds k hepos,heγ,him.eventually hzero] with w hw hw₀ hn
  obtain ⟨z,hz,hEq⟩ := circle_bank_horizontal_mvt (fun z hz => (heMem hz).1) hw hw₀ hn
  have hzD := (heMem hz).2
  have hm : σ*(F w).im=(w.re-χ w.im)*(σ*(deriv F z).im) := by rw [hEq]; ring
  rw [hm]
  exact ⟨by rw [mul_pos_iff]; simp [hzD.not_gt,hzD,sub_neg],
    by rw [mul_neg_iff]; simp [hzD.not_gt,hzD,sub_pos]⟩

private theorem circle_bank_forward_deriv_sign
    {A : ℂ} {L : ℂ → ℂ} {r S dlo dhi K σ : ℝ} {l : ℂ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (hl : l∈closedBall (0:ℂ) S)
    (hZ : 0<σ*(D.Z₁ l).im) :
    σ*(deriv L (D.Z l-A)).im<0 := by
  let α := deriv L (D.Z l-A)
  have hD : D.Z₁ l=α⁻¹ := (D.first l hl).2
  rw [hD,Complex.inv_im,← mul_div_assoc] at hZ
  have hα : α≠0 := by
    intro E
    rw [E,Complex.zero_im,neg_zero,mul_zero,zero_div] at hZ
    exact (lt_irrefl _ hZ)
  have H := (div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hα)).mp hZ
  nlinarith only [H]

/-- Retain the inward index interval when using the already proved
collar substitute. The old support-facing adapter only needed
nonnegativity and a model disk membership. -/
theorem circle_cut_axis_witness
    {a b σ T mx my V B η : ℝ} {χ : ℝ → ℝ} {Z : ℂ → ℂ}
    {v acc : ℝ → ℂ}
    (G : PhysicalInwardGraphCertificate (fun t => Z (-(t:ℂ))) v acc
      (endpointPoint a b σ) σ T mx my V B)
    (hσ : σ=1 ∨ σ= -1) (hη : η≤my*(T/2))
    (hMatch : ∀ d∈Icc 0 η, G.X d=χ (σ*b-σ*d)) :
    ∀ y∈Icc (-b) b, |y-(endpointPoint a b σ).im|≤η →
      ∃ (t : ℝ), t∈Icc 0 (T/2) ∧ Z (-(t:ℂ))=cartPoint (χ y) y := by
  intro y hy hclose
  let d := σ*(σ*b-y)
  have hIm : (endpointPoint a b σ).im=σ*b := rfl
  have hd : d∈Icc 0 η := by
    have H := abs_le.mp hclose
    rcases hσ with h|h <;> rw [hIm,h] at H <;> dsimp [d] <;> rw [h] <;> constructor <;>
      linarith only [hy.1,hy.2,H.1,H.2]
  have hdG : d∈Icc 0 (my*(T/2)) := ⟨hd.1,hd.2.trans hη⟩
  have hyEq : σ*b-σ*d=y := by rcases hσ with h|h <;> simp [d,h]
  exact ⟨G.index d,G.index_mem d hdG,
    by simpa only [hMatch d hd,hIm,hyEq,cartPoint,mul_comm I] using G.point d hdG⟩

/-- One-sided Airy angles pulled back to the physical upward banks.
The sign is signed by the endpoint orientation: plus tends to σπ and
minus to −σπ. This is a genuine statement about the approach filter,
including any later restriction to the physical circle. -/
theorem circle_cut_arg_banks
    {F : ℂ → ℂ} {a b y σ t : ℝ} {χ : ℝ → ℝ}
    (hσ : σ=1 ∨ σ= -1) (ht : 0<t)
    (hF : ContinuousAt F (cartPoint (χ y) y))
    (hcut : F (cartPoint (χ y) y)= -(t:ℂ))
    (hSign : ∀ᶠ w in 𝓝 (cartPoint (χ y) y),
      (0<σ*(F w).im ↔ w.re<χ w.im) ∧ (σ*(F w).im<0 ↔ χ w.im<w.re)) :
    let k := cartPoint (χ y) y
    Tendsto (fun w => (F w).arg) (𝓝[betweenCuts a b χ] k) (𝓝 (σ*Real.pi)) ∧
    Tendsto (fun w => (F w).arg) (𝓝[rightPatch a b χ] k) (𝓝 (-σ*Real.pi)) := by
  intro k
  let U := {z : ℂ | 0≤z.im}
  let V := {z : ℂ | z.im<0}
  have hcont {S : Set ℂ} : Tendsto F (𝓝[S] k) (𝓝 (-(t:ℂ))) :=
    (hcut ▸ hF.tendsto).mono_left nhdsWithin_le_nhds
  have argU : Tendsto Complex.arg (𝓝[U] (-(t:ℂ))) (𝓝 Real.pi) :=
    Complex.tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (by simpa using ht) (by simp)
  have argV : Tendsto Complex.arg (𝓝[V] (-(t:ℂ))) (𝓝 (-Real.pi)) :=
    Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (by simpa using ht) (by simp)
  have hMaps {S W : Set ℂ} (h : ∀ᶠ z in 𝓝[S] k, F z∈W) :
      Tendsto F (𝓝[S] k) (𝓝[W] (-(t:ℂ))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont,h⟩
  rcases hσ with hs|hs
  · rw [hs] at hSign ⊢
    simp only [one_mul,neg_mul] at hSign ⊢
    constructor
    · apply argU.comp (hMaps _)
      filter_upwards [self_mem_nhdsWithin (s:=betweenCuts a b χ),hSign.filter_mono nhdsWithin_le_nhds]
        with w hw h
      exact ((h.1).2 hw.2.2).le
    · apply argV.comp (hMaps _)
      filter_upwards [self_mem_nhdsWithin (s:=rightPatch a b χ),hSign.filter_mono nhdsWithin_le_nhds]
        with w hw h
      exact (h.2).2 hw.2.2
  · rw [hs] at hSign ⊢
    simp only [neg_one_mul,neg_neg,one_mul] at hSign ⊢
    constructor
    · apply argV.comp (hMaps _)
      filter_upwards [self_mem_nhdsWithin (s:=betweenCuts a b χ),hSign.filter_mono nhdsWithin_le_nhds]
        with w hw h
      exact neg_pos.mp ((h.1).2 hw.2.2)
    · apply argU.comp (hMaps _)
      filter_upwards [self_mem_nhdsWithin (s:=rightPatch a b χ),hSign.filter_mono nhdsWithin_le_nhds]
        with w hw h
      exact (neg_lt_zero.mp ((h.2).2 hw.2.2)).le

/-- For an actual cut/circle intersection, apply the bank sign lemma on
the genuine forward chart. The inward collar supplies both the negative
model value and the strict derivative sign. Existence and uniqueness of
the physical intersection are left to the existing D8 intersection
theorem; this result applies to every such intersection in the collar. -/
theorem actual_circle_cut_bank_angles
    {a b σ T mx my V B η S r dlo dhi K ρ y : ℝ} {χ : ℝ → ℝ}
    {L : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate (endpointPoint a b σ) L r S dlo dhi K)
    (Q : PhysicalInwardRayData (fun t => D.Z (-(t:ℂ))) (fun t => -D.Z₁ (-(t:ℂ)))
      (fun t => D.Z₂ (-(t:ℂ))) (endpointPoint a b σ) σ T mx my V B)
    (G : PhysicalInwardGraphCertificate (fun t => D.Z (-(t:ℂ))) (fun t => -D.Z₁ (-(t:ℂ)))
      (fun t => D.Z₂ (-(t:ℂ))) (endpointPoint a b σ) σ T mx my V B)
    (hη : η≤my*(T/2)) (hTS : T/2≤S)
    (hMatch : ∀ d∈Icc 0 η, G.X d=χ (σ*b-σ*d))
    (hL : ∀ ξ∈closedBall (0:ℂ) r, AnalyticAt ℂ L ξ)
    (hχ : ContinuousAt χ y) (hy : y∈Ioo (-b) b)
    (hρ : 0<ρ) (hρη : ρ<η)
    (hCircle : ‖cartPoint (χ y) y-endpointPoint a b σ‖=ρ) :
    let A := endpointPoint a b σ
    let k := cartPoint (χ y) y
    let F := fun w => L (w-A)
    let C := {w : ℂ | ‖w-A‖=ρ}
    (∃ t>0, t≤T/2 ∧ F k= -(t:ℂ)) ∧
    Tendsto (fun w => (F w).arg) (𝓝[(betweenCuts a b χ)∩C] k) (𝓝 (σ*Real.pi)) ∧
    Tendsto (fun w => (F w).arg) (𝓝[(rightPatch a b χ)∩C] k) (𝓝 (-σ*Real.pi)) := by
  intro A k F C
  have hc : |y-A.im|≤ρ := by
    have H := Complex.abs_im_le_norm (k-A)
    have hR : ‖k-A‖=ρ := hCircle
    have hY : k.im=y := cartPoint_im _ _
    rwa [Complex.sub_im,hY,hR] at H
  have hAxis := circle_cut_axis_witness G Q.sign hη hMatch
  have hDisk {s : ℝ} (hs : s∈Icc 0 (T/2)) : -(s:ℂ)∈closedBall (0:ℂ) S := by
    rw [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg hs.1]
    exact hs.2.trans hTS
  obtain ⟨t,ht,htk⟩ := hAxis y (Ioo_subset_Icc_self hy) (hc.trans hρη.le)
  change D.Z (-(t:ℂ))=k at htk
  have htpos : 0<t := by
    apply lt_of_le_of_ne ht.1
    intro E
    rw [← E,Complex.ofReal_zero,neg_zero,D.zero] at htk
    have H : ‖k-A‖=ρ := hCircle
    rw [← htk,sub_self,norm_zero] at H
    exact hρ.ne' H.symm
  have hkEq : F k= -(t:ℂ) := by
    exact htk ▸ (D.right _ (hDisk ht)).2
  have hD₁ : 0<σ*(D.Z₁ (-(t:ℂ))).im := by
    have H := Q.vertical t (show t∈Ioo (-T) T from
      ⟨by linarith only [Q.radius_pos,htpos],by linarith only [Q.radius_pos,ht.2]⟩)
    simp only [Complex.neg_im] at H
    nlinarith only [H,Q.y_pos]
  have hSign₁ := circle_bank_forward_deriv_sign D (hDisk ht) hD₁
  rw [htk] at hSign₁
  have hξ : k-A∈closedBall (0:ℂ) r := by
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm,← htk]
    exact (mem_ball.mp (D.right _ (hDisk ht)).1).le
  have hL₁ := hL _ hξ
  have hTrans : AnalyticAt ℂ (fun w : ℂ => w-A) k := analyticAt_id.sub analyticAt_const
  have hkF : AnalyticAt ℂ F k := hL₁.comp (f:=fun w : ℂ => w-A) hTrans
  have hDF : HasDerivAt F (deriv L (k-A)) k := by
    change HasDerivAt (L ∘ fun w : ℂ => w-A) (deriv L (k-A)) k
    simpa only [mul_one] using hL₁.differentiableAt.hasDerivAt.comp k ((hasDerivAt_id' k).sub_const A)
  have hD' := hDF.deriv
  have hzero : ∀ᶠ s in 𝓝 y, (F (cartPoint (χ s) s)).im=0 := by
    have hab : ContinuousAt (fun s : ℝ => |s-A.im|) y := (continuousAt_id.sub continuousAt_const).abs
    have hη' := hab.eventually_lt continuousAt_const (hc.trans_lt hρη)
    filter_upwards [Ioo_mem_nhds hy.1 hy.2,hη'] with s hs hclose
    obtain ⟨u,hu,hu'⟩ := hAxis s (Ioo_subset_Icc_self hs) hclose.le
    have H := (D.right _ (hDisk hu)).2
    rw [hu'] at H
    change L (cartPoint (χ s) s-A)= -(u:ℂ) at H
    change (L (cartPoint (χ s) s-A)).im=0
    rw [H]
    simp
  have hsignF : σ*(deriv F k).im<0 := by rw [hD']; exact hSign₁
  have hSigns := circle_cut_chart_bank_sign hχ hkF hsignF hzero
  obtain ⟨hPlus,hMinus⟩ := circle_cut_arg_banks Q.sign htpos hkF.continuousAt hkEq hSigns
  exact ⟨⟨t,htpos,ht.2,hkEq⟩,hPlus.mono_left (nhdsWithin_mono _ inter_subset_left),
    hMinus.mono_left (nhdsWithin_mono _ inter_subset_left)⟩
/-- The nonconvex B40/B42 tube has the same exact two Szegő traces.
The formula uses its regularized H, already continuous on the tube.
This avoids asking for convexity of the *whole actual physical tube*,
which is not a premise of the physical B data. -/
theorem physical_tube_szego_cut_traces
    {a b Xr L η B G y : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {U V W : Set ℂ}
    (D : SzegoLocalTubeData a b Xr L η B G χ χ' g U V W)
    (hy : y∈Ioo (-b) b) :
    let k := cartPoint (χ y) y
    let T₀ := stripRoot a b k
    let H₀ := szegoH a b χ χ' g k
    let Dp := Complex.exp (g k/2+(-T₀)*H₀)
    let Dm := Complex.exp (g k/2+T₀*H₀)
    Tendsto (szegoFunction a b χ χ' g) (𝓝[betweenCuts a b χ] k) (𝓝 Dp) ∧
    Tendsto (szegoFunction a b χ χ' g) (𝓝[rightPatch a b χ] k) (𝓝 Dm) ∧
      Dp*Dm=Complex.exp (g k) := by
  intro k T₀ H₀ Dp Dm
  have hk : k∈U := D.cut_subset (by
    change k.im∈Icc (-b) b ∧ k.re=χ k.im
    simpa only [k,cartPoint_im,cartPoint_re] using
      (show y∈Icc (-b) b ∧ χ y=χ y from ⟨Ioo_subset_Icc_self hy,rfl⟩))
  have hkV := D.tube_subset hk
  obtain ⟨hTp,hTm⟩ := curvedRoot_strip_traces D.graph.height_pos hy (D.graph.graph_value y hy).1
  have hgo {S : Set ℂ} : Tendsto g (𝓝[S] k) (𝓝 (g k)) :=
    (D.analytic k hkV).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hH {S : Set ℂ} : Tendsto (szegoH a b χ χ' g) (𝓝[S] k) (𝓝 H₀) :=
    (D.szegoH_continuousOn.continuousAt (D.tube_open.mem_nhds hk)).tendsto.mono_left nhdsWithin_le_nhds
  have hlim {S : Set ℂ} {T : ℂ} (hoff : S⊆(curvedCut b χ)ᶜ)
      (hT : Tendsto (curvedRoot a b χ) (𝓝[S] k) (𝓝 T)) :
      Tendsto (szegoFunction a b χ χ' g) (𝓝[S] k) (𝓝 (Complex.exp (g k/2+T*H₀))) := by
    have hhU : ∀ᶠ w in 𝓝[S] k, w∈U :=
      mem_nhdsWithin_of_mem_nhds (D.tube_open.mem_nhds hk)
    have hEq : szegoFunction a b χ χ' g =ᶠ[𝓝[S] k]
        (fun w => Complex.exp (g w/2+curvedRoot a b χ w*szegoH a b χ χ' g w)) := by
      filter_upwards [self_mem_nhdsWithin,hhU] with w hwS hwU
      rw [szegoFunction,D.szegoExponent_eq hwU (hoff hwS)]
    exact (tendsto_congr' hEq).mpr
      (Complex.continuous_exp.continuousAt.tendsto.comp ((hgo.div_const (2:ℂ)).add (hT.mul hH)))
  have hp : betweenCuts a b χ⊆(curvedCut b χ)ᶜ :=
    fun _ hz hcut => (ne_of_lt hz.2.2) hcut.2
  have hm : rightPatch a b χ⊆(curvedCut b χ)ᶜ :=
    fun _ hz hcut => (ne_of_gt hz.2.2) hcut.2
  refine ⟨hlim hp hTp,hlim hm hTm,?_⟩
  dsimp [Dp,Dm]
  rw [← Complex.exp_add]
  congr 1
  ring

/-- At the circle point take the trace of the actual curved quarter root,
not the principal value on the negative model ray. The left physical
bank always has Γ₊ = iΓ₋; only its Airy angle switches at the lower end. -/
theorem actual_circle_cut_traces_on_banks
    {a b Xr L η B G y ρ : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {U V W : Set ℂ} {A : ℂ}
    (D : SzegoLocalTubeData a b Xr L η B G χ χ' g U V W)
    (hy : y∈Ioo (-b) b)
    (_hCircle : ‖cartPoint (χ y) y-A‖=ρ) :
    let k := cartPoint (χ y) y
    let C := {w : ℂ | ‖w-A‖=ρ}
    let T₀ := stripRoot a b k
    let H₀ := szegoH a b χ χ' g k
    let Γm := principalQuarter (cutRatio a b k)
    let Γp := Complex.I*Γm
    let Dp := Complex.exp (g k/2+(-T₀)*H₀)
    let Dm := Complex.exp (g k/2+T₀*H₀)
    (Tendsto (curvedGamma a b χ) (𝓝[(betweenCuts a b χ)∩C] k) (𝓝 Γp) ∧
     Tendsto (curvedGamma a b χ) (𝓝[(rightPatch a b χ)∩C] k) (𝓝 Γm)) ∧
    (Tendsto (szegoFunction a b χ χ' g) (𝓝[(betweenCuts a b χ)∩C] k) (𝓝 Dp) ∧
     Tendsto (szegoFunction a b χ χ' g) (𝓝[(rightPatch a b χ)∩C] k) (𝓝 Dm)) ∧
    Γm≠0 ∧ Γp=Complex.I*Γm ∧ Dp*Dm=Complex.exp (g k) := by
  intro k C T₀ H₀ Γm Γp Dp Dm
  obtain ⟨hn,he,hGp,hGm⟩ := curvedGamma_traces D.graph.height_pos hy (D.graph.graph_value y hy).1
  obtain ⟨hDp,hDm,hD⟩ := physical_tube_szego_cut_traces D hy
  exact ⟨⟨hGp.mono_left (nhdsWithin_mono _ inter_subset_left),
      hGm.mono_left (nhdsWithin_mono _ inter_subset_left)⟩,
    ⟨hDp.mono_left (nhdsWithin_mono _ inter_subset_left),
     hDm.mono_left (nhdsWithin_mono _ inter_subset_left)⟩,hn,he,hD⟩

/-- For the physical upward banks, the actual two limiting outer
values have the weighted core jump. This is bank orientation on one
circle; it is not an assumption of reflection between the two circles. -/
theorem actual_circle_cut_outer_core_jump
    {a b Xr L η B G y ρ : ℝ} {χ χ' : ℝ → ℝ} {g : ℂ → ℂ} {U V W : Set ℂ} {A : ℂ}
    (D : SzegoLocalTubeData a b Xr L η B G χ χ' g U V W)
    (hy : y∈Ioo (-b) b)
    (hCircle : ‖cartPoint (χ y) y-A‖=ρ) :
    let k := cartPoint (χ y) y
    let T₀ := stripRoot a b k
    let H₀ := szegoH a b χ χ' g k
    let Γm := principalQuarter (cutRatio a b k)
    let Γp := Complex.I*Γm
    let Dp := Complex.exp (g k/2+(-T₀)*H₀)
    let Dm := Complex.exp (g k/2+T₀*H₀)
    let I₀ := SzegoInfinity.szegoInfinity a b χ χ' g
    OuterModel.outerModel I₀ Γp Dp =
      OuterModel.outerModel I₀ Γm Dm * JumpAlgebra.core (Complex.exp (g k)) := by
  intro k T₀ H₀ Γm Γp Dp Dm I₀
  obtain ⟨_,_,hn,he,hProd⟩ := actual_circle_cut_traces_on_banks D hy hCircle
  exact OuterModel.outerModel_jump hn he (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    ((mul_comm Dm Dp).trans hProd)

end
end Nuttall.DeficitI.AiryCircleCutBanks

#print axioms Nuttall.DeficitI.AiryCircleCutBanks.circle_cut_chart_bank_sign
#print axioms Nuttall.DeficitI.AiryCircleCutBanks.circle_cut_axis_witness
#print axioms Nuttall.DeficitI.AiryCircleCutBanks.circle_cut_arg_banks

#print axioms Nuttall.DeficitI.AiryCircleCutBanks.actual_circle_cut_bank_angles

#print axioms Nuttall.DeficitI.AiryCircleCutBanks.physical_tube_szego_cut_traces

#print axioms Nuttall.DeficitI.AiryCircleCutBanks.actual_circle_cut_traces_on_banks

#print axioms Nuttall.DeficitI.AiryCircleCutBanks.actual_circle_cut_outer_core_jump
