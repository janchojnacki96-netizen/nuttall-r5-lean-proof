import Nuttall.DeficitILensActualCircleRadialMonotonicity

/-! A unique same-radius parameter varies continuously through the
regular circle, while the outward ray is the same actual physical
ray. The construction has no independent choice of a reference angle. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter
open Nuttall.DeficitI.LensCommonCollar
open scoped Topology

noncomputable section

set_option autoImplicit false

private theorem continuous_local_radius_inverse
    {α : Type*} [TopologicalSpace α] {R : ℝ→ℝ} {H : α→ℝ} {A B t : ℝ} {w : α}
    (hMono : StrictMonoOn R (Icc A B)) (hRC : ContinuousOn R (Icc A B))
    (ht : t∈Ioo A B) (hEq : R t=H w) (hH : ContinuousAt H w) :
    ∃ τ : α→ℝ, τ w=t ∧ ContinuousAt τ w ∧
      ∀ᶠ z in 𝓝 w, τ z∈Ioo A B ∧ R (τ z)=H z := by
  classical
  have hAB := ht.1.trans ht.2
  have hA : A∈Icc A B := ⟨le_rfl,hAB.le⟩
  have hB : B∈Icc A B := ⟨hAB.le,le_rfl⟩
  have htC := Ioo_subset_Icc_self ht
  have hWin : H w∈Ioo (R A) (R B) := by
    rw [←hEq]
    exact ⟨hMono hA htC ht.1,hMono htC hB ht.2⟩
  let P (z : α) := ∃ r∈Icc A B, R r=H z
  let τ (z : α) : ℝ := if h : P z then h.choose else t
  have hτ (z : α) (hz : H z∈Ioo (R A) (R B)) :
      τ z∈Ioo A B ∧ R (τ z)=H z := by
    have hp : P z := intermediate_value_Icc hAB.le hRC (Ioo_subset_Icc_self hz)
    have hChosen := hp.choose_spec
    have hτEq : τ z=hp.choose := by simp [τ,hp]
    rw [hτEq]
    refine ⟨⟨lt_of_le_of_ne hChosen.1.1 ?_,lt_of_le_of_ne hChosen.1.2 ?_⟩,hChosen.2⟩
    · intro E
      have hA' : R A=H z := by rw [E]; exact hChosen.2
      exact (ne_of_lt hz.1) hA'
    · intro E
      have hB' : R B=H z := by rw [←E]; exact hChosen.2
      exact (ne_of_lt hz.2) hB'.symm
  have hTw := hτ w hWin
  have hAt : τ w=t :=
    hMono.injOn (Ioo_subset_Icc_self hTw.1) htC (hTw.2.trans hEq.symm)
  have hNear : ∀ᶠ z in 𝓝 w, τ z∈Ioo A B ∧ R (τ z)=H z :=
    (hH.tendsto.eventually (Ioo_mem_nhds hWin.1 hWin.2)).mono (fun z hz => hτ z hz)
  refine ⟨τ,hAt,?_,hNear⟩
  change Tendsto τ (𝓝 w) (𝓝 (τ w))
  rw [hAt]
  apply Metric.tendsto_nhds.2
  intro ε hε
  let tL := max A (t-ε/2)
  let tR := min B (t+ε/2)
  have hLt : tL<t := max_lt ht.1 (by linarith only [hε])
  have hRt : t<tR := lt_min ht.2 (by linarith only [hε])
  have hLC : tL∈Icc A B := ⟨le_max_left _ _,(hLt.trans ht.2).le⟩
  have hRC' : tR∈Icc A B := ⟨(ht.1.trans hRt).le,min_le_left _ _⟩
  have hWin' : H w∈Ioo (R tL) (R tR) := by
    rw [←hEq]
    exact ⟨hMono hLC htC hLt,hMono htC hRC' hRt⟩
  have hNear' := hH.tendsto.eventually (Ioo_mem_nhds hWin'.1 hWin'.2)
  filter_upwards [hNear,hNear'] with z hz hz'
  have hZ := Ioo_subset_Icc_self hz.1
  have hzL : tL<τ z := by
    by_contra! h
    have HH := hMono.monotoneOn hZ hLC h
    rw [hz.2] at HH
    exact (not_le_of_gt hz'.1) HH
  have hzR : τ z<tR := by
    by_contra! h
    have HH := hMono.monotoneOn hRC' hZ h
    rw [hz.2] at HH
    exact (not_le_of_gt hz'.2) HH
  have h₁ := (le_max_right A (t-ε/2)).trans_lt hzL
  have h₂ := hzR.trans_le (min_le_right B (t+ε/2))
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [h₁,h₂,hε]

/-- Actual regular-circle radius selector, continuous in an open
two-dimensional neighborhood in the sense of `ContinuousAt` at the
chosen point. The reference at the doubled radius belongs to the
same chart as the point and the center. -/
theorem actual_circle_continuous_same_radius_anchor
    {q : Scales} {A w u : ℂ} {L F F₁ F₂ : ℂ→ℂ} {σ dlo dhi ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (C : Chart q A F F₁ F₂ D.Z D.Z₁ σ)
    (hdhi : 0<dhi) (hρ : 0<ρ) (hρR : 2*ρ≤q.R) (hρS : q.U*(2*ρ)≤q.S)
    (hSmall : q.K*(2*ρ)≤q.V⁻¹/8) (hu : ‖u‖=1) (hw : ‖w-A‖=ρ) :
    ∃ τ : ℂ→ℝ, ContinuousAt τ w ∧
      ∀ᶠ z in 𝓝 w, τ z∈Ioo 0 (2*ρ) ∧ ‖F (A+τ z•u)‖=‖F z‖ := by
  let R (t : ℝ) := ‖F (A+t•u)‖
  have hClear (t : ℝ) (ht : t∈Icc 0 (2*ρ)) : A+t•u∈closedBall A q.R := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ht.1,hu,mul_one]
    exact ht.2.trans hρR
  have hFun : Continuous (fun t : ℝ => A+t•u) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hCont : ContinuousOn R (Icc 0 (2*ρ)) := by
    intro t ht
    have HC := (C.forward _ (hClear t ht)).1.continuousAt
    have HH : Tendsto (fun t : ℝ => A+t•u) (𝓝 t) (𝓝 (A+t•u)) := hFun.continuousAt
    have HHN : ContinuousAt (fun t : ℝ => F (A+t•u)) t := HC.tendsto.comp HH
    exact HHN.norm.continuousWithinAt
  have hW : w∈closedBall A q.R := by
    rw [mem_closedBall,dist_eq_norm,hw]
    linarith only [hρ,hρR]
  have hH : ContinuousAt (fun z => ‖F z‖) w := (C.forward w hW).1.continuousAt.norm
  have hMono : StrictMonoOn R (Icc 0 (2*ρ)) :=
    actual_forward_ray_radius_strictMono D C hdhi hu (by positivity) hρR hSmall
  obtain ⟨t,ht,hEq⟩ := actual_circle_model_radius_has_ray_anchor D C hdhi hρ hρR hρS hu hw
  obtain ⟨τ,_,hC,hNear⟩ := continuous_local_radius_inverse
    (H:=fun z : ℂ => ‖F z‖) (w:=w) hMono hCont ht hEq hH
  exact ⟨τ,hC,hNear⟩

end

#print axioms Nuttall.DeficitI.actual_circle_continuous_same_radius_anchor

end Nuttall.DeficitI
