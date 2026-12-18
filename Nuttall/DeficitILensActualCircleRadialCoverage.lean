import Nuttall.DeficitILensActualCircleChartGuards

/-! Every model radius on one physical circle is attained by the
same physical outward radius before its doubled endpoint. This is
the radial coverage needed by the true, varying-angle Airy wedge.
No monotonicity of the forward vertical radius or wedge sign is
inferred from this existence statement. -/
namespace Nuttall.DeficitI

open Complex Set Metric Filter
open scoped Topology
open Nuttall.DeficitI.LensCommonCollar

noncomputable section

set_option autoImplicit false

private theorem inverse_relative_radial_bounds
    {A : ℂ} {L : ℂ→ℂ} {r S dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r S dlo dhi K)
    (hS : 0≤S) (hdhi : 0<dhi) {l : ℂ} (hl : l∈closedBall (0:ℂ) S) :
    (7/8:ℝ)*‖D.Z₁ 0‖*‖l‖ ≤ ‖D.Z l-A‖ ∧
      ‖D.Z l-A‖ ≤ (9/8:ℝ)*‖D.Z₁ 0‖*‖l‖ := by
  let u := Complex.exp ((l.arg:ℂ)*Complex.I)
  have hu : ‖u‖=1 := by
    simp [u,Complex.norm_exp,Complex.mul_re]
  have ha : D.Z₁ 0≠0 :=
    norm_pos_iff.mp ((inv_pos.mpr hdhi).trans_le D.centerSpeedLower)
  have D' := cauchyLensRayData_of_chart hS ha hu D.zero
    (fun z hz => (D.first z hz).1) D.relativeFirst
  have hPolar : u*(‖l‖:ℂ)=l := by
    rw [mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I l
  have hR : ‖l‖∈Icc 0 S := ⟨norm_nonneg _,by
    simpa only [mem_closedBall,dist_zero_right] using hl⟩
  simpa only [norm_mul,hu,mul_one,hPolar] using D'.radius_bounds hR

/-- A common physical chart and the same inverse distortion give
a strict margin against the radius at `A+2ρu` for any unit
outward direction `u` (in particular `+i` or `−i`). The two
doubled-radius guards are explicit. -/
theorem actual_circle_model_radius_lt_doubled_ray
    {q : Scales} {A w u : ℂ} {L F F₁ F₂ : ℂ→ℂ} {σ dlo dhi ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (C : Chart q A F F₁ F₂ D.Z D.Z₁ σ)
    (hdhi : 0<dhi) (hρ : 0<ρ) (hρR : 2*ρ≤q.R) (hρS : q.U*(2*ρ)≤q.S)
    (hu : ‖u‖=1) (hw : ‖w-A‖=ρ) :
    ‖F w‖<‖F (A+(2*ρ:ℝ)•u)‖ := by
  have hS : 0≤q.S := (mul_nonneg q.U_pos.le (by positivity)).trans hρS
  have hW (z : ℂ) (hz : ‖z-A‖≤2*ρ) :
      z∈closedBall A q.R ∧ F z∈closedBall (0:ℂ) q.S := by
    have hZ : z∈closedBall A q.R := by
      rw [mem_closedBall,dist_eq_norm]
      exact hz.trans hρR
    refine ⟨hZ,?_⟩
    rw [mem_closedBall,dist_zero_right]
    exact (C.forward_norm_le_dist_tip hZ).trans
      ((mul_le_mul_of_nonneg_left hz q.U_pos.le).trans hρS)
  let v := A+(2*ρ:ℝ)•u
  have hv : ‖v-A‖=2*ρ := by
    simp only [v,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,hu,mul_one]
    exact abs_of_nonneg (by positivity)
  obtain ⟨hwR,hwS⟩ := hW w (by rw [hw]; linarith only [hρ])
  obtain ⟨hvR,hvS⟩ := hW v hv.le
  have H₁ := (inverse_relative_radial_bounds D hS hdhi hwS).1
  have H₂ := (inverse_relative_radial_bounds D hS hdhi hvS).2
  rw [C.left w hwR hwS,hw] at H₁
  rw [C.left v hvR hvS,hv] at H₂
  by_contra! h
  have H₃ := mul_le_mul_of_nonneg_left h (by positivity : 0≤(7/8:ℝ)*‖D.Z₁ 0‖)
  nlinarith only [H₁,H₂,H₃,hρ]

/-- Exact radial coverage in the physical parameter before `2ρ`.
For the Airy exit wedge take `u=i` on top and `u=−i` on the
bottom. Uniqueness and continuity of this radial anchor are separate. -/
theorem actual_circle_model_radius_has_ray_anchor
    {q : Scales} {A w u : ℂ} {L F F₁ F₂ : ℂ→ℂ} {σ dlo dhi ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (C : Chart q A F F₁ F₂ D.Z D.Z₁ σ)
    (hdhi : 0<dhi) (hρ : 0<ρ) (hρR : 2*ρ≤q.R) (hρS : q.U*(2*ρ)≤q.S)
    (hu : ‖u‖=1) (hw : ‖w-A‖=ρ) :
    ∃ t∈Ioo 0 (2*ρ), ‖F (A+t•u)‖=‖F w‖ := by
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
  have h0 : R 0=0 := by
    have HS : 0≤q.S := (mul_nonneg q.U_pos.le (by positivity)).trans hρS
    have H := C.right 0 (mem_closedBall_self HS)
    rw [C.zero] at H
    simp [R,H]
  have hwRad : 0<‖F w‖ := by
    by_contra! h
    have hW : w∈closedBall A q.R := by
      rw [mem_closedBall,dist_eq_norm,hw]
      linarith only [hρ,hρR]
    have H : F w=0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    have HS : 0≤q.S := (mul_nonneg q.U_pos.le (by positivity)).trans hρS
    have H' : F w∈closedBall (0:ℂ) q.S := by rw [H]; exact mem_closedBall_self HS
    have H'' := C.left w hW H'
    rw [H,C.zero] at H''
    rw [← H'',sub_self,norm_zero] at hw
    linarith only [hρ,hw]
  have hDoub : ‖F w‖<R (2*ρ) := actual_circle_model_radius_lt_doubled_ray D C hdhi hρ hρR hρS hu hw
  obtain ⟨t,ht,hEq⟩ := intermediate_value_Icc (by positivity : 0≤2*ρ) hCont
    (show ‖F w‖∈Icc (R 0) (R (2*ρ)) from ⟨by rw [h0]; exact hwRad.le,hDoub.le⟩)
  have ht₀ : t≠0 := by
    intro H
    rw [H,h0] at hEq
    linarith only [hwRad,hEq]
  have ht₂ : t≠2*ρ := by
    intro H
    rw [H] at hEq
    exact (ne_of_gt hDoub) hEq
  exact ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm ht₀),lt_of_le_of_ne ht.2 ht₂⟩,hEq⟩

end

#print axioms Nuttall.DeficitI.actual_circle_model_radius_lt_doubled_ray
#print axioms Nuttall.DeficitI.actual_circle_model_radius_has_ray_anchor

end Nuttall.DeficitI
