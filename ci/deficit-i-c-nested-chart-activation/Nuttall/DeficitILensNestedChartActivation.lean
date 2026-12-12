import Nuttall.DeficitILensCommonCollar
import Nuttall.DeficitIPhysicalChartQuantitativeInverse

/-! Common fixed collar scales from the nested physical inverse.
Only already certified forward and inverse data are translated to
the collar interface. No branch, support or contour is selected. -/

noncomputable section

namespace Nuttall.DeficitI.LensCommonCollar

open Complex Metric Set

/-- Central/local parameter constants are fixed before ρ is chosen.
Keep the additional actual inward horizontal smallness explicitly. -/
theorem exists_guarded_nested_scales
    {r S V my U K T mx c₁ dhi : ℝ}
    (hr : 0 < r) (hS : 0 < S) (hV : 0 < V) (hmy : 0 < my)
    (hU : 0 < U) (hK : 0 ≤ K) (hT : 0 < T) (hmx : 0 < mx)
    (hc₁ : 0 < c₁) :
    ∃ q : Scales, q.R=r ∧ q.S=S ∧ q.V=V ∧ q.my=my ∧ q.U=U ∧ q.K=K ∧
      q.c₁=c₁ ∧ q.C₁=max (2*c₁) (2*dhi) ∧
      0<q.C₁ ∧ 2*q.c₁≤q.C₁ ∧ 2*dhi≤q.C₁ ∧ q.t₁≤T/2 ∧ q.t₁<T ∧
      ∃ rρ>0, ∀ ρ∈Ioc 0 rρ,
        ρ∈Ioc 0 q.ρmax ∧ q.c₁*ρ/q.m≤mx*q.t₀/2 := by
  obtain ⟨t₀,t₁,ht₀,ht₀₁,ht₁S,ht₁R,ht₁T⟩ := exists_fixed_radial_band hr hS hV hT
  let C₁ := max (2*c₁) (2*dhi)
  have hC : 0<C₁ := (mul_pos (by norm_num) hc₁).trans_le (le_max_left _ _)
  let q : Scales :=
    { R := r, S := S, V := V, my := my, U := U, K := K, t₀ := t₀, t₁ := t₁,
      c₁ := c₁, C₁ := C₁, t₀_pos := ht₀, t₀_lt_t₁ := ht₀₁, t₁_lt_S := ht₁S,
      V_pos := hV, my_pos := hmy, U_pos := hU, K_nonneg := hK,
      physical_clearance := ht₁R, c₁_pos := hc₁, C₁_nonneg := hC.le }
  refine ⟨q,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hC,le_max_left _ _,le_max_right _ _,
    ht₁T,ht₁T.trans_lt (by linarith only [hT]),?_⟩
  let r₀ := q.m*mx*q.t₀/(2*q.c₁)
  have hr₀ : 0<r₀ := by dsimp [r₀]; positivity [q.m_pos,q.t₀_pos,q.c₁_pos]
  let rρ := min q.ρmax r₀
  refine ⟨rρ,lt_min q.ρmax_pos hr₀,?_⟩
  intro ρ hρ
  refine ⟨⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩,?_⟩
  have hRho : ρ≤r₀ := hρ.2.trans (min_le_right _ _)
  have H := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) q.c₁_pos)).mp hRho
  apply (div_le_iff₀ q.m_pos).mpr
  nlinarith only [H]

/-- The already selected physical inverse is installed without
changing the forward function, derivatives, radius or orientation. -/
theorem Chart.of_nested_physical_coordinates
    {q : Scales} {A : ℂ} {L : ℂ → ℂ} {dlo dhi σ : ℝ}
    (D : PhysicalEndpointInverseCertificate A L q.R q.S dlo dhi q.K)
    (hdhi : 0 < dhi) (hσ : σ=1 ∨ σ= -1)
    (hV : q.V=((8/9:ℝ)*dlo)⁻¹) (hmy : q.my=dhi⁻¹/4)
    (hY : ‖D.Z₁ 0‖/2 ≤ σ*(D.Z₁ 0).im)
    (hF : ∀ z ∈ closedBall (0:ℂ) q.R, AnalyticAt ℂ L z ∧
      ‖deriv L z‖≤q.U ∧ ‖deriv (deriv L) z‖≤q.K) :
    Chart q A (fun z => L (z-A)) (fun z => deriv L (z-A))
      (fun z => deriv (deriv L) (z-A)) D.Z D.Z₁ σ := by
  refine ⟨hσ,D.zero,(fun z hz => (D.right z hz).2),D.left,?_,D.first,?_,
    D.relativeFirst,hY,?_⟩
  · intro z hz
    have hz' : z-A ∈ closedBall (0:ℂ) q.R := by
      simpa only [Metric.mem_closedBall,dist_eq_norm,sub_zero] using hz
    obtain ⟨hAn,hDer,hK⟩ := hF (z-A) hz'
    have hTrans := (hasDerivAt_id' z).sub_const A
    have hF₁ : HasDerivAt (fun w => L (w-A)) (deriv L (z-A)) z := by
      simpa only [Function.comp_def,mul_one] using hAn.differentiableAt.hasDerivAt.comp z hTrans
    have hF₂ : HasDerivAt (fun w => deriv L (w-A)) (deriv (deriv L) (z-A)) z := by
      simpa only [Function.comp_def,mul_one] using hAn.deriv.differentiableAt.hasDerivAt.comp z hTrans
    exact ⟨hF₁,hDer,hF₂,hK⟩
  · intro p hp v hv
    rw [hV,← div_eq_inv_mul]
    exact (D.distortion p hp v hv).2
  · rw [hmy]
    have hC := D.centerSpeedLower
    linarith only [hC,inv_pos.mpr hdhi]

end Nuttall.DeficitI.LensCommonCollar

#print axioms Nuttall.DeficitI.LensCommonCollar.exists_guarded_nested_scales
#print axioms Nuttall.DeficitI.LensCommonCollar.Chart.of_nested_physical_coordinates
