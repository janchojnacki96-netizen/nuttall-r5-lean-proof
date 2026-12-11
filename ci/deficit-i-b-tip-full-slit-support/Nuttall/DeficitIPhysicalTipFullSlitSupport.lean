import Nuttall.DeficitIPhysicalChartQuantitativeInverse
import Nuttall.DeficitITruncatedDeformation
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-! The closed model disk with its nonpositive real ray removed is
preconnected; the genuine upward vertical point maps into this same
slitted disk under the physical endpoint chart. No assertion about
closure of an individual shifted Airy sector is hidden here. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.AnalyticEndpointChart
noncomputable section

theorem physical_chart_slit_disk_preconnected {s : ℝ} (hs : 0 < s) :
    IsPreconnected (closedBall (0:ℂ) s ∩ Complex.slitPlane) := by
  let z : ℂ := ((s/2:ℝ):ℂ)
  have hzpos : 0 < z.re := by simp [z,hs]
  have hzB : z ∈ closedBall (0:ℂ) s := by
    rw [mem_closedBall,dist_zero_right]
    simp [z,abs_of_pos hs]
    linarith
  have hz : z ∈ closedBall (0:ℂ) s ∩ Complex.slitPlane :=
    ⟨hzB,Complex.mem_slitPlane_iff.mpr (Or.inl hzpos)⟩
  have hstar : StarConvex ℝ z (closedBall (0:ℂ) s ∩ Complex.slitPlane) := by
    intro y hy α β hα hβ hsum
    refine ⟨(convex_closedBall (0:ℂ) s) hzB hy.1 hα hβ hsum,?_⟩
    apply Complex.mem_slitPlane_iff.mpr
    rcases Complex.mem_slitPlane_iff.mp hy.2 with hypos | hyim
    · left
      rw [Complex.add_re,Complex.smul_re,Complex.smul_re]
      change 0 < α*z.re+β*y.re
      by_cases hα₀ : α = 0
      · have hβ₁ : β = 1 := by linarith
        rw [hα₀,hβ₁,zero_mul,one_mul,zero_add]
        exact hypos
      · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hα (Ne.symm hα₀))
          hzpos) (mul_nonneg hβ hypos.le)
    · by_cases hβ₀ : β = 0
      · left
        have hα₁ : α = 1 := by linarith
        rw [hβ₀,hα₁,zero_smul,one_smul,add_zero]
        exact hzpos
      · right
        have hzi : z.im = 0 := by simp [z]
        rw [Complex.add_im,Complex.smul_im,Complex.smul_im]
        change α*z.im+β*y.im ≠ 0
        rw [hzi,mul_zero,zero_add]
        exact mul_ne_zero hβ₀ hyim
  have hPath : IsPathConnected (closedBall (0:ℂ) s ∩ Complex.slitPlane) :=
    hstar.isPathConnected hz
  exact (IsPathConnected.isConnected hPath).2

/-- The normalized upper chart sends the true upward vertical
direction into the OPEN right half-plane, not across its negative slit. -/
theorem physical_upper_chart_vertical_re_pos
    {H : ℂ → ℂ} {t : ℝ} (ht : 0 < t) (hQ : 0 < (chartQ H (I*(t:ℂ))).re) :
    0 < (chartL H ((Real.pi:ℂ)*I) (I*(t:ℂ))).re := by
  let z := chartQ H (I*(t:ℂ))
  let g := (Complex.log z-(Real.pi:ℂ)*I)/3
  let ψ := Real.pi/2+2*g.im
  have hg : g.im=(z.arg-Real.pi)/3 := by
    unfold g
    rw [show (3:ℂ)=((3:ℝ):ℂ) by norm_num,Complex.div_ofReal_im]
    simp [Complex.sub_im,Complex.mul_im,Complex.log_im]
  have hzlo := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hQ)
  have hzhi := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hQ)
  have hψ : ψ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
    constructor <;> dsimp only [ψ] <;> linarith [Real.pi_pos]
  have hcos : Real.cos ψ = -Real.sin (2*g.im) := by
    simp [ψ,Real.cos_add]
  have hRe : (chartL H ((Real.pi:ℂ)*I) (I*(t:ℂ))).re =
      t*Real.exp (2*g.re)*Real.cos ψ := by
    change (I*(t:ℂ)*(Complex.exp g)^2).re = _
    rw [← Complex.exp_nat_mul _ 2,hcos]
    simp [Complex.mul_re,Complex.mul_im,Complex.exp_im] <;> ring
  rw [hRe]
  exact mul_pos (mul_pos ht (Real.exp_pos _)) (Real.cos_pos_of_mem_Ioo hψ)

/-- A positive-distance true vertical point belongs to the image of
the same retained inverse on the closed slit support. -/
theorem physical_upper_chart_vertical_in_slit_inverse
    {H : ℂ → ℂ} {a b r s dlo dhi K : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hQ : ∀ ξ ∈ closedBall (0:ℂ) r, 0 < (chartQ H ξ).re)
    (hL : ContinuousAt (chartL H ((Real.pi:ℂ)*I)) 0)
    (D : PhysicalEndpointInverseCertificate (cartPoint a b)
      (chartL H ((Real.pi:ℂ)*I)) r s dlo dhi K) :
    ∃ t > 0,
      let w := cartPoint a (b+t)
      let l := chartL H ((Real.pi:ℂ)*I) (w-cartPoint a b)
      l ∈ closedBall (0:ℂ) s ∩ Complex.slitPlane ∧ l.re > 0 ∧ D.Z l = w := by
  let A := cartPoint a b
  let L := chartL H ((Real.pi:ℂ)*I)
  obtain ⟨δ,hδ,hLδ⟩ := Metric.continuousAt_iff.mp hL s hs
  let t := min (r/2) (δ/2)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htr : t ≤ r := (min_le_left _ _).trans (by linarith)
  have htδ : t < δ := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨t,ht,?_⟩
  intro w l
  have hξ : w-A = I*(t:ℂ) := by
    unfold w A cartPoint
    push_cast
    ring
  have hLen : ‖w-A‖ = t := by
    rw [hξ,Complex.norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,one_mul]
  have hL0 : L 0 = 0 := by simp [L,chartL]
  have hDist : dist (w-A) 0 < δ := by
    rw [dist_zero_right,hLen]
    exact htδ
  have hl : l ∈ closedBall (0:ℂ) s := by
    have h := hLδ hDist
    change dist l (L 0) < s at h
    rw [hL0] at h
    exact h.le
  have hξB : I*(t:ℂ) ∈ closedBall (0:ℂ) r := by
    rw [mem_closedBall,dist_zero_right,← hξ,hLen]
    exact htr
  have hlre : 0 < l.re := by
    dsimp only [l]
    rw [hξ]
    exact physical_upper_chart_vertical_re_pos ht (hQ _ hξB)
  have hwB : w ∈ closedBall A r := by
    rw [mem_closedBall,dist_eq_norm,hLen]
    exact htr
  exact ⟨⟨hl,Complex.mem_slitPlane_iff.mpr (Or.inl hlre)⟩,hlre,D.left w hwB hl⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_chart_slit_disk_preconnected
#print axioms Nuttall.DeficitI.physical_upper_chart_vertical_re_pos
#print axioms Nuttall.DeficitI.physical_upper_chart_vertical_in_slit_inverse
