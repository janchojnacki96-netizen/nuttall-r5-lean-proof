import Nuttall.DeficitIPhysicalTipAngularDerivative
import Nuttall.DeficitITruncatedDeformation

/-! The actual upper vertical is strictly outgoing in model radius near
the tip. This is derived from the chart derivative at the origin, not
assumed as a wedge or trace sign. -/
namespace Nuttall.DeficitI

open Complex Filter Metric Set
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.AnalyticEndpointChart
open scoped Topology
noncomputable section

theorem physical_upper_vertical_radial_growth
    {a b r s dlo dhi K : ℝ} {H : ℂ → ℂ}
    (hr : 0 < r) (hs : 0 < s)
    (hA : AnalyticAt ℂ (chartL H ((Real.pi:ℂ)*I)) 0)
    (hNonzero : deriv (chartL H ((Real.pi:ℂ)*I)) 0 ≠ 0)
    (D : PhysicalEndpointInverseCertificate (cartPoint a b)
      (chartL H ((Real.pi:ℂ)*I)) r s dlo dhi K) :
    let L := chartL H ((Real.pi:ℂ)*I)
    let λ := fun t : ℝ => L (I*(t:ℂ))
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      λ t ∈ ball (0:ℂ) s ∧
      D.Z (λ t) = cartPoint a (b+t) ∧
      0 < (D.Z₁ (λ t)*λ t).im ∧
      ∃ c > 0, HasDerivAt (fun x : ℝ => Complex.normSq (λ x)) c t := by
  intro L λ
  let ξ : ℝ → ℂ := fun t => I*(t:ℂ)
  let p := deriv L 0
  have hL₀ : L 0 = 0 := by simp [L,chartL]
  have hλ₀ : λ 0 = 0 := by simpa [λ] using hL₀
  have hξ₀ : ξ 0 = 0 := by simp [ξ]
  have hLine (x : ℝ) : HasDerivAt ξ I x := by
    simpa only [ξ,Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one] using
      (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul I
  have hLder : HasDerivAt L p 0 := hA.differentiableAt.hasDerivAt
  have hLAt : HasDerivAt L p (ξ 0) := by rw [hξ₀]; exact hLder
  have hλ : HasDerivAt λ (I*p) 0 := by
    simpa only [λ,ξ,Function.comp_def,smul_eq_mul] using hLAt.scomp (0:ℝ) (hLine 0)
  have hλLim : Tendsto λ (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [← hλ₀]
    exact hλ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hξLim : Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [← hξ₀]
    exact (hLine 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hZlim : Tendsto D.Z₁ (𝓝 (0:ℂ)) (𝓝 (D.Z₁ 0)) :=
    (D.second 0 (mem_closedBall_self hs.le)).1.continuousAt
  have hSlope : Tendsto (fun t : ℝ => t⁻¹ • λ t) (𝓝[>] (0:ℝ)) (𝓝 (I*p)) := by
    simpa only [zero_add,hλ₀,sub_zero] using hλ.tendsto_slope_zero_right
  have hP0 : D.Z₁ 0*(I*p) = I := by
    rw [D.centerDerivative]
    change p⁻¹*(I*p) = I
    calc
      _ = I*(p⁻¹*p) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hNonzero,mul_one]
  have hProd : Tendsto (fun t => D.Z₁ (λ t)*(t⁻¹ • λ t)) (𝓝[>] (0:ℝ)) (𝓝 I) := by
    rw [← hP0]
    exact (hZlim.comp hλLim).mul hSlope
  have hImag : Tendsto Complex.im (𝓝 I) (𝓝 (1:ℝ)) := by
    simpa only [Complex.I_im] using
      (Complex.continuous_im.continuousAt : ContinuousAt Complex.im I)
  have hPos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < (D.Z₁ (λ t)*(t⁻¹ • λ t)).im :=
    (hImag.comp hProd).eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))
  have hλBall : ∀ᶠ t in 𝓝[>] (0:ℝ), λ t ∈ ball (0:ℂ) s :=
    hλLim.eventually (ball_mem_nhds _ hs)
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), t < r :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds hr)
  have hξAn : ∀ᶠ t in 𝓝[>] (0:ℝ), AnalyticAt ℂ L (ξ t) :=
    hξLim.eventually hA.eventually_analyticAt
  filter_upwards [self_mem_nhdsWithin, hPos, hλBall, hsmall, hξAn] with
    t ht hPosT hBall htR hAnal
  have ht₀ : 0 < t := ht
  have hgrow : 0 < (D.Z₁ (λ t)*λ t).im := by
    have he : D.Z₁ (λ t)*(t⁻¹ • λ t) = ((t⁻¹:ℝ):ℂ)*(D.Z₁ (λ t)*λ t) := by
      rw [Complex.real_smul]
      ring
    rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at hPosT
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht₀).le hn
    exact (not_lt_of_ge hh) hPosT
  let w := cartPoint a (b+t)
  have hξe : w-cartPoint a b=ξ t := by unfold w cartPoint ξ; push_cast; ring
  have hwB : w ∈ closedBall (cartPoint a b) r := by
    rw [mem_closedBall,dist_eq_norm,hξe]
    simpa [ξ,Complex.norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht₀] using htR.le
  have hλB : λ t ∈ closedBall (0:ℂ) s := ball_subset_closedBall hBall
  have hZ : D.Z (λ t)=w := by
    have hlw : L (w-cartPoint a b) ∈ closedBall (0:ℂ) s := by
      rw [hξe]
      exact hλB
    have h := D.left w hwB hlw
    rwa [hξe] at h
  refine ⟨hBall,hZ,hgrow,?_⟩
  let m := deriv L (ξ t)
  have hm : D.Z₁ (λ t)=m⁻¹ := by
    rw [(D.first _ hλB).2,hZ,hξe]
  have hm₀ : m ≠ 0 := by
    intro he
    rw [hm,he,inv_zero,zero_mul,Complex.zero_im] at hgrow
    exact (lt_irrefl _) hgrow
  have hmN : 0 < Complex.normSq m := Complex.normSq_pos.mpr hm₀
  have hRate : 0 < (λ t).im*m.re-(λ t).re*m.im := by
    have he : ((m⁻¹)*λ t).im*Complex.normSq m =
        (λ t).im*m.re-(λ t).re*m.im := by
      rw [Complex.mul_im,Complex.inv_re,Complex.inv_im]
      field_simp [hmN.ne'] <;> ring
    rw [← he]
    exact mul_pos (by rwa [← hm]) hmN
  have hDt : HasDerivAt L m (ξ t) := hAnal.differentiableAt.hasDerivAt
  have hλDt : HasDerivAt λ (I*m) t := by
    simpa only [λ,ξ,Function.comp_def,smul_eq_mul] using hDt.scomp t (hLine t)
  have hRder := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hλDt
  have hIder := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hλDt
  let c := 2*((λ t).im*m.re-(λ t).re*m.im)
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  convert (hRder.pow 2).add (hIder.pow 2) using 1 <;>
    simp [Function.comp_def,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,c,pow_two] <;> ring

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_vertical_radial_growth
