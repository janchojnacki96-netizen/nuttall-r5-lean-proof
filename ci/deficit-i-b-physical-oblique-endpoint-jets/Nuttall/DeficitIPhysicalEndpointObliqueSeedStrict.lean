import Nuttall.DeficitIPhysicalEndpointObliqueSeedIntegrand

namespace Nuttall.DeficitI
open Complex Set MeasureTheory Filter PhaseGraphSlope EndpointMultiplier
open scoped Interval Topology
noncomputable section

/-- Exact strict signed seed for the upper physical endpoint. The integral
alone is strict, since the scalar seed is strictly positive at t=0. -/
theorem physical_endpoint_multiplier_oblique_seed_strict
    {a b u h R ε : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hu : 0 < u)
    (hh : 0 ≤ h) (hR : 0 < R) (hε : 0 < ε) :
    let A : ℂ := ⟨a,b⟩
    let G : ℂ → ℂ := fun ξ => phaseM u h R ε (A+ξ)
    let M := G 0
    let M' := deriv G 0
    0 < 2*b*(M'.re+M'.im)+2*M.im+M.re := by
  intro A G M M'
  let D : ℝ → ℂ := phaseDenom u h A
  let U : ℝ → ℂ := fun t => (D t)⁻¹
  let V : ℝ → ℂ := fun t => -(t:ℂ)/(D t)^2
  let L : ℂ →L[ℝ] ℝ := (2*b) • (Complex.reCLM + Complex.imCLM)
  let K : ℂ →L[ℝ] ℝ := (2 : ℝ) • Complex.imCLM + Complex.reCLM
  have hL (z : ℂ) : L z = 2*b*(z.re+z.im) := by simp [L] <;> ring
  have hK (z : ℂ) : K z = 2*z.im+z.re := by
    simp [K]
  have hne (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : D t ≠ 0 := by
    have hLower := phaseDenom_endpoint_lower (A:=A) (d:=min u b/2) hu hh ha
      (by linarith only [min_le_left u b])
      (by change 2*(min u b/2) ≤ |b|; rw [abs_of_pos hb]; linarith only [min_le_right u b]) ht
    intro hz
    change D t = 0 at hz
    change min u b/2 ≤ ‖D t‖ at hLower
    rw [hz, norm_zero] at hLower
    linarith only [hLower, lt_min hu hb]
  have hDc : ContinuousOn D (Icc (0:ℝ) 1) := by
    unfold D phaseDenom
    fun_prop
  have hUc : ContinuousOn U (Icc (0:ℝ) 1) := hDc.inv₀ hne
  have hVc : ContinuousOn V (Icc (0:ℝ) 1) := by
    exact (show ContinuousOn (fun t : ℝ => -(t:ℂ)) (Icc 0 1) by fun_prop).div₀
      (hDc.pow 2) (fun t ht => pow_ne_zero 2 (hne t ht))
  have hUi : IntervalIntegrable U volume 0 1 := hUc.intervalIntegrable_of_Icc (by norm_num : (0:ℝ) ≤ 1)
  have hVi : IntervalIntegrable V volume 0 1 := hVc.intervalIntegrable_of_Icc (by norm_num : (0:ℝ) ≤ 1)
  have hFVc : ContinuousOn (fun t => L (V t)) (Icc (0:ℝ) 1) :=
    L.continuous.comp_continuousOn hVc
  have hFUc : ContinuousOn (fun t => K (U t)) (Icc (0:ℝ) 1) :=
    K.continuous.comp_continuousOn hUc
  have hSeed (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      L (V t)+K (U t) = (D t).re * (((D t).re-2*(D t).im)^2+(D t).im^2) /
        ((D t).re^2+(D t).im^2)^2 := by
    have him : (D t).im = t*b := by simp [D, phaseDenom,A,Complex.mul_im]
    have hq := physical_endpoint_multiplier_oblique_seed_integrand (D t).re (D t).im t b him
      (show (⟨(D t).re,(D t).im⟩ : ℂ)≠0 from hne t ht)
    have he : (⟨(D t).re,(D t).im⟩ : ℂ) = D t := by apply Complex.ext <;> rfl
    simpa only [hL,hK,U,V,he,div_eq_mul_inv,inv_pow,add_assoc] using hq
  have hRe (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ (D t).re := by
    have he : (D t).re=(1-t)*(u+h*t)+t*a := by simp [D,phaseDenom,A,Complex.mul_re]
    rw [he]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2)
      (add_nonneg hu.le (mul_nonneg hh ht.1))) (mul_nonneg ht.1 ha)
  have hIntegral : 0 < ∫ t in (0:ℝ)..1, (L (V t)+K (U t)) := by
    apply intervalIntegral.integral_pos (by norm_num) (hFVc.add hFUc)
    · intro t ht
      change 0 ≤ L (V t)+K (U t)
      rw [hSeed t (Ioc_subset_Icc_self ht)]
      exact div_nonneg (mul_nonneg (hRe t (Ioc_subset_Icc_self ht))
        (add_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)
    · have h0 : (0:ℝ) ∈ Icc 0 1 := by norm_num
      refine ⟨0,h0,?_⟩
      change 0 < L (V 0)+K (U 0)
      rw [hSeed 0 h0]
      have hD0 : D 0 = (u:ℂ) := by simp [D,phaseDenom]
      rw [hD0, Complex.ofReal_re, Complex.ofReal_im]
      simp only [mul_zero,sub_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero]
      exact div_pos (mul_pos hu (pow_pos hu 2)) (pow_pos (pow_pos hu 2) 2)
  have hRat : 0 ≤ L (-(1:ℂ)/A^2) + K A⁻¹ := by
    have ha0 : A ≠ 0 := by
      intro he
      have := congrArg Complex.im he
      exact hb.ne' this
    have hr := physical_endpoint_multiplier_oblique_seed_integrand a b 1 b (by ring) ha0
    have heq : L (-(1:ℂ)/A^2) + K A⁻¹ = a*((a-2*b)^2+b^2)/(a^2+b^2)^2 := by
      simpa only [hL,hK,A,Complex.ofReal_one,div_eq_mul_inv,inv_pow,add_assoc] using hr
    rw [heq]
    exact div_nonneg (mul_nonneg ha (add_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)
  have hDer := Filter.Eventually.self_of_nhds (phaseM_hasDerivAt_eventually_endpoint
    (u:=u) (h:=h) (R:=R) (ε:=ε) (A:=A) hu hh ha
    (by change 0 < |b|; rwa [abs_of_pos hb]))
  have hM' : M' = (2/R:ℝ) • (-(1:ℂ)/A^2) + ε • (∫ t in (0:ℝ)..1, V t) := by
    simpa only [M',G,add_zero,V,D,Complex.real_smul] using hDer.deriv
  have hM : M = (2/R:ℝ) • A⁻¹ + ε • (∫ t in (0:ℝ)..1, U t) := by
    simp only [M,G,add_zero,phaseM,U,D,Complex.real_smul]
  have hIntEq :
      L (∫ t in (0:ℝ)..1, V t) + K (∫ t in (0:ℝ)..1, U t) =
        ∫ t in (0:ℝ)..1, (L (V t)+K (U t)) := by
    rw [intervalIntegral.integral_add
      (hFVc.intervalIntegrable_of_Icc (by norm_num)) (hFUc.intervalIntegrable_of_Icc (by norm_num))]
    exact congrArg₂ (·+·) (L.intervalIntegral_comp_comm hVi).symm (K.intervalIntegral_comp_comm hUi).symm
  suffices H : 0 < L M' + K M by
    rw [hL, hK] at H
    linarith only [H]
  have hEq : L M' + K M = (2/R)*(L (-(1:ℂ)/A^2) + K A⁻¹) +
      ε*(L (∫ t in (0:ℝ)..1, V t) + K (∫ t in (0:ℝ)..1, U t)) := by
    rw [hM', hM]
    simp only [map_add,map_smul,smul_eq_mul]
    ring
  rw [hEq,hIntEq]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (div_nonneg (by norm_num) hR.le) hRat)
    (mul_pos hε hIntegral)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_endpoint_multiplier_oblique_seed_strict
