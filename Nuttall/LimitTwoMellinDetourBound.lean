import Nuttall.LimitTwoMellinAxialTail
import Nuttall.LimitTwoMellinDetourGap

/-! Uniform exponential loss for the actual full-theta integrand on
a square detour and every spectral point in its left annulus. -/
namespace Nuttall.LimitTwo

open Complex Filter Set
open scoped Topology Interval

theorem eventually_frozenMellin_left_detour_annulus_of_RR (T X : ℝ) (hX : 0≤X) :
    ∃ b C : ℝ, 0<b ∧ b≤1/2 ∧ 0<C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t∈Ioc (0:ℝ) T, ∀ Z > (0:ℝ),
          let a := criticalWindowRadius q
          |mellinModePhaseCoordinate a Z t|≤X →
          ∀ z : ℂ, b≤‖z‖ → ‖z‖≤2*b → z.re≤0 →
            ‖frozenMellinIntegrand (Finset.range (q+1)) q a t Z ((a:ℂ)*z)‖ ≤
              C*Real.exp (((a:ℝ)+3/2)*Real.log (a:ℝ)+t+
                (a:ℝ)*((mellinBasePhase mellinBaseUpperSaddle 0).re-1/2)) := by
  let S₀ := (mellinBasePhase mellinBaseUpperSaddle 0).re
  obtain ⟨b,hb,hb₁,HB⟩ := exists_mellinBasePhase_small_detour X (S₀-1) hX
  obtain ⟨C,hC,HC⟩ := mellinLocalAmplitude_poly_bound_of_sector hb
    (by norm_num : 0<(1/2:ℝ)) (by norm_num) X
  let C' := C*(1+2*b)^2
  have hC' : 0<C' := by unfold C'; positivity
  refine ⟨b,C',hb,hb₁,hC',?_⟩
  have hA := tendsto_criticalWindowRadius_atTop
  filter_upwards [hA.eventually HC,
    hA.eventually ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (10/b))),
    eventually_frozenThetaInverseSymbol_exp_small_of_RR T b (1/2) hb (by norm_num),
    eventually_criticalFloor_bounds]
      with q HA HL HS HF r hr hRR t ht Z hZ a hx z hz hZ₂ hZR
  let x := mellinModePhaseCoordinate a Z t
  let P := ((a:ℝ)+3/2)*Real.log (a:ℝ)+t
  let w := (a:ℂ)*(-z/4)
  have ha : 0<a := zero_lt_one.trans_le HF.2.2.1
  have haR : 0<(a:ℝ) := by exact_mod_cast ha
  have hz₀ : z≠0 := norm_pos_iff.mp (hb.trans_le hz)
  have hw : ‖w‖=(a:ℝ)*‖z‖/4 := by
    unfold w
    rw [norm_mul,Complex.norm_natCast,norm_div,norm_neg]
    norm_num
    ring
  have hs : (2*(1/2:ℝ)-1)*‖w‖≤w.re := by
    unfold w
    rw [show (4:ℂ)=((4:ℝ):ℂ) by norm_num,Complex.mul_re,Complex.div_ofReal_re]
    simp only [Complex.natCast_re,Complex.natCast_im,Complex.neg_re,zero_mul,sub_zero]
    norm_num
    positivity [neg_nonneg.mpr hZR]
  have hwL : max 1 (2*(5/4:ℝ))≤‖w‖ := by
    norm_num
    rw [hw]
    have HH := (div_le_iff₀ hb).mp HL
    have HH' := mul_le_mul_of_nonneg_left hz haR.le
    linarith only [HH,HH']
  have HPsi := HS r hr hRR t ht z hz
  have HAm := HA z hz hs x hx
  have HAm' : ‖mellinLocalAmplitude a z x‖ ≤ C' := HAm.trans (by
    unfold C'
    gcongr)
  have HGap : (mellinBasePhase z x).re≤S₀-1 := HB z hz hZ₂ x hx
  rw [frozenMellinIntegrand_eq_local_phase ha hZ t hz₀ (by norm_num) (by norm_num) hs hwL]
  simp only [norm_mul,Complex.norm_exp,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Complex.natCast_re,Complex.natCast_im]
  rw [show ((3/2:ℂ)).re=3/2 by norm_num]
  change Real.exp P*‖frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*z)‖*
    Real.exp ((a:ℝ)*(mellinBasePhase z x).re)*‖mellinLocalAmplitude a z x‖ ≤ _
  calc
    _ ≤ Real.exp P*Real.exp ((1/2:ℝ)*(a:ℝ))*Real.exp ((a:ℝ)*(S₀-1))*C' := by gcongr
    _ = _ := by
      simp_rw [← Real.exp_add]
      have E : P+(1/2:ℝ)*(a:ℝ)+(a:ℝ)*(S₀-1) = P+(a:ℝ)*(S₀-1/2) := by ring
      rw [E,mul_comm]

/-- The oriented finite square detour, without either axial ray. -/
noncomputable def squareDetourIntegral (f : ℂ → ℂ) (b : ℝ) : ℂ :=
  -mellinHorizontal f (-b) 0 (-b) + Complex.I • mellinVertical f (-b) (-b) b +
    mellinHorizontal f (-b) 0 b

private theorem norm_rectPoint_le {x y b : ℝ} (hx : |x|≤b) (hy : |y|≤b) :
    ‖(x:ℂ)+(y:ℂ)*Complex.I‖≤2*b := by
  exact (norm_add_le ..).trans (by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    linarith only [hx,hy])

/-- A pointwise upper bound on the full annulus controls the integrated
detour. Its three lengths give the factor (4b). -/
theorem norm_squareDetourIntegral_le {f : ℂ → ℂ} {b M : ℝ} (hb : 0<b)
    (H : ∀ z : ℂ, b≤‖z‖ → ‖z‖≤2*b → z.re≤0 → ‖f z‖≤M) :
    ‖squareDetourIntegral f b‖≤4*b*M := by
  have hHor (s : ℝ) (hs : |s|=b) : ‖mellinHorizontal f (-b) 0 s‖≤M*b := by
    unfold mellinHorizontal
    have HA : ∀ x∈Ι (-b) (0:ℝ), ‖f ((x:ℂ)+(s:ℂ)*Complex.I)‖≤M := by
      intro x hx
      rw [uIoc_of_le (neg_nonpos.mpr hb.le)] at hx
      have hX : |x|≤b := abs_le.mpr ⟨hx.1.le,hx.2.trans hb.le⟩
      have HZ : ((x:ℂ)+(s:ℂ)*Complex.I).im=s := by simp
      have HRe : ((x:ℂ)+(s:ℂ)*Complex.I).re=x := by simp
      apply H _ _ (norm_rectPoint_le hX hs.le)
      · rw [HRe]; exact hx.2
      · simpa only [HZ,hs] using Complex.abs_im_le_norm ((x:ℂ)+(s:ℂ)*Complex.I)
    simpa [abs_of_pos hb] using intervalIntegral.norm_integral_le_of_norm_le_const HA
  have hVer : ‖mellinVertical f (-b) (-b) b‖≤M*(2*b) := by
    unfold mellinVertical
    have HA : ∀ y∈Ι (-b) b, ‖f (((-b:ℝ):ℂ)+(y:ℂ)*Complex.I)‖≤M := by
      intro y hy
      rw [uIoc_of_le (by linarith only [hb])] at hy
      have HRe : (((-b:ℝ):ℂ)+(y:ℂ)*Complex.I).re = -b := by simp
      apply H
      · simpa [HRe,abs_of_pos hb] using Complex.abs_re_le_norm (((-b:ℝ):ℂ)+(y:ℂ)*Complex.I)
      · apply norm_rectPoint_le _ (abs_le.mpr ⟨hy.1.le,hy.2⟩)
        simp [abs_of_pos hb]
      · rw [HRe]; exact neg_nonpos.mpr hb.le
    have HH := intervalIntegral.norm_integral_le_of_norm_le_const HA
    rw [abs_of_nonneg (by linarith only [hb])] at HH
    convert HH using 1 <;> ring
  have hNeg := hHor (-b) (by simp [abs_of_pos hb])
  have hPos := hHor b (abs_of_pos hb)
  unfold squareDetourIntegral
  calc
    _ ≤ ‖-mellinHorizontal f (-b) 0 (-b)+Complex.I • mellinVertical f (-b) (-b) b‖+
      ‖mellinHorizontal f (-b) 0 b‖ := norm_add_le ..
    _ ≤ (‖-mellinHorizontal f (-b) 0 (-b)‖+‖Complex.I • mellinVertical f (-b) (-b) b‖)+
      ‖mellinHorizontal f (-b) 0 b‖ := add_le_add_left (norm_add_le ..) _
    _ ≤ 4*b*M := by
      rw [norm_neg,smul_eq_mul,norm_mul,Complex.norm_I,one_mul]
      linarith only [hNeg,hPos,hVer]

/-- Actual **integrated** bound on the scaled square detour. No
cancellation of its three components is needed for this estimate. -/
theorem eventually_frozenMellin_square_detour_of_RR (T X : ℝ) (hX : 0≤X) :
    ∃ b C : ℝ, 0<b ∧ b≤1/2 ∧ 0<C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t∈Ioc (0:ℝ) T, ∀ Z > (0:ℝ),
          let a := criticalWindowRadius q
          |mellinModePhaseCoordinate a Z t|≤X →
          ‖squareDetourIntegral
            (fun z => frozenMellinIntegrand (Finset.range (q+1)) q a t Z ((a:ℂ)*z)) b‖ ≤
              C*Real.exp (((a:ℝ)+3/2)*Real.log (a:ℝ)+t+
                (a:ℝ)*((mellinBasePhase mellinBaseUpperSaddle 0).re-1/2)) := by
  obtain ⟨b,C,hb,hb₁,hC,H⟩ := eventually_frozenMellin_left_detour_annulus_of_RR T X hX
  refine ⟨b,4*b*C,hb,hb₁,by positivity,?_⟩
  filter_upwards [H] with q Hq r hr hRR t ht Z hZ a hx
  simpa only [mul_assoc] using norm_squareDetourIntegral_le hb (Hq r hr hRR t ht Z hZ hx)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.eventually_frozenMellin_left_detour_annulus_of_RR

#print axioms Nuttall.LimitTwo.eventually_frozenMellin_square_detour_of_RR
