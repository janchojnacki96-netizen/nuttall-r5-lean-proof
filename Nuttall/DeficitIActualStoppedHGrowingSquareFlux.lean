import Nuttall.DeficitIActualStoppedHDecayCocompact
import Nuttall.DeficitIActualStoppedHCircleHorizontalCap

namespace Nuttall.DeficitI
open Complex Set Filter Metric Bornology MeasureTheory TruncatedDeformation CurvedRoot PhysicalCutClearance
open scoped Topology Interval
noncomputable section

set_option maxHeartbeats 1700000 in
/-- The actual Cauchy integrand on the CCW growing square is bounded
by 16K/T. On horizontal sides only the genuine one-point original
source fibre is discarded; the two vertical sides are strictly off
source for all large T. The exact matrix row, c, and ell do not change. -/
theorem actual_stopped_H_growing_square_outer_flux_bound
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales) (F : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ δ Kmax M K : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ)
    (ell pole : ℂ) (j : Fin 2) (hK : 0≤K)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ)) :
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let k := fun z : ℂ => (H z).ofLp j/(z-pole)
    let outer := fun T : ℝ =>
      ((∫ x in (-T)..T, k (cartPoint x (-T))) + (∫ y in (-T)..T, k (cartPoint T y)*I)) -
      ((∫ x in (-T)..T, k (cartPoint x T)) + (∫ y in (-T)..T, k (cartPoint (-T) y)*I))
    (∀ᶠ z : ℂ in cocompact ℂ, z∉range (physicalMomentPoint a b χ) →
      ‖(H z).ofLp j‖≤K/‖z‖) →
    ∀ᶠ T : ℝ in atTop, ‖outer T‖ ≤ 16*K/T := by
  intro H k outer hDecay
  rw [← Metric.cobounded_eq_cocompact] at hDecay
  obtain ⟨r₀,_,hFar⟩ := (Metric.hasBasis_cobounded_compl_ball (0:ℂ)).eventually_iff.mp hDecay
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop r₀,
    eventually_ge_atTop (Kmax+1),eventually_ge_atTop (|a|+1),
    eventually_ge_atTop (2*‖pole‖)] with T hT hr hCut hRay hPole
  have hTp : 0 < T := zero_lt_one.trans_le hT
  have hWeight (z : ℂ) (hz : T≤‖z‖) (hOff : z∉range (physicalMomentPoint a b χ)) :
      ‖k z‖ ≤ 2*K/T^2 := by
    have hzLarge : z∈(ball (0:ℂ) r₀)ᶜ := by
      rw [mem_compl_iff,mem_ball,dist_zero_right,not_lt]
      exact hr.trans hz
    have hH := hFar hzLarge hOff
    have hDen : T/2≤‖z-pole‖ := by
      have tr := norm_add_le (z-pole) pole
      rw [sub_add_cancel] at tr
      linarith only [tr,hz,hPole]
    have hT2 : 0 < T/2 := div_pos hTp (by norm_num)
    have hNum : ‖(H z).ofLp j‖≤K/T :=
      hH.trans (div_le_div_of_nonneg_left hK hTp hz)
    change ‖(H z).ofLp j/(z-pole)‖ ≤ 2*K/T^2
    rw [norm_div]
    calc
      _ ≤ ‖(H z).ofLp j‖/(T/2) :=
        div_le_div_of_nonneg_left (norm_nonneg _) hT2 hDen
      _ ≤ (K/T)/(T/2) := div_le_div_of_nonneg_right hNum hT2.le
      _ = _ := by field_simp [hTp.ne'] <;> ring
  have hHori (t : ℝ) (ht : |t|=T) :
      ‖∫ x in (-T)..T, k (cartPoint x t)‖ ≤ 4*K/T := by
    have hh : ∀ᵐ x : ℝ ∂volume, x∈Ι (-T) T → ‖k (cartPoint x t)‖ ≤ 2*K/T^2 := by
      filter_upwards [physical_horizontal_ae_off_original_source a b t χ] with x hx
      intro _
      have hn := Complex.abs_im_le_norm (cartPoint x t)
      rw [cartPoint_im,ht] at hn
      exact hWeight _ hn (by simpa only [cartPoint, mul_comm (t : ℂ) I] using hx)
    calc
      _ ≤ (2*K/T^2)*|T-(-T)| := intervalIntegral.norm_integral_le_of_norm_le_const_ae hh
      _ = _ := by
        rw [abs_of_nonneg (by linarith only [hTp] : 0≤T-(-T))]
        field_simp [hTp.ne'] <;> ring
  have hVert (x : ℝ) (hx : |x|=T) :
      ‖∫ y in (-T)..T, k (cartPoint x y)*I‖ ≤ 4*K/T := by
    have hh (y : ℝ) (_ : y∈Ι (-T) T) : ‖k (cartPoint x y)*I‖ ≤ 2*K/T^2 := by
      have hn := Complex.abs_re_le_norm (cartPoint x y)
      rw [cartPoint_re,hx] at hn
      have ho : cartPoint x y∉range (physicalMomentPoint a b χ) := by
        rw [physicalMomentPoint_range_eq hEnds]
        rintro (hKc|hRa)
        · have hs := (HT.cut_geometry.pointwise _ hKc).2.2
          linarith only [hCut,hn,hs]
        · have hre : x=a := by simpa only [cartPoint_re] using hRa.1
          rw [hre] at hx
          linarith only [hx,hRay]
      simpa only [Complex.norm_mul,Complex.norm_I,mul_one] using hWeight _ hn ho
    calc
      _ ≤ (2*K/T^2)*|T-(-T)| := intervalIntegral.norm_integral_le_of_norm_le_const hh
      _ = _ := by
        rw [abs_of_nonneg (by linarith only [hTp] : 0≤T-(-T))]
        field_simp [hTp.ne'] <;> ring
  have hTpos : |T| = T := abs_of_nonneg hTp.le
  have hTneg : |-T| = T := (abs_neg T).trans hTpos
  let B := ∫ x in (-T)..T, k (cartPoint x (-T))
  let R₁ := ∫ y in (-T)..T, k (cartPoint T y)*I
  let U := ∫ x in (-T)..T, k (cartPoint x T)
  let L := ∫ y in (-T)..T, k (cartPoint (-T) y)*I
  have h1 : ‖B‖≤4*K/T := hHori _ hTneg
  have h2 : ‖R₁‖≤4*K/T := hVert _ hTpos
  have h3 : ‖U‖≤4*K/T := hHori _ hTpos
  have h4 : ‖L‖≤4*K/T := hVert _ hTneg
  change ‖(B+R₁)-(U+L)‖≤16*K/T
  have hAll := norm_sub_le (B+R₁) (U+L)
  calc
    _ ≤ ‖B‖+‖R₁‖+(‖U‖+‖L‖) :=
      hAll.trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (4*K/T)+(4*K/T)+((4*K/T)+(4*K/T)) :=
      add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
    _ = _ := by ring

/-- The full outward CCW square contributes zero in the exhaustion limit. -/
theorem actual_stopped_H_growing_square_outer_flux_tendsto_zero
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales) (F : Bool→ℂ→ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ δ Kmax M K : ℝ) (χ : ℝ→ℝ) (c : Fin p→ℂ)
    (ell pole : ℂ) (j : Fin 2) (hK : 0≤K)
    (hEnds : χ (-b)=a ∧ χ b=a)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ)) :
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let k := fun z : ℂ => (H z).ofLp j/(z-pole)
    let outer := fun T : ℝ =>
      ((∫ x in (-T)..T, k (cartPoint x (-T))) + (∫ y in (-T)..T, k (cartPoint T y)*I)) -
      ((∫ x in (-T)..T, k (cartPoint x T)) + (∫ y in (-T)..T, k (cartPoint (-T) y)*I))
    (∀ᶠ z : ℂ in cocompact ℂ, z∉range (physicalMomentPoint a b χ) →
      ‖(H z).ofLp j‖≤K/‖z‖) →
    Tendsto outer atTop (𝓝 (0:ℂ)) := by
  intro H k outer hDecay
  have hFlux : ∀ᶠ T : ℝ in atTop, ‖outer T‖ ≤ 16*K/T :=
    actual_stopped_H_growing_square_outer_flux_bound E Q F q p a b u h R lam d ε ρ δ Kmax M K
      χ c ell pole j hK hEnds HT hDecay
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [hFlux,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (16*K/e+1)] with T hBound hT hTh
  rw [dist_zero_right]
  refine hBound.trans_lt ((div_lt_iff₀ (zero_lt_one.trans_le hT)).mpr ?_)
  have h : 16*K/e < T := by linarith only [hTh]
  have h' := (div_lt_iff₀ he).mp h
  simpa only [mul_comm] using h'

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_growing_square_outer_flux_bound

#print axioms Nuttall.DeficitI.actual_stopped_H_growing_square_outer_flux_tendsto_zero
