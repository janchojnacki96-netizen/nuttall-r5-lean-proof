import Nuttall.LimitTwoJacobiLogRadial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.Matrix

/-! The actual canonical logarithm depends continuously on physical time.
We use radial integration of the physical coefficients instead of
arbitrary labels for the characteristic roots. -/
namespace Nuttall.LimitTwo

open Complex Set MeasureTheory Filter Matrix
open scoped Topology

theorem continuousAt_thetaDifferentialCoefficient_of_RR {q r : ℕ} (hRR : reverseSignRegular (psi (2*q)) r)
    (hr : q<r) {t : ℝ} (ht : 0<t) (l : ℕ) :
    ContinuousAt (fun v => thetaDifferentialCoefficient q v l) t := by
  by_cases h0 : l=0
  · simpa [thetaDifferentialCoefficient,h0] using (continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) t)
  by_cases hq : l≤q
  · simp only [thetaDifferentialCoefficient,h0,hq,dite_false,dite_true]
    apply ContinuousAt.const_mul
    let A (v : ℝ) := shiftedMomentMatrix (thetaMoment v) q
    have hA : Continuous A := continuous_matrix fun i j =>
      (contDiff_psi (i.val+1+j.val+1)).continuous
    have hDet : (A t).det ≠ 0 := by
      change (shiftedMomentMatrix (thetaMoment t) q).det ≠ 0
      rw [thetaShiftedMoment_det]
      exact (mul_ne_zero_iff.mp
        (signed_wronskian_psi_of_reverseSignRegular hRR (by omega) (by omega) ht).ne').2
    have hRi : ContinuousAt (Ring.inverse : ℝ → ℝ) (A t).det := by
      have E : (Ring.inverse : ℝ → ℝ) = fun y => y⁻¹ := funext Ring.inverse_eq_inv
      rw [E]
      exact continuousAt_inv₀ hDet
    have hInv : ContinuousAt (fun v => (A v)⁻¹) t :=
      (continuousAt_matrix_inv (A t) hRi).comp hA.continuousAt
    unfold borderVector Matrix.mulVec dotProduct
    apply tendsto_finsetSum
    intro i hi
    apply ContinuousAt.mul
    · exact ((continuous_apply i).comp (continuous_apply _)).continuousAt.comp hInv
    · exact (contDiff_psi (i.val+1)).continuous.continuousAt
  · simpa [thetaDifferentialCoefficient,h0,hq] using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0:ℝ)) t)

noncomputable def thetaRadialPolynomial (q : ℕ) (t : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  ∑ l ∈ Finset.range (q+1), (thetaDifferentialCoefficient q t l:ℂ)*((u:ℂ)/z)^l

noncomputable def thetaRadialPolynomialSlope (q : ℕ) (t : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  ∑ l ∈ Finset.range (q+1),
    (thetaDifferentialCoefficient q t l:ℂ)*((l:ℂ)*((u:ℂ)/z)^(l-1)/z)

theorem thetaRadialPolynomial_eq_root_product_of_RR {q r : ℕ}
    (hRR : reverseSignRegular (psi (2*q)) r) (hr : q<r) {t : ℝ} (ht : 0<t)
    {z : ℂ} (hz : z≠0) (u : ℝ) :
    thetaRadialPolynomial q t z u = radialRootProduct (thetaJacobi q t).charpoly.roots z u := by
  by_cases H : u=0
  · subst u
    rw [thetaRadialPolynomial,Finset.sum_range_succ']
    simp [radialRootProduct]
  · have hU : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr H
    have hZ := div_ne_zero hz hU
    have HP := frozenThetaInverseSymbol_eq_product_of_RR hRR hr ht hZ
    unfold frozenThetaInverseSymbol at HP
    convert HP using 1
    · simp [thetaRadialPolynomial,inv_div]
    · unfold radialRootProduct
      congr 1
      refine Multiset.map_congr rfl (fun ρ _ => ?_)
      field_simp

theorem hasDerivAt_thetaRadialPolynomial (q : ℕ) (t : ℝ) (z : ℂ) (u : ℝ) :
    HasDerivAt (thetaRadialPolynomial q t z) (thetaRadialPolynomialSlope q t z u) u := by
  have H (l : ℕ) : HasDerivAt
      (fun v : ℝ => (thetaDifferentialCoefficient q t l:ℂ)*((v:ℂ)/z)^l)
      ((thetaDifferentialCoefficient q t l:ℂ)*((l:ℂ)*((u:ℂ)/z)^(l-1)/z)) u := by
    have J := (((hasDerivAt_id (u:ℂ)).div_const z).pow l).const_mul
      (thetaDifferentialCoefficient q t l:ℂ)
    simpa [mul_div_assoc,div_eq_mul_inv,mul_assoc] using J.comp_ofReal
  unfold thetaRadialPolynomial thetaRadialPolynomialSlope
  exact HasDerivAt.fun_sum (u := Finset.range (q+1)) (fun l _ => H l)

theorem thetaMellinCanonicalLog_eq_integral_of_RR {q r : ℕ}
    (hRR : reverseSignRegular (psi (2*q)) r) (hr : q<r) {t : ℝ} (ht : 0<t)
    {w : ℂ} (hw : w.im≠0) (ha : 0 < (criticalWindowRadius q:ℝ))
    (HS : ∀ ρ ∈ (thetaJacobi q t).charpoly.roots,
      |ρ.im| ≤ |(((criticalWindowRadius q:ℂ)*w)).im|/2) :
    thetaMellinCanonicalLog q t w =
      ∫ u : ℝ in 0..1,
        thetaRadialPolynomialSlope q t ((criticalWindowRadius q:ℂ)*w) u/
          thetaRadialPolynomial q t ((criticalWindowRadius q:ℂ)*w) u := by
  let a : ℝ := criticalWindowRadius q
  let z := (a:ℂ)*w
  let s := (thetaJacobi q t).charpoly.roots
  have hzim : z.im≠0 := by
    change ((a:ℂ)*w).im≠0
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_ne_zero ha.ne' hw
  have hz₀ : z≠0 := fun h => hzim (by simp [h])
  have HS' : ∀ ρ ∈ s, |ρ.im| ≤ |z.im|/2 := by simpa [z,a,s] using HS
  change rootStripLog s a w = ∫ u : ℝ in 0..1, _
  rw [rootStripLog_eq_radialRootLog s ha hw HS',radialRootLog_eq_integral s hzim HS']
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  have HP : (thetaRadialPolynomial q t z) = radialRootProduct s z := funext
    (thetaRadialPolynomial_eq_root_product_of_RR hRR hr ht hz₀)
  have HD := (hasDerivAt_thetaRadialPolynomial q t z u).deriv
  rw [HP,(hasDerivAt_radialRootProduct s hzim HS' hu).deriv] at HD
  have NZ := radialRootProduct_ne_zero s hzim HS' hu
  change radialRootSlope s z u = thetaRadialPolynomialSlope q t z u/thetaRadialPolynomial q t z u
  rw [← HD,HP,mul_div_cancel_right₀ _ NZ]


/-- A compact rectangle around a positive physical t gives a single
integrable bound for the radial quotient. -/
private theorem continuousOn_radialIntegral {T : ℝ} {F : ℝ → ℝ → ℂ}
    (HF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ioc (0:ℝ) T ×ˢ Icc (0:ℝ) 1)) :
    ContinuousOn (fun t => ∫ u : ℝ in 0..1, F t u) (Ioc (0:ℝ) T) := by
  intro t ht
  let t' := t/2
  have ht' : 0 < t' := half_pos ht.1
  have ht't : t' < t := half_lt_self ht.1
  have HS : Icc t' T ×ˢ Icc (0:ℝ) 1 ⊆ Ioc (0:ℝ) T ×ˢ Icc (0:ℝ) 1 :=
    fun _ hp => ⟨⟨ht'.trans_le hp.1.1,hp.1.2⟩,hp.2⟩
  obtain ⟨D,hD⟩ := ((isCompact_Icc (a:=t') (b:=T)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))).bddAbove_image (HF.mono HS).norm
  have HE : ∀ x ∈ Ioc (0:ℝ) T, ContinuousOn (F x) (Icc (0:ℝ) 1) := by
    intro x hx
    exact HF.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hu => ⟨hx,hu⟩)
  have hTime : ∀ᶠ x in 𝓝[Ioc (0:ℝ) T] t, x ∈ Ioc (0:ℝ) T := self_mem_nhdsWithin
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (bound:=fun _ => D)
  · filter_upwards [hTime] with x hx
    rw [uIoc_of_le zero_le_one]
    exact ((HE x hx).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · have HE' : ∀ᶠ x in 𝓝[Ioc (0:ℝ) T] t, x ∈ Ici t' :=
      mem_of_superset (inter_mem_nhdsWithin _ (Ici_mem_nhds ht't)) inter_subset_right
    filter_upwards [hTime,HE'] with x hx hx'
    filter_upwards with u hu
    have hu' : u ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hu)
    exact hD ⟨(x,u),⟨⟨hx',hx.2⟩,hu'⟩,rfl⟩
  · exact intervalIntegrable_const
  · filter_upwards with u hu
    have hu' : u ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hu)
    exact (HF.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hx,hu'⟩)) t ht

/-- The specific canonical branch used in (9.3)-(9.4) is continuous
in physical time. Roots are never assumed to vary with a chosen label. -/
theorem eventually_thetaMellinCanonicalLog_continuousOn_time_of_RR (T c : ℝ) (hc : 0<c) :
    ∀ᶠ q : ℕ in atTop,
      ∀ r > q+1, reverseSignRegular (psi (2*q)) r →
        ∀ w : ℂ, c ≤ |w.im| →
          ContinuousOn (fun t => thetaMellinCanonicalLog q t w) (Ioc (0:ℝ) T) := by
  filter_upwards [eventually_thetaJacobiRootStrip_scaled_of_RR T c hc,eventually_criticalFloor_bounds]
    with q HQ HF r hr hRR w hw
  let a : ℝ := criticalWindowRadius q
  let z := (a:ℂ)*w
  have ha : 0 < a := by
    change 0 < (criticalWindowRadius q:ℝ)
    exact_mod_cast (show 0<criticalWindowRadius q from zero_lt_one.trans_le HF.2.2.1)
  have hWim : w.im ≠ 0 := abs_pos.mp (hc.trans_le hw)
  have hZi : z.im≠0 := by
    change ((a:ℂ)*w).im≠0
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact mul_ne_zero ha.ne' hWim
  have hZ : z≠0 := fun E => hZi (by simp [E])
  have HS : ∀ t ∈ Ioc (0:ℝ) T, ∀ ρ ∈ (thetaJacobi q t).charpoly.roots, |ρ.im| ≤ |z.im|/2 := by
    intro t ht ρ hρ
    have H := HQ r hr hRR t ht ρ hρ
    have E : |z.im|=a*|w.im| := by simp [z,Complex.mul_im,abs_mul,abs_of_pos ha]
    rw [E]
    exact H.trans (by linarith only [mul_le_mul_of_nonneg_left hw ha.le,mul_pos ha hc])
  let S := Ioc (0:ℝ) T ×ˢ Icc (0:ℝ) 1
  let F (t u : ℝ) := thetaRadialPolynomialSlope q t z u/thetaRadialPolynomial q t z u
  have hCoeff (l : ℕ) :
      ContinuousOn (fun p : ℝ×ℝ => (thetaDifferentialCoefficient q p.1 l:ℂ)) S := by
    intro p hp
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_thetaDifferentialCoefficient_of_RR hRR (by omega) hp.1.1 l).comp
        continuous_fst.continuousAt)).continuousWithinAt
  have hNum : ContinuousOn (fun p : ℝ×ℝ => thetaRadialPolynomialSlope q p.1 z p.2) S := by
    apply continuousOn_finsetSum
    intro l hl
    have H : Continuous (fun p : ℝ×ℝ => (l:ℂ)*((p.2:ℂ)/z)^(l-1)/z) := by fun_prop
    exact (hCoeff l).mul H.continuousOn
  have hDen : ContinuousOn (fun p : ℝ×ℝ => thetaRadialPolynomial q p.1 z p.2) S := by
    apply continuousOn_finsetSum
    intro l hl
    have H : Continuous (fun p : ℝ×ℝ => ((p.2:ℂ)/z)^l) := by fun_prop
    exact (hCoeff l).mul H.continuousOn
  have hDen₀ : ∀ p ∈ S, thetaRadialPolynomial q p.1 z p.2 ≠ 0 := by
    intro p hp
    rw [thetaRadialPolynomial_eq_root_product_of_RR hRR (by omega) hp.1.1 hZ]
    exact radialRootProduct_ne_zero _ hZi (HS p.1 hp.1) hp.2
  have hF : ContinuousOn (fun p : ℝ×ℝ => F p.1 p.2) S := hNum.div hDen hDen₀
  have HI := continuousOn_radialIntegral hF
  apply HI.congr
  intro t ht
  exact thetaMellinCanonicalLog_eq_integral_of_RR hRR (by omega) ht.1 hWim ha (HS t ht)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.continuousAt_thetaDifferentialCoefficient_of_RR
#print axioms Nuttall.LimitTwo.thetaMellinCanonicalLog_eq_integral_of_RR
#print axioms Nuttall.LimitTwo.eventually_thetaMellinCanonicalLog_continuousOn_time_of_RR
