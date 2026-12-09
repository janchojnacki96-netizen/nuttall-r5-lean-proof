import Nuttall.LimitTwoInverseMomentTonelli

/-! Convert the extended-real Tonelli bound to the ordinary inverse
square expectation in the central curvature inequality (8.2). -/
namespace Nuttall.LimitTwo
open MeasureTheory Set Filter
open scoped BigOperators ENNReal

theorem inverseMoment_cube_invSquare_real {p a : ℕ}
    (hk : 2 ≤ a) (hp : p ≤ 2*a) {q X B : ℝ}
    (hX : 0 < X) (hq : 1 < q) (h4 : X*Real.exp 4 ≤ q) (h8 : 8*X ≤ q)
    (hXX : X^2 ≤ q) (ha : q/2 ≤ (a:ℝ)) (hB : 2*(Real.log (q/X)/4)/3 ≤ B)
    (hcut : B ≤ ((a+p+1:ℕ):ℝ)/4 * Real.exp (-2))
    (hhalf : 3*B/((a:ℝ)+1) ≤ 1/2) :
    let μ := Measure.pi (fun _ : Fin (p+1) => (volume : Measure ℝ).restrict (Icc 0 B))
    let W := inverseMomentCubeDensity (p := p+1) X a
    let f := fun u : Fin (p+1) → ℝ => (∑ i : Fin (p+1), (u i)^(-2:ℤ))*W u
    Integrable f μ ∧ (∫ u, f u ∂μ) ≤ ((p:ℝ)+1)*(inverseMomentBound 2 q).toReal*(∫ u, W u ∂μ) := by
  intro μ W f
  have hM := inverseMoment_cube_sum (k := 2) hk hp hX hq h4 h8 hXX ha hB hcut hhalf
  have hF := inverseMoment_cube_mass_finite (p+1) a X B
  have hB₀ : 0 ≤ B := by
    have H : 1 ≤ q/X := (one_le_div hX).mpr (by
      nlinarith only [h8,hX])
    linarith only [Real.log_nonneg H,hB]
  have hA : ∀ᵐ u ∂μ, ∀ i, u i ∈ Icc (0:ℝ) B := by
    unfold μ
    rw [← Measure.restrict_pi_pi (μ := fun _ : Fin (p+1) => (volume : Measure ℝ))]
    have E := ae_restrict_mem (μ := Measure.pi (fun _ : Fin (p+1) => (volume : Measure ℝ)))
      (MeasurableSet.univ_pi (fun _ : Fin (p+1) => measurableSet_Icc (a := (0:ℝ)) (b := B)))
    exact E.mono fun u hu i => hu i (Set.mem_univ i)
  have hW : ∀ᵐ u ∂μ, 0 ≤ W u := by
    filter_upwards [hA] with u hu
    unfold W
    rw [inverseMomentCubeDensity_eq_explicit]
    have hp' := polyGammaIntegral_pos_of_nodes_le u hB₀ (fun i => (hu i).2) a
    have hcut' : B ≤ ((a+(p+1)+1:ℕ):ℝ)/4 * Real.exp (-2) := by
      exact hcut.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (by exact_mod_cast (show a+p+1 ≤ a+(p+1)+1 by omega)) (by norm_num)) (by positivity))
    have H₀ := abs_polyGammaSmall_le_half u hB₀ (fun i => (hu i).1) (fun i => (hu i).2) a hcut'
    have H : 0 < polyGammaIntegral 0 (nodePolynomial u) a := by
      rw [polyGammaIntegral_split _ _ hB₀]
      linarith only [hp',(abs_le.mp H₀).1]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hu i).1 _)
        (by positivity)) (by positivity)) H.le
  have hP (u : Fin (p+1) → ℝ) (i : Fin (p+1)) : 0 ≤ (u i)^(-2:ℤ) := by
    rw [zpow_neg,zpow_ofNat]
    exact inv_nonneg.mpr (sq_nonneg _)
  have hf : ∀ᵐ u ∂μ, 0 ≤ f u := hW.mono fun u h =>
    mul_nonneg (Finset.sum_nonneg (fun i _ => hP u i)) h
  have hWm : Measurable W := (inverseMomentCubeDensity_continuous (p+1) a X).measurable
  have hfm : Measurable f := by unfold f; fun_prop
  have he : (fun u => ENNReal.ofReal (f u)) =ᵐ[μ] fun u =>
      (∑ i : Fin (p+1), inverseMomentInv 2 (u i))*ENNReal.ofReal (W u) := by
    filter_upwards [hW] with u hw
    unfold f inverseMomentInv
    rw [ENNReal.ofReal_mul (Finset.sum_nonneg (fun i _ => hP u i)),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => hP u i)]
    simp only [zpow_neg,zpow_ofNat]
  have hle : (∫⁻ u, ENNReal.ofReal (f u) ∂μ) ≤
      (p+1:ℝ≥0∞)*inverseMomentBound 2 q*(∫⁻ u, ENNReal.ofReal (W u) ∂μ) :=
    (lintegral_congr_ae he).le.trans hM
  have hN : (p+1:ℝ≥0∞)*inverseMomentBound 2 q*(∫⁻ u, ENNReal.ofReal (W u) ∂μ) ≠ ∞ := by
    apply ENNReal.mul_ne_top _ hF.ne
    apply ENNReal.mul_ne_top (by simp)
    exact ENNReal.ofReal_ne_top
  have hFi : Integrable f μ := by
    refine ⟨hfm.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
    rw [lintegral_congr_ae (hf.mono fun u hu => by rw [Real.norm_eq_abs,abs_of_nonneg hu])]
    exact hle.trans_lt (lt_top_iff_ne_top.mpr hN)
  refine ⟨hFi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hf hfm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hW hWm.aestronglyMeasurable]
  have h := ENNReal.toReal_mono hN hle
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_add (by simp) (by simp),
    ENNReal.toReal_natCast,ENNReal.toReal_one] at h
  exact h

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.inverseMoment_cube_invSquare_real
