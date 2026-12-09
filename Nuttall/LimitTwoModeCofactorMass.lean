import Nuttall.LimitTwoFirstModeCofactorRatio
import Nuttall.LimitTwoInverseMomentTonelli

/-! Compact reference mass for the first-model cofactor, with the
absolute-value estimate extended to ties and to zero nodes. -/

namespace Nuttall.LimitTwo

open Matrix MeasureTheory Set
open scoped BigOperators

/-- The common positive normalization relating the base cofactor to the
gamma-weighted cube density. -/
noncomputable def modeCofactorBaseScale (p n : ℕ) : ℝ :=
  (∏ i : Fin (p+1), ((n+i.val).factorial : ℝ)⁻¹) * (n.factorial : ℝ) /
    ((n+(p+1)).factorial : ℝ)

theorem modeCofactorBaseScale_pos (p n : ℕ) : 0 < modeCofactorBaseScale p n := by
  unfold modeCofactorBaseScale
  positivity

/-- Physical first-model cofactor times the other determinant's absolute
weight, in the coordinates u=s−t. The common positive factors that depend
only on p and t have been removed. -/
noncomputable def modeCofactorDensity {p : ℕ} (X : ℝ) (n : ℕ)
    (j : Fin (p+1)) (u : Fin p → ℝ) : ℝ :=
  |physicalOmittedModeMinor u n j| *
    (|(vandermonde (fun i => Real.exp (4*u i))).det| *
      ∏ i : Fin p, Real.exp (5*u i-X*Real.exp (4*u i)))

theorem modeCofactorDensity_nonneg {p : ℕ} (X : ℝ) (n : ℕ)
    (j : Fin (p+1)) (u : Fin p → ℝ) : 0 ≤ modeCofactorDensity X n j u := by
  unfold modeCofactorDensity
  positivity

theorem modeCofactorDensity_continuous {p : ℕ} (X : ℝ) (n : ℕ) (j : Fin (p+1)) :
    Continuous (modeCofactorDensity X n j) := by
  unfold modeCofactorDensity physicalOmittedModeMinor modeCorrected modeMonomial
  simp only [Matrix.det_vandermonde]
  fun_prop

theorem modeCofactorDensity_zero_eq_cube {p : ℕ} (X : ℝ) (n : ℕ)
    {B : ℝ} (hB : 0 ≤ B) (hcut : B ≤ ((n+p+1:ℕ):ℝ)/4 * Real.exp (-2))
    (u : Fin p → ℝ) (hu₀ : ∀ i, 0 ≤ u i) (huB : ∀ i, u i ≤ B) :
    modeCofactorDensity X n 0 u =
      modeCofactorBaseScale p n * inverseMomentCubeDensity X (n+1) u := by
  have hγ := (fullGammaInverseMoment_ratio u hB hu₀ huB n hcut).1
  have hF : 0 ≤ ∏ i : Fin (p+1), ((n+i.val).factorial : ℝ)⁻¹ := by positivity
  unfold modeCofactorDensity modeCofactorBaseScale
  rw [physicalOmittedModeMinor_eq_scale, omittedModeMinor_zero_eq_gamma,
    inverseMomentCubeDensity_eq_explicit]
  simp only [physicalOmittedCommonScale, Fin.val_zero, add_zero, div_eq_mul_inv, abs_mul,
    abs_of_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hu₀ i) n),
    abs_of_nonneg hF,
    abs_of_nonneg (Finset.prod_nonneg fun i _ => hu₀ i),
    abs_of_pos hγ, abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (((n+(p+1)).factorial : ℝ)⁻¹))]
  simp only [pow_succ, Finset.prod_mul_distrib]
  ring

private theorem abs_physicalMinor_le_base_on_cube {p n : ℕ} (hn : 0 < n)
    (u : Fin p → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hcut : B ≤ ((n+p+1:ℕ):ℝ)/4 * Real.exp (-2))
    (hu₀ : ∀ i, 0 ≤ u i) (huB : ∀ i, u i ≤ B) (j : Fin (p+1)) :
    |physicalOmittedModeMinor u n j| ≤ |physicalOmittedModeMinor u n 0| *
      (1 + ∑ l ∈ Finset.range j.val,
        ((n+l+1).factorial : ℝ) / (n.factorial : ℝ) *
          (modeInverseElementary u (l+1) + (3/(n+1 : ℝ)) * modeInverseElementary u l)) := by
  by_cases hu : ∀ i, u i ≠ 0
  · obtain ⟨hA, hH, hα⟩ := fullGammaInverseMoment_ratio u hB hu₀ huB n hcut
    let α := polyGammaIntegral 0 (nodePolynomial u) n / polyGammaIntegral 0 (nodePolynomial u) (n+1)
    have hα₀ : 0 ≤ α := (div_pos hH hA).le
    let M (i : Fin (p+1)) := physicalOmittedModeMinor u n i
    let d (l : ℕ) := ((n+l+1).factorial : ℝ) / (n.factorial : ℝ) *
      (modeInverseElementary u (l+1) + (3/(n+1 : ℝ)) * modeInverseElementary u l)
    have he (l : ℕ) := modeInverseElementary_nonneg u hu₀ l
    change |M j| ≤ |M 0| * (1 + ∑ l ∈ Finset.range j.val, d l)
    induction j using Fin.induction with
    | zero => simp
    | succ i ih =>
      let N := ((n+i.val+1).factorial : ℝ) / (n.factorial : ℝ) *
        (modeInverseElementary u (i.val+1) + α * modeInverseElementary u i.val)
      have hN : 0 ≤ N := mul_nonneg (by positivity) (add_nonneg (he _) (mul_nonneg hα₀ (he _)))
      have hNd : N ≤ d i.val := by
        unfold N d
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hα (he i.val))
      have hS := physicalOmittedModeMinor_adjacent_sum u n hu hA.ne' i
      have hEq : M i.succ = M 0 * N - M i.castSucc := by
        apply eq_sub_iff_add_eq.mpr
        exact hS.trans (by unfold N M; ring)
      rw [hEq, Fin.val_succ, Finset.sum_range_succ, ← add_assoc, mul_add]
      calc
        _ ≤ |M 0 * N| + |M i.castSucc| := abs_sub _ _
        _ ≤ |M 0| * d i.val + |M 0| * (1 + ∑ l ∈ Finset.range i.val, d l) := by
          rw [abs_mul, abs_of_nonneg hN]
          exact add_le_add (mul_le_mul_of_nonneg_left hNd (abs_nonneg _)) ih
        _ = _ := add_comm _ _
  · push_neg at hu
    obtain ⟨i, hi⟩ := hu
    have H (l : Fin (p+1)) : physicalOmittedModeMinor u n l = 0 := by
      unfold physicalOmittedModeMinor
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro k
      simp only [Matrix.of_apply, modeCorrected, modeMonomial, hi,
        zero_pow (show n+(l.succAbove k).val ≠ 0 by omega), zero_div, zero_mul]
    simp [H]

/-- Pointwise first-mode cofactor mass bound on the entire compact cube,
including unordered nodes, ties, and zero nodes. -/
theorem modeCofactorDensity_le_base_on_cube {p n : ℕ} (hn : 0 < n) (X : ℝ)
    (u : Fin p → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hcut : B ≤ ((n+p+1:ℕ):ℝ)/4 * Real.exp (-2))
    (hu₀ : ∀ i, 0 ≤ u i) (huB : ∀ i, u i ≤ B) (j : Fin (p+1)) :
    modeCofactorDensity X n j u ≤
      modeCofactorDensity X n 0 u *
        (1 + ∑ l ∈ Finset.range j.val,
          ((n+l+1).factorial : ℝ) / (n.factorial : ℝ) *
            (modeInverseElementary u (l+1) + (3/(n+1 : ℝ)) * modeInverseElementary u l)) := by
  unfold modeCofactorDensity
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (abs_physicalMinor_le_base_on_cube hn u hB hcut hu₀ huB j)
    (by positivity)

/-- Positive compact base mass for the physical first-mode cofactor, with the
same normalization as the tail bound. -/
theorem modeCofactorDensity_cube_base_lower {p n : ℕ} (hp : 0 < p) {X B : ℝ}
    (hX : 0 ≤ X) (hB : 2 ≤ B) (hcut : B ≤ ((n+p+1:ℕ):ℝ)/4*Real.exp (-2)) :
    modeCofactorBaseScale p n * (Real.exp (-6-(p:ℝ)*X*Real.exp 8) *
      (1 / (2*(p:ℝ)))^(p*p) / 2) ≤
      ∫ u in Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B), modeCofactorDensity X n 0 u := by
  let Q := Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B)
  have he : (∫ u in Q, modeCofactorDensity X n 0 u) =
      modeCofactorBaseScale p n * ∫ u in Q, inverseMomentCubeDensity X (n+1) u := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    exact modeCofactorDensity_zero_eq_cube X n (by linarith) hcut u hu.1 hu.2
  rw [he]
  have hcut' : B ≤ ((n+1+p+1:ℕ):ℝ)/4 * Real.exp (-2) := by
    apply hcut.trans
    have H : ((n+p+1:ℕ):ℝ) ≤ ((n+1+p+1:ℕ):ℝ) := by push_cast; linarith
    gcongr
  exact mul_le_mul_of_nonneg_left (inverseMoment_cube_mass_lower (a := n+1) hp hX hB hcut')
    (modeCofactorBaseScale_pos p n).le


end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.modeCofactorDensity_zero_eq_cube
#print axioms Nuttall.LimitTwo.modeCofactorDensity_le_base_on_cube
