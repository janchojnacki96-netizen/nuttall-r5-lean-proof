import Nuttall.LimitTwoModeCofactorMass

/-! Compact first-model cofactor integral estimate, using the checked
elementary inverse-moment bound. This is not a full-theta comparison. -/

namespace Nuttall.LimitTwo

open MeasureTheory Set
open scoped ENNReal BigOperators

private noncomputable def cubeInverseElementary {p : ℕ} (u : Fin p → ℝ) (l : ℕ) : ℝ≥0∞ :=
  ∑ S ∈ (Finset.univ : Finset (Fin p)).powersetCard l, ∏ i ∈ S, inverseMomentInv 1 (u i)

private theorem cubeInverseElementary_measurable (p l : ℕ) :
    Measurable (fun u : Fin p → ℝ => cubeInverseElementary u l) := by
  unfold cubeInverseElementary
  exact Finset.measurable_fun_sum _ fun S _ =>
    S.measurable_fun_prod fun i _ => (inverseMomentInv_measurable 1).comp (measurable_pi_apply i)

private theorem ofReal_modeInverseElementary {p : ℕ} (u : Fin p → ℝ) (l : ℕ)
    (hu : ∀ i, 0 ≤ u i) :
    ENNReal.ofReal (modeInverseElementary u l) = cubeInverseElementary u l := by
  unfold modeInverseElementary cubeInverseElementary
  rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => Finset.prod_nonneg fun i _ => inv_nonneg.mpr (hu i))]
  apply Finset.sum_congr rfl
  intro S _
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (hu i))]
  simp only [inverseMomentInv, pow_one]

/-- Compact integral costs for each degree, after summing the elementary
inverse-node moments by the binomial factor. -/
noncomputable def modeCofactorCubeBudget (p n : ℕ) (q : ℝ) (j : ℕ) : ℝ≥0∞ :=
  1 + ∑ l ∈ Finset.range j,
    ENNReal.ofReal (((n+l+1).factorial : ℝ) / (n.factorial : ℝ)) *
      ((p.choose (l+1) : ℝ≥0∞) * (inverseMomentBound 1 q)^(l+1) +
        ENNReal.ofReal (3/(n+1 : ℝ)) * ((p.choose l : ℝ≥0∞) * (inverseMomentBound 1 q)^l))

/-- The absolute compact integral of each actual first-mode cofactor
density is bounded by the base cofactor mass times an explicit budget. -/
theorem modeCofactorCube_lintegral_le {p n : ℕ} (hn : 0 < n) (hp : p ≤ 2*(n+1))
    {q X B : ℝ} (hX : 0 < X) (hq : 1 < q) (h4 : X*Real.exp 4 ≤ q) (h8 : 8*X ≤ q)
    (hXX : X^2 ≤ q) (ha : q/2 ≤ ((n+1 : ℕ):ℝ)) (hB₀ : 0 ≤ B)
    (hB : 2*(Real.log (q/X)/4)/3 ≤ B)
    (hcut : B ≤ ((n+1+p+1:ℕ):ℝ)/4 * Real.exp (-2))
    (hhalf : 3*B/((n:ℝ)+2) ≤ 1/2) (j : Fin (p+2)) :
    let μ := Measure.pi (fun _ : Fin (p+1) => (volume : Measure ℝ).restrict (Icc 0 B))
    (∫⁻ u, ENNReal.ofReal (modeCofactorDensity X n j u) ∂μ) ≤
      modeCofactorCubeBudget (p+1) n q j.val *
        (∫⁻ u, ENNReal.ofReal (modeCofactorDensity X n 0 u) ∂μ) := by
  intro μ
  let W := fun u : Fin (p+1) → ℝ => ENNReal.ofReal (inverseMomentCubeDensity X (n+1) u)
  let D := fun u : Fin (p+1) → ℝ => ENNReal.ofReal (modeCofactorDensity X n 0 u)
  let C := ENNReal.ofReal (modeCofactorBaseScale (p+1) n)
  let V := fun l (u : Fin (p+1) → ℝ) => cubeInverseElementary u l
  let F := fun l => ENNReal.ofReal (((n+l+1).factorial : ℝ) / (n.factorial : ℝ))
  let α := ENNReal.ofReal (3/(n+1 : ℝ))
  let b := fun l => ((p+1).choose l : ℝ≥0∞) * (inverseMomentBound 1 q)^l
  let f := fun l u => F l * (V (l+1) u + α * V l u) * D u
  have hW : Measurable W := (inverseMomentCubeDensity_continuous (p+1) (n+1) X).measurable.ennreal_ofReal
  have hD : Measurable D := (modeCofactorDensity_continuous X n 0).measurable.ennreal_ofReal
  have hV (l : ℕ) : Measurable (V l) := cubeInverseElementary_measurable (p+1) l
  have hf (l : ℕ) : Measurable (f l) :=
    (measurable_const.mul ((hV (l+1)).add (measurable_const.mul (hV l)))).mul hD
  have hcut' : B ≤ ((n+(p+1)+1:ℕ):ℝ)/4*Real.exp (-2) := by
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hcut
  have hhalf' : 3*B/(((n+1:ℕ):ℝ)+1) ≤ 1/2 := by
    push_cast
    convert hhalf using 1 <;> ring
  have hmem : ∀ᵐ u ∂μ, ∀ i, u i ∈ Icc 0 B := by
    rw [ae_all_iff]
    intro i
    exact Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin (p+1) => (volume : Measure ℝ).restrict (Icc 0 B)) (i := i)
      (ae_restrict_mem measurableSet_Icc)
  have heq : D =ᵐ[μ] fun u => C * W u := by
    filter_upwards [hmem] with u hu
    change ENNReal.ofReal (modeCofactorDensity X n 0 u) = _
    rw [modeCofactorDensity_zero_eq_cube X n hB₀ hcut' u (fun i => (hu i).1) (fun i => (hu i).2),
      ENNReal.ofReal_mul (modeCofactorBaseScale_pos (p+1) n).le]
  have hDint : (∫⁻ u, D u ∂μ) = C * ∫⁻ u, W u ∂μ := by
    rw [lintegral_congr_ae heq, lintegral_const_mul _ hW]
  have hOne (l : ℕ) : (∫⁻ u, V l u * D u ∂μ) ≤ b l * ∫⁻ u, D u ∂μ := by
    have H := inverseMoment_cube_elementary (k := 1) (a := n+1)
      (show 1 ≤ n+1 by omega) hp hX hq h4 h8 hXX ha hB hcut hhalf' l
    change (∫⁻ u, V l u * W u ∂μ) ≤ b l * ∫⁻ u, W u ∂μ at H
    have hrew : (fun u => V l u * D u) =ᵐ[μ] fun u => C * (V l u * W u) := by
      filter_upwards [heq] with u h
      rw [h]
      ring
    have hm : Measurable (fun u => V l u * W u) := (hV l).mul hW
    rw [lintegral_congr_ae hrew, lintegral_const_mul C hm, hDint]
    calc
      _ ≤ C * (b l * ∫⁻ u, W u ∂μ) := by gcongr
      _ = _ := by ring
  have hTerm (l : ℕ) : (∫⁻ u, f l u ∂μ) ≤
      (F l * (b (l+1) + α * b l)) * ∫⁻ u, D u ∂μ := by
    have hrew : (fun u => f l u) =
        fun u => F l * (V (l+1) u * D u + α * (V l u * D u)) := by
      funext u
      unfold f
      ring
    have hm₀ : Measurable (fun u => V (l+1) u * D u) := (hV (l+1)).mul hD
    have hm₁ : Measurable (fun u => V l u * D u) := (hV l).mul hD
    have hm : Measurable (fun u => V (l+1) u * D u + α * (V l u * D u)) :=
      hm₀.add (measurable_const.mul hm₁)
    rw [hrew, lintegral_const_mul (F l) hm, lintegral_add_left hm₀,
      lintegral_const_mul α hm₁]
    calc
      _ ≤ F l * (b (l+1) * (∫⁻ u, D u ∂μ) + α * (b l * (∫⁻ u, D u ∂μ))) := by
        gcongr <;> exact hOne _
      _ = _ := by ring
  have hdom : ∀ᵐ u ∂μ, ENNReal.ofReal (modeCofactorDensity X n j u) ≤
      D u + ∑ l ∈ Finset.range j.val, f l u := by
    filter_upwards [hmem] with u hu
    let d := fun l => ((n+l+1).factorial : ℝ) / (n.factorial : ℝ) *
      (modeInverseElementary u (l+1) + (3/(n+1 : ℝ)) * modeInverseElementary u l)
    have hd (l : ℕ) : 0 ≤ d l := by
      unfold d
      exact mul_nonneg (by positivity)
        (add_nonneg (modeInverseElementary_nonneg u (fun i => (hu i).1) _)
          (mul_nonneg (by positivity) (modeInverseElementary_nonneg u (fun i => (hu i).1) _)))
    have hdmap (l : ℕ) : ENNReal.ofReal (d l) = F l * (V (l+1) u + α * V l u) := by
      unfold d F V α
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add
        (modeInverseElementary_nonneg u (fun i => (hu i).1) _)
        (mul_nonneg (by positivity) (modeInverseElementary_nonneg u (fun i => (hu i).1) _)),
        ENNReal.ofReal_mul (by positivity),
        ofReal_modeInverseElementary u _ (fun i => (hu i).1),
        ofReal_modeInverseElementary u _ (fun i => (hu i).1)]
    have hb := modeCofactorDensity_le_base_on_cube hn X u hB₀ hcut'
      (fun i => (hu i).1) (fun i => (hu i).2) j
    change modeCofactorDensity X n j u ≤
      modeCofactorDensity X n 0 u * (1 + ∑ l ∈ Finset.range j.val, d l) at hb
    refine (ENNReal.ofReal_le_ofReal hb).trans_eq ?_
    rw [ENNReal.ofReal_mul (modeCofactorDensity_nonneg X n 0 u),
      ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg fun l _ => hd l),
      ENNReal.ofReal_sum_of_nonneg (fun l _ => hd l), ENNReal.ofReal_one,
      mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [hdmap]
    exact mul_comm _ _
  calc
    _ ≤ ∫⁻ u, D u + ∑ l ∈ Finset.range j.val, f l u ∂μ := lintegral_mono_ae hdom
    _ = (∫⁻ u, D u ∂μ) + ∑ l ∈ Finset.range j.val, ∫⁻ u, f l u ∂μ := by
      rw [lintegral_add_left hD, lintegral_finsetSum _ (fun l _ => hf l)]
    _ ≤ (∫⁻ u, D u ∂μ) + ∑ l ∈ Finset.range j.val,
        (F l * (b (l+1) + α * b l)) * ∫⁻ u, D u ∂μ :=
      add_le_add le_rfl (Finset.sum_le_sum fun l _ => hTerm l)
    _ = _ := by
      change _ = (1 + ∑ l ∈ Finset.range j.val, F l * (b (l+1) + α * b l)) * ∫⁻ u, D u ∂μ
      rw [add_mul, one_mul, Finset.sum_mul]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.modeCofactorCube_lintegral_le
