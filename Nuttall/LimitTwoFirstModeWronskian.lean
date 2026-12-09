import Nuttall.LimitTwoGammaMomentContinuity
import Nuttall.LimitTwoFamilyConfluence
import Nuttall.LimitTwoFirstModeSignedPart

/-! Exact first-mode Wronskian identity (5.3) by confluence. -/
namespace Nuttall.LimitTwo
open Matrix Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable def modeMonomial {p : ℕ} (n : ℕ) (j : Fin p) (x : ℝ) : ℝ :=
  x^(n+j.val)/((n+j.val).factorial : ℝ)

noncomputable def modeCorrected {p : ℕ} (n : ℕ) (j : Fin p) (x : ℝ) : ℝ :=
  modeMonomial n j x * (1-x/(n+j.val+1 : ℝ))

private theorem modeMonomial_sample {p : ℕ} (n : ℕ) (u : Fin p → ℝ) :
    familySample (modeMonomial n) u =
      Matrix.diagonal (fun i => (u i)^n) * vandermonde u *
        Matrix.diagonal (fun j : Fin p => ((n+j.val).factorial : ℝ)⁻¹) := by
  ext i j
  simp only [familySample, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.vandermonde_apply, modeMonomial, pow_add, div_eq_mul_inv]

private theorem modeCorrected_sample {p : ℕ} (n : ℕ) (u : Fin p → ℝ) :
    familySample (modeCorrected n) u =
      Matrix.diagonal (fun i => (u i)^n) * correctedVandermonde u n *
        Matrix.diagonal (fun j : Fin p => ((n+j.val).factorial : ℝ)⁻¹) := by
  ext i j
  simp only [familySample, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    correctedVandermonde, modeMonomial, modeCorrected, pow_add, div_eq_mul_inv]
  ring

/-- At the sampled level, both families share the same row and column
multipliers, so there is no nonvanishing hypothesis on the nodes. -/
theorem firstMode_familySample_gamma {p : ℕ} (n : ℕ) (u : Fin p → ℝ) :
    ((n+p).factorial : ℝ) * (familySample (modeCorrected n) u).det =
      (familySample (modeMonomial n) u).det * gammaNodeMoment n u := by
  have H := correctedVandermonde_det_gamma_factor u n
  change _ = (vandermonde u).det * gammaNodeMoment n u at H
  rw [modeCorrected_sample, modeMonomial_sample, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_mul, Matrix.det_mul]
  calc
    _ = (Matrix.diagonal (fun i => (u i)^n)).det *
        (((n+p).factorial:ℝ)*(correctedVandermonde u n).det) *
        (Matrix.diagonal (fun j : Fin p => ((n+j.val).factorial:ℝ)⁻¹)).det := by ring
    _ = _ := by rw [H]; ring

private theorem modeMonomial_contDiff {p : ℕ} (n : ℕ) (j : Fin p) (k : ℕ) :
    ContDiff ℝ k (modeMonomial n j) :=
  (contDiff_id.pow _).div_const _

private theorem modeCorrected_contDiff {p : ℕ} (n : ℕ) (j : Fin p) (k : ℕ) :
    ContDiff ℝ k (modeCorrected n j) :=
  (modeMonomial_contDiff n j k).mul (contDiff_const.sub (contDiff_id.div_const _))

/-- The exact identity holds even if the monomial Wronskian vanishes,
for instance at a repeated base point x=0. -/
theorem firstMode_wronskian_eq_mul (p n : ℕ) (u : ℝ) :
    familyWronskian (modeCorrected (p := p) n) u =
      familyWronskian (modeMonomial (p := p) n) u * firstModeFullIntegral n p u := by
  let L (h : ℝ) := (forwardRowMatrix p h *
    familySample (modeCorrected n) (equallySpaced p u h)).det
  let R (h : ℝ) := (forwardRowMatrix p h *
    familySample (modeMonomial n) (equallySpaced p u h)).det
  let G (h : ℝ) := gammaNodeMoment n (equallySpaced p u h)
  let c : ℝ := ((n+p).factorial : ℝ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hL := tendsto_familySample_forward_det (modeCorrected (p := p) n) u
    (modeCorrected_contDiff n)
  have hR := tendsto_familySample_forward_det (modeMonomial (p := p) n) u
    (modeMonomial_contDiff n)
  have hG := (continuous_gammaNodeMoment p n).continuousAt.tendsto.comp
    (tendsto_equallySpaced p u)
  have E (h : ℝ) : c*L h = R h*G h := by
    simp only [L, R, G, Matrix.det_mul]
    rw [mul_left_comm c, firstMode_familySample_gamma]
    ring
  have H : c*familyWronskian (modeCorrected (p := p) n) u =
      familyWronskian (modeMonomial (p := p) n) u *
        gammaNodeMoment n (fun _ : Fin p => u) :=
    tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.mul hL)
      (hR.mul hG) (Eventually.of_forall E)
  have hJ : gammaNodeMoment n (fun _ : Fin p => u) = c*firstModeFullIntegral n p u := by
    simp only [gammaNodeMoment, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      firstModeFullIntegral, c]
    rw [mul_div_cancel₀]
    · apply integral_congr_ae
      exact Eventually.of_forall fun _ => by ring
    · exact hc.ne'
  rw [hJ, ← mul_left_comm] at H
  exact mul_left_cancel₀ hc.ne' H

theorem firstMode_wronskian_ratio (p n : ℕ) (u : ℝ)
    (h : familyWronskian (modeMonomial (p := p) n) u ≠ 0) :
    familyWronskian (modeCorrected (p := p) n) u /
      familyWronskian (modeMonomial (p := p) n) u = firstModeFullIntegral n p u := by
  rw [firstMode_wronskian_eq_mul, mul_div_cancel_left₀ _ h]

private theorem forwardRowMatrix_det_exact (p : ℕ) (h : ℝ) :
    (forwardRowMatrix p h).det = ∏ i : Fin p, 1/h^i.val := by
  have H : (forwardRowMatrix p h).IsLowerTriangular := by
    intro i j hij
    exact ite_eq_right (not_le_of_gt hij)
  rw [Matrix.det_of_isLowerTriangular _ H]
  simp [forwardRowMatrix]

private theorem spaced_vandermonde_det (p : ℕ) (u h : ℝ) :
    (vandermonde (equallySpaced p u h)).det =
      (vandermonde (fun i : Fin p => (i.val:ℝ))).det * ∏ i : Fin p, h^i.val := by
  have E : equallySpaced p u h = (fun i : Fin p => (i.val:ℝ)*h+u) := by
    funext i
    simp [equallySpaced, nsmul_eq_mul, add_comm]
  rw [E, Matrix.det_vandermonde_add]
  have F : vandermonde (fun i : Fin p => (i.val:ℝ)*h) =
      vandermonde (fun i : Fin p => (i.val:ℝ)) * Matrix.diagonal (fun i : Fin p => h^i.val) := by
    ext i j
    simp [Matrix.vandermonde_apply, Matrix.mul_diagonal, mul_pow]
  rw [F, Matrix.det_mul, Matrix.det_diagonal]

private theorem normalized_modeMonomial_sample (p n : ℕ) (u : ℝ) {h : ℝ} (hh : 0 < h) :
    (forwardRowMatrix p h * familySample (modeMonomial n) (equallySpaced p u h)).det =
      (∏ i : Fin p, (equallySpaced p u h i)^n) *
        (vandermonde (fun i : Fin p => (i.val:ℝ))).det *
        ∏ j : Fin p, ((n+j.val).factorial : ℝ)⁻¹ := by
  rw [Matrix.det_mul, forwardRowMatrix_det_exact, modeMonomial_sample,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    spaced_vandermonde_det]
  have E : (∏ i : Fin p, 1/h^i.val) * (∏ i : Fin p, h^i.val) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    exact div_mul_cancel₀ _ (pow_pos hh _).ne'
  calc
    _ = ((∏ i : Fin p, 1/h^i.val) * (∏ i : Fin p, h^i.val)) *
        ((∏ i : Fin p, (equallySpaced p u h i)^n) *
          (vandermonde (fun i : Fin p => (i.val:ℝ))).det *
          ∏ j : Fin p, ((n+j.val).factorial : ℝ)⁻¹) := by ring
    _ = _ := by rw [E, one_mul]

theorem modeMonomial_wronskian_explicit (p n : ℕ) (u : ℝ) :
    familyWronskian (modeMonomial (p := p) n) u =
      (∏ _ : Fin p, u^n) * (vandermonde (fun i : Fin p => (i.val:ℝ))).det *
        ∏ j : Fin p, ((n+j.val).factorial : ℝ)⁻¹ := by
  let c := (vandermonde (fun i : Fin p => (i.val:ℝ))).det *
    ∏ j : Fin p, ((n+j.val).factorial : ℝ)⁻¹
  have hL := tendsto_familySample_forward_det (modeMonomial (p := p) n) u
    (modeMonomial_contDiff n)
  have hc : Continuous (fun x : Fin p → ℝ => (∏ i : Fin p, (x i)^n)*c) := by
    fun_prop
  have hR := hc.continuousAt.tendsto.comp (tendsto_equallySpaced p u)
  have H : familyWronskian (modeMonomial (p := p) n) u =
      (∏ _ : Fin p, u^n)*c := by
    apply tendsto_nhds_unique_of_eventuallyEq hL hR
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)] with h hh
    rw [normalized_modeMonomial_sample p n u hh]
    simp only [c, mul_assoc, Function.comp_apply]
  simpa only [c, mul_assoc] using H

theorem modeMonomial_wronskian_pos (p n : ℕ) {u : ℝ} (hu : 0 < u) :
    0 < familyWronskian (modeMonomial (p := p) n) u := by
  rw [modeMonomial_wronskian_explicit, Matrix.det_vandermonde]
  refine mul_pos (mul_pos (Finset.prod_pos fun _ _ => pow_pos hu _) ?_)
    (Finset.prod_pos fun _ _ => by positivity)
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  apply sub_pos.mpr
  have hlt : i < j := Finset.mem_Ioi.mp hj
  exact_mod_cast (show i.val < j.val from hlt)

/-- The literal quotient (5.3) on the manuscript's positive half-axis. -/
theorem firstMode_wronskian_ratio_pos (p n : ℕ) {u : ℝ} (hu : 0 < u) :
    familyWronskian (modeCorrected (p := p) n) u /
      familyWronskian (modeMonomial (p := p) n) u = firstModeFullIntegral n p u :=
  firstMode_wronskian_ratio p n u (modeMonomial_wronskian_pos p n hu).ne'

/-- The corrected Wronskian has a strict positive sign throughout
the sufficiently small positive range, for each prefix length p. -/
theorem firstMode_wronskian_pos_on_cutoff (p n : ℕ) {u : ℝ} (hu : 0 < u)
    (hcut : u ≤ ((n+p+1 : ℕ):ℝ)/4 * Real.exp (-2)) :
    0 < familyWronskian (modeCorrected (p := p) n) u := by
  rw [firstMode_wronskian_eq_mul]
  exact mul_pos (modeMonomial_wronskian_pos p n hu) (firstModeFullIntegral_pos n p hu.le hcut)

#print axioms firstMode_wronskian_pos_on_cutoff
#print axioms modeMonomial_wronskian_pos
#print axioms firstMode_wronskian_ratio_pos
#print axioms firstMode_familySample_gamma
#print axioms firstMode_wronskian_eq_mul
end Nuttall.LimitTwo
