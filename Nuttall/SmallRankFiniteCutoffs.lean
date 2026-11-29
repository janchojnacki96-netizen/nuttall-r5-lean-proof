import Nuttall.FiniteSliceUpperBound
import Nuttall.FiniteScalarGeometry
import Nuttall.ShiftEarlierSum
import Nuttall.FiniteScalarFirstNormTable
import Nuttall.FiniteScalarBlockCover
import Nuttall.ShiftedMomentWronskianAtKnots

namespace Nuttall

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

/-- Cutoff and upper logarithm parameters for the slice estimate at ranks 9–32. -/
private def smallRankCutoffParameters : Array (ℕ × ℕ) := #[
  (100, 1), (100, 1), (100, 1), (102, 198028),
  (104, 392209), (106, 582691), (108, 769612), (110, 953103),
  (111, 1043602), (112, 1133288), (114, 1310284), (115, 1397621),
  (116, 1484202), (117, 1570039), (119, 1739535), (120, 1823217),
  (121, 1906205), (122, 1988510), (123, 2070143), (124, 2151115),
  (124, 2151115), (125, 2231437), (126, 2311119), (127, 2390171)
]

def smallRankFiniteSliceCutoff (r : ℕ) : FiniteSliceCutoff :=
  let params := smallRankCutoffParameters[r-9]?.getD (0, 0)
  ⟨r, r, params.1, params.2⟩

private theorem smallRankCutoffParameters_checked :
    ∀ r ∈ Finset.Icc 9 32, checkFiniteSliceCutoff (smallRankFiniteSliceCutoff r) = true := by
  decide +kernel

theorem smallRankFiniteSliceCutoff_checked {r : ℕ} (hlo : 9 ≤ r) (hhi : r ≤ 32) :
    checkFiniteSliceCutoff (smallRankFiniteSliceCutoff r) = true :=
  smallRankCutoffParameters_checked r (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)

/-- The cutoff controls the entire complement of the central cube for the
small ranks, with the same relative mass bound as the intermediate rows. -/
theorem shiftedOrthant_smallRank_relative_tail_le {r p : ℕ}
    (hlo : 9 ≤ r) (hhi : r ≤ 32) (hp : 1 ≤ p) (hpr : p ≤ r) {t : ℝ} (ht : 0 ≤ t) :
    let F := shiftedOrthantIntegrand (thetaScale t) (fun i _ : Fin p =>
      shiftedMoment (2*r-p+i.val-1))
    (∫ u in (thetaCentralCube p (smallRankFiniteSliceCutoff r).cutoff)ᶜ, |F u|
      ∂positiveOrthant p) ≤ ((p:ℝ)/(4*(r:ℝ))) * ∫ u, |F u| ∂positiveOrthant p := by
  exact shiftedOrthant_finite_relative_tail_le (smallRankFiniteSliceCutoff r)
    (smallRankFiniteSliceCutoff_checked hlo hhi) (by omega) hp hpr le_rfl ht

private theorem smallRank_initialCells_margin {r p k : ℕ} {u : ℝ}
    (hr : 9 ≤ r) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
    (hu : 0 < u) (hK : lastActiveTheta u ≤ 2) :
    ‖realMatrixSymmetricPart
      (summedCorrectedShiftCore (2*r-p+k-2) k u * shiftSignMatrix k)-1‖ < 1 := by
  let M := 2*r-p+k-2
  let K := lastActiveTheta u
  let A := fun n : ℕ =>
    realMatrixSymmetricPart (correctedShiftCore M k u (thetaKnot n/u) * shiftSignMatrix k)
  have hdim := scalarRankBlock_dimensions (R := 9) (by decide) hr hk hkp hpr
  have hN : (9:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast hdim.1
  have huB : u ≤ 11/20 := by
    have hcut := (scalarCutoffIndex_bounds (b := 55) (K := 3) (by decide +kernel)).1
    apply le_cutoff_of_lastActiveTheta_lt (K := 3) (by omega)
    norm_num at hcut ⊢
    exact hcut
  have hE : ‖A 1-1‖ ≤ (11/20)*((1:ℝ)/9+3/10) := by
    unfold A
    simp only [thetaKnot, Nat.cast_one, Real.log_one, zero_div]
    apply (norm_firstScalarCorrected_term_le (r := 9) hdim.2.1
      (by norm_num) hN hu.le huB).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hs : Real.sqrt (Real.pi/9) ≤ 3/5 := by
      refine (Real.sqrt_le_iff).2 ⟨by norm_num, ?_⟩
      linarith only [Real.pi_lt_d6]
    linarith only [hs]
  have hKpos : 1 ≤ K := lastActiveTheta_pos hu
  rw [summedCorrectedShiftCore, activeThetaIndices_eq_Icc]
  apply summedShiftCore_symmetric_margin_of_score (K := K) hKpos
  change ‖A 1-1‖+(∑ n ∈ Finset.Icc 2 K,(1/Real.sqrt (n:ℝ))*‖A n‖) < 1
  by_cases h : K = 1
  · rw [h, show Finset.Icc (2:ℕ) 1 = ∅ by decide, Finset.sum_empty, add_zero]
    exact hE.trans_lt (by norm_num)
  have K₂ : K = 2 := by omega
  let d := thetaKnot 2/u
  let s := shiftScale d
  have hd : 5/8 ≤ d := by
    apply (show (5/8:ℝ) ≤ thetaKnot 2/(11/20) by
      apply (le_div_iff₀ (by norm_num)).2
      linarith only [shiftEarlier_thetaKnot_two_lower]).trans
    exact thetaKnot_two_div_le hu huB (by decide)
  have hd₀ : 0 < d := (by norm_num : (0:ℝ) < 5/8).trans_le hd
  have hd₁ : d < 1 := (activeTheta_shiftFraction hu (n := 2) (by
    rw [activeThetaIndices_eq_Icc]
    change 2 ∈ Finset.Icc 1 K
    rw [K₂]
    decide)).2
  have hs₀ : 0 ≤ s := (shiftScale_pos hd₀.le hd₁).le
  have hs₁ : s ≤ 1 := (shiftScale_le_exp_neg hd₀.le hd₁.le).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd₀.le))
  have hcorr : Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2) ≤ 2/3 := by
    apply (Real.sqrt_le_iff).2 ⟨by norm_num, ?_⟩
    exact (scalarNormBin_correction_sq (by norm_num : (0:ℝ) < 5/8) hd hd₁.le).trans
      (by norm_num)
  have hA₂ : ‖A 2‖ ≤ 1+11/135 := by
    have hnorm := norm_scalarCorrected_of_base_le hdim.2.1 hu.le hd₀ hd₁
      (norm_scalarBase_le_one hdim.2.1 hd₀.le hd₁)
    apply hnorm.trans
    apply add_le_add le_rfl
    have hb : 2*u/((M:ℝ)+1) ≤ (11/10)/9 :=
      (div_le_div_of_nonneg_right (by linarith only [huB] : 2*u ≤ 11/10) (by positivity)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN)
    have hb' : 2*u/((M:ℝ)+1)*s^(M-2*(k-1)) ≤ (11/10)/9 :=
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs₀ hs₁)).trans hb
    exact (mul_le_mul hb' hcorr (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hw : (1:ℝ)/Real.sqrt 2 ≤ 708/1000 := by
    have h : (1000/708:ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    apply (div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))).2
    linarith only [h]
  rw [K₂, Finset.Icc_self, Finset.sum_singleton, Nat.cast_ofNat]
  exact (add_le_add hE (mul_le_mul hw hA₂ (norm_nonneg _) (by norm_num))).trans_lt (by norm_num)

/-- For every rank at least nine the first two active-index cells have
positive Wronskians. The same estimate covers the admissible knot limits. -/
theorem shiftedMomentWronskian_pos_of_smallRank_initialCells {r p k : ℕ} {u : ℝ}
    (hr : 9 ≤ r) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
    (hu : 0 < u) (hK : lastActiveTheta u ≤ 2)
    (hoff : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n) :
    0 < shiftedMomentWronskian (2*r-p) k u :=
  shiftedMomentWronskian_pos_of_symmetric_margin (by omega) hu hoff
    (smallRank_initialCells_margin hr hk hkp hpr hu hK)

theorem shiftedMomentWronskian_pos_at_knots_of_smallRank_initialCells {r p k : ℕ} {u : ℝ}
    (hr : 9 ≤ r) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r) (hL : k < 2*r-p)
    (hu : 0 < u) (hK : lastActiveTheta u ≤ 2) :
    0 < shiftedMomentWronskian (2*r-p) k u :=
  shiftedMomentWronskian_pos_at_knots_of_symmetric_margin hL (by omega) hu
    (smallRank_initialCells_margin hr hk hkp hpr hu hK)

/-- For ranks 9–32 the only central tests still required by this
certificate are the cells with at least three active theta terms. -/
theorem signRegularWronskians_two_mul_of_smallRank_centralCells {r : ℕ}
    (hlo : 9 ≤ r) (hhi : r ≤ 32)
    (hkn : ∀ p k : ℕ, 1 ≤ k → k ≤ p → p ≤ r → k < 2*r-p →
      ∀ u : ℝ, 0 < u → u ≤ (smallRankFiniteSliceCutoff r).cutoff → 3 ≤ lastActiveTheta u →
        0 < shiftedMomentWronskian (2*r-p) k u)
    (hoff : ∀ p k : ℕ, 1 ≤ k → k ≤ p → p ≤ r →
      ∀ u : ℝ, 0 < u → u ≤ (smallRankFiniteSliceCutoff r).cutoff → 3 ≤ lastActiveTheta u →
        (∀ n : ℕ, 0 < n → u ≠ thetaKnot n) → 0 < shiftedMomentWronskian (2*r-p) k u) :
    signRegularWronskians (2*r) r := by
  refine signRegularWronskians_two_mul_of_finiteSlice (smallRankFiniteSliceCutoff r)
    (smallRankFiniteSliceCutoff_checked hlo hhi) (by omega) le_rfl ?_ ?_
  · intro p k hk hkp hpr hL u hu hub
    by_cases hK : lastActiveTheta u ≤ 2
    · exact shiftedMomentWronskian_pos_at_knots_of_smallRank_initialCells hlo hk hkp hpr hL hu hK
    · exact hkn p k hk hkp hpr hL u hu hub (by omega)
  · intro p k hk hkp hpr u hu hub hne
    by_cases hK : lastActiveTheta u ≤ 2
    · exact shiftedMomentWronskian_pos_of_smallRank_initialCells hlo hk hkp hpr hu hK hne
    · exact hoff p k hk hkp hpr u hu hub (by omega) hne

#print axioms shiftedOrthant_smallRank_relative_tail_le
#print axioms shiftedMomentWronskian_pos_at_knots_of_smallRank_initialCells

#print axioms signRegularWronskians_two_mul_of_smallRank_centralCells

end Nuttall
