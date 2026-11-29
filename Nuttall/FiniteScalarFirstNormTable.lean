import Nuttall.FiniteScalarFirstNormData
import Nuttall.ShiftScalarFirstTerm

namespace Nuttall

open scoped Matrix.Norms.L2Operator
open FirstScalarNormData

attribute [local irreducible] centralRoot correctionRoot centralCost centralSize windows firstScalarNormTable smallCost

private theorem firstScalarCoarse_bound :
    1+(229/100:ℝ)*(1/1450+Real.sqrt (Real.pi/1450)) ≤ (coarse:ℝ)/(D:ℝ) := by
  change _ ≤ (1162003:ℝ)/1048576
  let x : ℝ := ((1162003:ℝ)/1048576-1)/(229/100)-1/1450
  have hx : 0 ≤ x := by norm_num [x]
  have hs : Real.sqrt (Real.pi/1450) ≤ x := by
    refine (Real.sqrt_le_iff).2 ⟨hx, ?_⟩
    exact (div_le_div_of_nonneg_right Real.pi_lt_d6.le (by norm_num)).trans
      (by norm_num [x])
  dsimp only [x] at hs
  linarith only [hs]

private theorem firstScalarCoarse_of_dimensions {M : ℕ} {u : ℝ}
    (hR : R ≤ M+1) (hub : u ≤ 229/100) :
    1+u*(1/((M:ℝ)+1)+Real.sqrt (Real.pi/((M:ℝ)+1))) ≤ (coarse:ℝ)/(D:ℝ) := by
  have hN : (1450:ℝ) ≤ (M:ℝ)+1 := by
    change 1450 ≤ M+1 at hR
    exact_mod_cast hR
  have h1450 : 0 < (1450:ℝ) := by norm_num
  let a : ℝ := 1/((M:ℝ)+1)+Real.sqrt (Real.pi/((M:ℝ)+1))
  let b : ℝ := 1/1450+Real.sqrt (Real.pi/1450)
  have hfac : a ≤ b := add_le_add (one_div_le_one_div_of_le h1450 hN)
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le h1450 hN))
  have hnonneg : 0 ≤ a := by dsimp only [a]; positivity
  have hcut : 0 ≤ (229/100:ℝ) := by norm_num
  have hprod : u*a ≤ (229/100:ℝ)*b := mul_le_mul hub hfac hnonneg hcut
  change 1+u*a ≤ _
  exact (add_le_add_right hprod 1).trans firstScalarCoarse_bound

private theorem scalarNormSmall_of_bounds {M k scale base corr : ℕ} {u d : ℝ}
    (hk : 2*(k-1) ≤ M) (hu : 0 ≤ u) (hd : 0 < d) (hd₁ : d < 1)
    (hb : ‖realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k)‖ ≤ (base:ℝ)/scale)
    (hc : let s := shiftScale d
      (2*u/((M:ℝ)+1))*s^(M-2*(k-1))*
        Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2) ≤ (corr:ℝ)/scale) :
    ‖realMatrixSymmetricPart (correctedShiftCore M k u d * shiftSignMatrix k)‖ ≤
      ((base+corr:ℕ):ℝ)/scale := by
  rw [Nat.cast_add,add_div]
  exact (norm_scalarCorrected_of_base_le hk hu hd hd₁ hb).trans
    (add_le_add_right hc ((base:ℝ)/scale))

private theorem firstScalarCentralCost_sound {j M k x : ℕ} {d : ℝ}
    (hj : 0 < j) (hjH : j < H) (hlo : (j:ℝ)/(H:ℝ) ≤ d)
    (hhi : d ≤ ((j:ℝ)+1)/(H:ℝ)) (hd₁ : d < 1)
    (hk : 2*(k-1) ≤ M) (hM : M₀ ≤ M) (hx : x ∈ windows) :
    ‖realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k)‖ ≤
      (centralCost j x:ℝ)/(D:ℝ) := by
  have hD : 0 < D := by decide
  have hH : 0 < H := by decide
  have hD' : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hd : 0 ≤ d := (by positivity : 0 ≤ (j:ℝ)/(H:ℝ)).trans hlo
  have hw : ∀ v ∈ windows, 0 < centralSize v ∧ centralSize v+4*v+8*v^2 ≤ M₀ := by decide +kernel
  have hv := hw x hx
  unfold centralCost
  dsimp only
  by_cases hr₀ : centralRoot j x = 0
  · simpa only [ite_eq_left hr₀,div_self hD'.ne'] using norm_scalarBase_le_one hk hd hd₁
  · rw [ite_eq_right hr₀]
    have hr : (centralRoot j x)^2*H^4 ≤ scalarNormBinProduct H j*centralSize x*D^2 := by
      unfold centralRoot
      exact (Nat.le_div_iff_mul_le (pow_pos hH _)).1 (Nat.sqrt_le' _)
    exact scalarNormBin_base_of_check hD hH hj hjH hlo hhi hd₁ hk hv.1
      (hv.2.trans hM) (Nat.pos_of_ne_zero hr₀) hr

private theorem scalarWindowMin_sound {D : ℕ} (hD : 0 < (D:ℝ))
    {a : ℝ} (ha : a ≤ 1) (cost : ℕ → ℕ) (windows : List ℕ)
    (hcost : ∀ x ∈ windows, a ≤ (cost x:ℝ)/(D:ℝ)) :
    a ≤ (((windows.map cost).foldr min D:ℕ):ℝ)/(D:ℝ) := by
  induction windows with
  | nil => simpa only [List.map_nil,List.foldr_nil,div_self hD.ne'] using ha
  | cons x l ih =>
    simp only [List.map_cons,List.foldr_cons,Nat.cast_min]
    rw [← min_div_div_right hD.le]
    exact le_min (hcost x (by simp)) (ih (fun y hy => hcost y (List.mem_cons_of_mem x hy)))

private theorem correctionSquare_of_ceil {num den : ℕ} (hden : 0 < den) :
    num ≤ (Nat.sqrt (num ⌈/⌉ den)+1)^2*den := by
  rw [Nat.mul_comm _ den]
  exact ((ceilDiv_le_iff_le_mul hden).1 le_rfl).trans
    (Nat.mul_le_mul_left den (Nat.lt_succ_sqrt' _).le)

private theorem firstScalarCorrectionSquare (j : ℕ) (hj : 0 < j) :
    correctionNum j*D^2 ≤ (correctionRoot j)^2*correctionDen j := by
  unfold correctionRoot
  have hH : 0 < H := by decide
  have hden : 0 < correctionDen j :=
    Nat.mul_pos (Nat.mul_pos (by decide : 0 < 8) (pow_pos hH 2)) (pow_pos hj 2)
  exact correctionSquare_of_ceil hden

private theorem firstScalarCutoff_le_scaled :
    (229/100:ℝ) ≤ (ub:ℝ)/(D:ℝ) := by
  norm_num [ub, D]

private theorem firstScalarSmall_sound {j M k : ℕ} {u d : ℝ}
    (hj : 0 < j) (hjH : j < H) (hlo : (j:ℝ)/(H:ℝ) ≤ d)
    (hhi : d ≤ ((j:ℝ)+1)/(H:ℝ)) (hd₁ : d < 1)
    (hu : 0 ≤ u) (hub : u ≤ 229/100)
    (hk : 2*(k-1) ≤ M) (hM : M₀ ≤ M) :
    ‖realMatrixSymmetricPart (correctedShiftCore M k u d * shiftSignMatrix k)‖ ≤
      (smallCost j:ℝ)/(D:ℝ) := by
  have hD : 0 < D := by decide
  have hH : 0 < H := by decide
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hd : 0 ≤ d := (by positivity : 0 ≤ (j:ℝ)/(H:ℝ)).trans hlo
  have hbase := scalarWindowMin_sound hD' (norm_scalarBase_le_one hk hd hd₁)
    (centralCost j) windows (fun x hx => firstScalarCentralCost_sound hj hjH hlo hhi hd₁ hk hM hx)
  have hcorr := scalarNormBin_correction_cost_of_check (k := k) (ub := ub) hD hH hj hjH hlo hd₁ hu
    (hub.trans firstScalarCutoff_le_scaled) hM (firstScalarCorrectionSquare j hj)
  have hd' : 0 < d := (by positivity : 0 < (j:ℝ)/(H:ℝ)).trans_le hlo
  rw [smallCost]
  exact scalarNormSmall_of_bounds (scale := D)
    (base := (windows.map (centralCost j)).foldr min D)
    (corr := scalarNormCorrection D M₀ ub (correctionRoot j))
    hk hu hd' hd₁ hbase hcorr

theorem firstScalarTable_sound {j M k : ℕ} {u d : ℝ}
    (hj : 0 < j) (hjH : j < H) (hlo : (j:ℝ)/(H:ℝ) ≤ d)
    (hhi : d ≤ ((j:ℝ)+1)/(H:ℝ)) (hd₁ : d < 1)
    (hu : 0 ≤ u) (hub : u ≤ 229/100)
    (hk : 2*(k-1) ≤ M) (hR : R ≤ M+1)
    (hM : M-2*(k-1) < R/20 → M₀ ≤ M) :
    ‖realMatrixSymmetricPart (correctedShiftCore M k u d * shiftSignMatrix k)‖ ≤
      (firstScalarNormTable j:ℝ)/(D:ℝ) := by
  have hD : 0 < D := by decide
  have hH : 0 < H := by decide
  have hD' : 0 ≤ (D:ℝ) := by exact_mod_cast hD.le
  by_cases hs : M-2*(k-1) < R/20
  · have ht : smallCost j ≤ firstScalarNormTable j := by unfold firstScalarNormTable; exact le_max_left _ _
    exact (firstScalarSmall_sound hj hjH hlo hhi hd₁ hu hub hk (hM hs)).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) hD')
  · have ht : scalarNormLarge D H j R coarse ≤ firstScalarNormTable j := by unfold firstScalarNormTable; exact le_max_right _ _
    have hlarge := scalarNormBin_large_of_bound (coarse := coarse) hD hH hj hjH hlo hd₁ hu hk
      (le_of_not_gt hs) (firstScalarCoarse_of_dimensions hR hub)
    exact hlarge.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr ht) hD')

/-- The computed norm table bounds every positive shift in the K=97 cell,
uniformly for ranks at least 1450 and up to the first cutoff in u. -/
theorem firstScalarCell_termwise_norm {r p k n : ℕ} {u : ℝ} (hr : 1450 ≤ r)
    (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
    (hu : 0 < u) (hub : u ≤ 229/100) (hK : lastActiveTheta u = 97)
    (hn : n ∈ Finset.Icc 2 97) :
    let M := 2*r-p+k-2
    ‖realMatrixSymmetricPart (correctedShiftCore M k u (thetaKnot n/u) * shiftSignMatrix k)‖ ≤
      (firstScalarNormBound n:ℝ)/(2^20:ℝ) := by
  let M := 2*r-p+k-2
  let d := thetaKnot n/u
  let j := ⌊(H:ℝ)*d⌋₊
  have hb := firstScalarNormTable_checked n hn
  obtain ⟨hn₂,hn₉₇⟩ := Finset.mem_Icc.1 hn
  obtain ⟨hlo,hhi⟩ := firstScalarCell_lookup_bounds hu hK hn₂ hn₉₇
  have hj : 0 < j := hb.1.trans_le hlo
  have hd : 0 ≤ d := by
    unfold d thetaKnot
    exact div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
      (by norm_num)) hu.le
  have hd₁ : d < 1 := (div_lt_one hu).2 ((thetaKnot_lt_iff n (by omega) u).2
    ((le_lastActiveTheta_iff (show 0 < n by omega) u).mp (hK ▸ hn₉₇)))
  have hH : 0 < (H:ℝ) := by norm_num [H]
  have hfloor := Nat.floor_le (mul_nonneg hH.le hd)
  have hceil := Nat.lt_floor_add_one ((H:ℝ)*d)
  have hjH : j < H := by
    have ht : (j:ℝ) < (H:ℝ) := hfloor.trans_lt (by simpa using mul_lt_mul_of_pos_left hd₁ hH)
    exact_mod_cast ht
  have hj' : j ≤ 4095 := by change j < 4096 at hjH; omega
  have htable := hb.2 j (Finset.mem_Icc.2 ⟨hlo,le_min hj' hhi⟩)
  have hdim := scalarRankBlock_dimensions (R := 1450) (by decide) hr hk hkp hpr
  have hlo' : (j:ℝ)/(H:ℝ) ≤ d := (div_le_iff₀ hH).2 (by simpa only [mul_comm] using hfloor)
  have hhi' : d ≤ ((j:ℝ)+1)/(H:ℝ) := (le_div_iff₀ hH).2 (by simpa only [mul_comm] using hceil.le)
  have hM : M-2*(k-1) < R/20 → M₀ ≤ M := by
    intro h
    apply hdim.2.2.2.1
    change M-2*(k-1) < 1450/20 at h
    have hdif : M-2*(k-1) = 2*r-p-k := by dsimp [M]; omega
    simpa only [hdif] using h
  apply (firstScalarTable_sound (j := j) (M := M) hj hjH hlo' hhi' hd₁ hu.le hub
    hdim.2.1 hdim.1 hM).trans
  rw [show (2^20:ℝ) = (D:ℝ) by simp only [D, Nat.cast_pow, Nat.cast_ofNat]]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr htable) (by positivity)

/-- The strict margin for the first cell, with both the first term and
all positive-shift contributions certified by Lean. -/
theorem firstScalarCell_certified_score {r p k : ℕ} {u : ℝ} (hr : 1450 ≤ r)
    (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
    (hu : 0 < u) (hub : u ≤ 229/100) (hK : lastActiveTheta u = 97) :
    let M := 2*r-p+k-2
    let A := fun n : ℕ => realMatrixSymmetricPart
      (correctedShiftCore M k u (thetaKnot n/u) * shiftSignMatrix k)
    ‖A 1-1‖ + (∑ n ∈ Finset.Icc (2:ℕ) 97, 1/Real.sqrt (n:ℝ)*‖A n‖) < 1 := by
  have hdim := scalarRankBlock_dimensions (R := 1450) (by decide) hr hk hkp hpr
  apply firstScalarCell_margin_of_normBounds
  · simp only [thetaKnot, Nat.cast_one, Real.log_one, zero_div]
    exact norm_firstScalarCorrected_term_le hdim.2.1
      (by norm_num) (by exact_mod_cast hdim.1) hu.le hub
  · intro n hn
    exact ⟨norm_nonneg _, firstScalarCell_termwise_norm hr hk hkp hpr hu hub hK hn⟩

/-- The sum of the first-term error and the weighted norms of the
remaining active terms controls the signed, symmetrized perturbation. -/
theorem summedShiftCore_symmetric_margin_of_score {M k K : ℕ} {u : ℝ}
    (hK : 1 ≤ K)
    (hscore :
      let A := fun n : ℕ => realMatrixSymmetricPart
        (correctedShiftCore M k u (thetaKnot n/u) * shiftSignMatrix k)
      ‖A 1-1‖ + (∑ n ∈ Finset.Icc (2:ℕ) K, 1/Real.sqrt (n:ℝ)*‖A n‖) < 1) :
    ‖realMatrixSymmetricPart
      ((∑ n ∈ Finset.Icc (1:ℕ) K,
        (Real.sqrt (n:ℝ))⁻¹ • correctedShiftCore M k u (thetaKnot n/u)) *
        shiftSignMatrix k)-1‖ < 1 := by
  let A := fun n : ℕ => correctedShiftCore M k u (thetaKnot n/u)
  let J := shiftSignMatrix k
  let B := fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹ • A n
  let S := Finset.Icc (2:ℕ) K
  let X := fun n : ℕ => realMatrixSymmetricPart (A n*J)
  have hadd (s : Finset ℕ) :
      realMatrixSymmetricPart ((∑ n ∈ s, B n)*J) =
        ∑ n ∈ s, (Real.sqrt (n:ℝ))⁻¹ • X n := by
    induction s using Finset.induction_on with
    | empty =>
      simp [realMatrixSymmetricPart]
    | @insert n s hn hrec =>
      simp only [Finset.sum_insert hn, add_mul, realMatrixSymmetricPart_add, hrec]
      rw [show B n*J = (Real.sqrt (n:ℝ))⁻¹ • (A n*J) from Matrix.smul_mul _ _ _,
        realMatrixSymmetricPart_smul]
  have hn : 1 ∉ S := by simp [S]
  have hS : Finset.Icc (1:ℕ) K = insert 1 S := by
    ext n
    simp only [S,Finset.mem_insert,Finset.mem_Icc]
    omega
  change ‖realMatrixSymmetricPart ((∑ n ∈ Finset.Icc (1:ℕ) K, B n)*J)-1‖ < 1
  rw [hadd,hS,Finset.sum_insert hn]
  simp only [Nat.cast_one,Real.sqrt_one,inv_one,one_smul]
  rw [add_sub_right_comm]
  apply (norm_add_le _ _).trans_lt
  refine (add_le_add le_rfl (norm_sum_le S _)).trans_lt ?_
  simp only [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  simpa only [one_div] using hscore

/-- The certified score controls the unit perturbation of the full
signed and symmetrized sum in the K=97 cell. -/
theorem firstScalarCell_certified_margin {r p k : ℕ} {u : ℝ} (hr : 1450 ≤ r)
    (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
    (hu : 0 < u) (hub : u ≤ 229/100) (hK : lastActiveTheta u = 97) :
    let M := 2*r-p+k-2
    ‖realMatrixSymmetricPart
      ((∑ n ∈ Finset.Icc (1:ℕ) 97,
        (Real.sqrt (n:ℝ))⁻¹ • correctedShiftCore M k u (thetaKnot n/u)) *
        shiftSignMatrix k)-1‖ < 1 := by
  exact summedShiftCore_symmetric_margin_of_score (by decide)
    (firstScalarCell_certified_score hr hk hkp hpr hu hub hK)

#print axioms firstScalarCell_certified_margin
#print axioms firstScalarCell_certified_score
#print axioms firstScalarCell_termwise_norm

end Nuttall
