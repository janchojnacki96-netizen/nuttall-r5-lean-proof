import Nuttall.FiniteScalarFirstCell

namespace Nuttall

private def H : ℕ := 4096

def scalarFirstLog (n : ℕ) : ℕ :=
  if n = 98 then firstScalarNextLog else firstScalarLog n

def scalarFirstBlockBins (K n : ℕ) : ℕ × ℕ :=
  (H*scalarFirstLog n/(scalarFirstLog (K+1)+1),
    min (H-1) (H*(scalarFirstLog n+1)/scalarFirstLog K))

private theorem scalarFirstLog_bounds {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 98) :
    (scalarFirstLog n:ℝ) ≤ (2^32:ℝ)*Real.log n ∧
      (2^32:ℝ)*Real.log n ≤ (scalarFirstLog n:ℝ)+1 := by
  by_cases he : n = 98
  · subst n
    rw [show scalarFirstLog 98 = firstScalarNextLog by rfl]
    have h := scalarLogBin_bounds (J := 2^32) (n := 98) (L := firstScalarNextLog) (by decide +kernel)
    have hscale : ((2^32:ℕ):ℝ) = (2^32:ℝ) := by norm_num
    rw [hscale] at h
    exact h
  · simpa only [scalarFirstLog, ite_eq_right he] using firstScalarLog_bounds hn (by omega : n ≤ 97)

private theorem scalarFirstLog_pos {K : ℕ} (hK : 2 ≤ K) (hK' : K ≤ 97) :
    0 < scalarFirstLog K := by
  have h2 : 1 < firstScalarLog 2 := by decide +kernel
  have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by exact_mod_cast hK : (2:ℝ) ≤ K)
  have hout := (scalarFirstLog_bounds hK (hK'.trans (by decide))).2
  have hlow := (firstScalarLog_bounds (n := 2) (by decide) (by decide)).1
  have h1 : (1:ℝ) < (firstScalarLog 2:ℝ) := by exact_mod_cast h2
  by_contra! h
  have hz := Nat.eq_zero_of_le_zero h
  rw [hz, Nat.cast_zero, zero_add] at hout
  exact (not_lt_of_ge hout) (h1.trans_le (hlow.trans (mul_le_mul_of_nonneg_left hlog (by positivity))))

/-- The log enclosures bound the actual norm-table index in each cell
of the first rank block. The upper endpoint is clipped to the last active bin. -/
theorem scalarFirstBlock_lookup {u : ℝ} (hu : 0 < u) {K n : ℕ} (hK : lastActiveTheta u = K)
    (hK' : K ∈ Finset.Icc 2 97) (hn : n ∈ Finset.Icc 2 K) :
    let j := ⌊(H:ℝ)*(thetaKnot n/u)⌋₊
    (scalarFirstBlockBins K n).1 ≤ j ∧ j ≤ (scalarFirstBlockBins K n).2 := by
  have hKbounds := Finset.mem_Icc.mp hK'
  have hnbounds := Finset.mem_Icc.mp hn
  have hN := scalarFirstLog_bounds hnbounds.1 (by omega : n ≤ 98)
  have hF := scalarFirstLog_bounds hKbounds.1 (by omega : K ≤ 98)
  have hL := scalarFirstLog_bounds (n := K+1) (by omega) (by omega)
  have hactive : n ≤ lastActiveTheta u := hK ▸ hnbounds.2
  have hb := scalarLookupBin_bounds (H := H) (J := 2^32) (first := K) (last := K) (n := n)
    (by decide) (by decide) hu (by omega) hK.ge hK.le (by omega) hactive
    (scalarFirstLog_pos hKbounds.1 hKbounds.2)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hN.1)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hN.2)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hF.1)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using hL.2)
  have ht : ⌊(H:ℝ)*(thetaKnot n/u)⌋₊ < H := by
    have hH : 0 < (H:ℝ) := by norm_num [H]
    have har : n ≤ lastActiveTheta u := hK ▸ hnbounds.2
    have hpos : 0 < n := by omega
    have hd := (div_lt_one hu).2 ((thetaKnot_lt_iff n hpos u).2
      ((le_lastActiveTheta_iff hpos u).mp har))
    have hl : 0 ≤ (H:ℝ)*(thetaKnot n/u) := by unfold thetaKnot; positivity
    exact (Nat.floor_lt hl).2 (by simpa only [mul_one] using mul_lt_mul_of_pos_left hd hH)
  exact ⟨hb.1, le_min (by omega) (hb.2.trans (min_le_right _ _))⟩

private theorem scalarFirstBlock_logRange :
    ∀ n ∈ Finset.Icc 2 98,
      2977044471 ≤ scalarFirstLog n ∧ scalarFirstLog n ≤ firstScalarNextLog := by
  decide +kernel

/-- Every lookup in the first block starts at bin 619 or later. The
integer cache can omit the prefix below this smallest possible bin. -/
theorem scalarFirstBlockBins_lower {K n : ℕ} (hK : K ∈ Finset.Icc 2 97)
    (hn : n ∈ Finset.Icc 2 K) : 619 ≤ (scalarFirstBlockBins K n).1 := by
  have hK' := Finset.mem_Icc.mp hK
  have hn' := Finset.mem_Icc.mp hn
  have hN := (scalarFirstBlock_logRange n (Finset.mem_Icc.2 ⟨hn'.1, by omega⟩)).1
  have hnext := (scalarFirstBlock_logRange (K+1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).2
  have h := Nat.div_le_div (Nat.mul_le_mul_left H hN) (Nat.succ_le_succ hnext) (by simp)
  have hb : 619 ≤ H*2977044471/(firstScalarNextLog+1) := by decide
  exact hb.trans h

#print axioms scalarFirstBlockBins_lower
#print axioms scalarFirstBlock_lookup

end Nuttall
