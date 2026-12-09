import Nuttall.FourierWitnessAliasing

namespace Nuttall

open scoped BigOperators

private noncomputable def finiteAliasedCoeff (N : ℕ) (ζ : ℂ) (F : Finset ℤ)
    (c : ℤ → ℂ) (k : ℤ) : ℂ :=
  (∑ j ∈ Finset.range N, ∑ m ∈ F, c m*(ζ^(m-k))^j)/(N:ℂ)

/-- Subtracting the retained coefficient leaves only its other aliases. -/
theorem finiteAliasedCoeff_sub_eq_sum {N : ℕ} (hN : 0 < N) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) {F : Finset ℤ} {k : ℤ} (hk : k ∈ F)
    (c : ℤ → ℂ) :
    finiteAliasedCoeff N ζ F c k - c k =
      ∑ m ∈ F.erase k, if (N:ℤ) ∣ m-k then c m else 0 := by
  classical
  let g (m : ℤ) := if (N:ℤ) ∣ m-k then c m else 0
  rw [finiteAliasedCoeff,dft_sample_aliasing_finite hN hζ]
  change ((∑ m ∈ F,g m) - c k) = ∑ m ∈ F.erase k,g m
  rw [← Finset.sum_erase_add _ g hk]
  simp [g]

/-- A congruence with an index in the interior of a length-N centered band
cannot come from a different index in the closed centered band. -/
theorem alias_index_outside_band {N : ℕ} {m k : ℤ} (hne : m ≠ k)
    (hk : 2*|k| < (N:ℤ)) (hd : (N:ℤ) ∣ m-k) :
    (N:ℤ) < 2*|m| := by
  have ha := Int.natAbs_le_of_dvd_ne_zero hd (sub_ne_zero.mpr hne)
  have hdiff : (N:ℤ) ≤ |m-k| := by
    simpa only [Int.natCast_natAbs,abs_of_nonneg (Int.natCast_nonneg N)] using (Int.ofNat_le.mpr ha)
  have htri : |m-k| ≤ |m|+|k| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le m (-k)
  omega

/-- A general weighted Fourier error bound over finitely many retained
coefficients. In this application each weight is a half-period integral. -/
theorem norm_weighted_finite_alias_error {N : ℕ} (hN : 0 < N) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ N) {F K : Finset ℤ} (hKF : K ⊆ F)
    (c w : ℤ → ℂ) :
    ‖∑ k ∈ K,w k*(finiteAliasedCoeff N ζ F c k - c k)‖ ≤
      ∑ k ∈ K, ‖w k‖ *
        (∑ m ∈ F.erase k, if (N:ℤ) ∣ m-k then ‖c m‖ else 0) := by
  classical
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro k hk
  rw [norm_mul, finiteAliasedCoeff_sub_eq_sum hN hζ (hKF hk)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro m _
  split_ifs <;> simp_all

#print axioms finiteAliasedCoeff_sub_eq_sum
#print axioms alias_index_outside_band
#print axioms norm_weighted_finite_alias_error

end Nuttall
