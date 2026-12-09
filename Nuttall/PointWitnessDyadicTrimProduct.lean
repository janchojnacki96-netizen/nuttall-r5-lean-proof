import Nuttall.PointWitnessArithmeticDyadic
import Nuttall.SignedRadixDyadicSkip
import Mathlib.Data.Fin.Embedding

namespace Nuttall.PointWitnessArithmeticData

open scoped BigOperators

private def trimRev (d : PointWitnessArithmeticData) (i : Fin d.dimension) (j : ℕ) : ℤ :=
  if h : j < i.val+1 then d.c i (Fin.castLE i.isLt (Fin.rev ⟨j,h⟩))
  else 0

def dyadicTrimProduct (d : PointWitnessArithmeticData) (b : ℕ)
    (i : Fin d.dimension) : Array ℤ :=
  let X := signedRadixPackDyadic b (i.val+1) (d.trimRev i)
  let Y := signedRadixPackDyadic b (2*i.val+1) d.hankelCoeff
  signedRadixDecodeDyadicArray b (i.val+1) (signedRadixDyadicSkip b i.val (X*Y))

private theorem sum_trim_rev_abs (d : PointWitnessArithmeticData) (i : Fin d.dimension) :
    (∑ j ∈ Finset.range (i.val+1), |d.trimRev i j|) ≤ ∑ j : Fin d.dimension, |d.c i j| := by
  let e := Fin.castLEEmb i.isLt
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [trimRev,Fin.isLt,dite_eq_left,Fin.eta]
  have H := Equiv.sum_comp Fin.revPerm (fun j : Fin (i.val+1) => |d.c i (e j)|)
  change (∑ j : Fin (i.val+1), |d.c i (e (Fin.rev j))|) ≤ _
  calc
    _ = ∑ j : Fin (i.val+1), |d.c i (e j)| := by
      simpa only [Fin.revPerm_apply] using H
    _ = ∑ j ∈ Finset.univ.map e, |d.c i j| := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)

private theorem coeff_trim (d : PointWitnessArithmeticData) (i j : Fin d.dimension)
    (hj : j ≤ i) :
    (radixPolynomial (i.val+1) (d.trimRev i) *
      radixPolynomial (2*i.val+1) d.hankelCoeff).coeff (i.val+j.val) = d.f i j := by
  let e := Fin.castLEEmb i.isLt
  let v (k : Fin d.dimension) := d.c i k*d.b k j
  have Hsmall : (∑ k : Fin (i.val+1), v (e k)) = ∑ k : Fin d.dimension, v k := by
    rw [← Finset.sum_map]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hkm
    have hk : i.val+1 ≤ k.val := by
      by_contra! h
      exact hkm (Finset.mem_map.mpr ⟨⟨k.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩)
    have hki : ¬ k ≤ i := by
      change ¬ k.val ≤ i.val
      omega
    simp [v,c,hki]
  rw [radixPolynomial_mul_coeff,← Fin.sum_univ_eq_sum_range]
  change _ = ∑ k, v k
  rw [← Hsmall,← Equiv.sum_comp Fin.revPerm (fun k : Fin (i.val+1) => v (e k))]
  apply Finset.sum_congr rfl
  intro l _
  have jl : j.val ≤ i.val := hj
  have ll := l.isLt
  have h₀ : l.val ≤ i.val+j.val := by omega
  have h₁ : i.val+j.val-l.val < 2*i.val+1 := by omega
  have hr : (e (Fin.rev l)).val+j.val = i.val+j.val-l.val := by
    change (Fin.rev l).val+j.val = _
    rw [Fin.val_rev]
    omega
  simp only [trimRev,dite_eq_left ll,Fin.eta,if_pos (And.intro h₀ h₁),v,b,
    hankelCoeff,Matrix.of_apply,Fin.revPerm_apply,hr]
  rfl

/-- Truncating the row polynomial and the Hankel coefficients retains
exactly every product entry used by the lower-triangular residual test. -/
theorem dyadicTrimProduct_getD (d : PointWitnessArithmeticData) {b V : ℕ}
    (hhalf : d.rowBound*V < 2^b)
    (hrow : ∀ i : Fin d.dimension, (∑ j : Fin d.dimension, |d.c i j|) ≤ (d.rowBound:ℤ))
    (hV : ∀ j < 2*d.dimension-1, |d.hankelCoeff j| ≤ (V:ℤ))
    (i j : Fin d.dimension) (hj : j ≤ i) :
    (d.dyadicTrimProduct b i)[j.val]?.getD 0 = d.f i j := by
  have jl : j.val ≤ i.val := hj
  have hi := i.isLt
  have hV' (l : ℕ) (hl : l < 2*i.val+1) : |d.hankelCoeff l| ≤ (V:ℤ) := hV l (by omega)
  have hc (l : ℕ) :
      |(radixPolynomial (i.val+1) (d.trimRev i) *
        radixPolynomial (2*i.val+1) d.hankelCoeff).coeff l| ≤ (d.rowBound:ℤ)*(V:ℤ) :=
    abs_radixPolynomial_mul_coeff_le _ _ _ _ _ (by positivity)
      (le_trans (sum_trim_rev_abs d i) (hrow i)) hV'
  have Hhalf : (d.rowBound:ℤ)*(V:ℤ) < ((2^b:ℕ):ℤ) := by exact_mod_cast hhalf
  unfold dyadicTrimProduct
  rw [signedRadixDecodeDyadicSuffix_getD _ _ _ _ (by omega : j.val < i.val+1)]
  simp only [signedRadixPackDyadic_eq]
  rw [signedRadixRead_mul_packed (by positivity : 0 < (2:ℕ)^b)
    (by omega : 0 < i.val+1) (by omega : 0 < 2*i.val+1) _ _ _ (by omega)]
  · exact coeff_trim d i j hj
  · intro l hl
    have H := abs_lt.mp ((hc l).trans_lt Hhalf)
    exact ⟨H.1.le,H.2⟩

#print axioms dyadicTrimProduct_getD

end Nuttall.PointWitnessArithmeticData
