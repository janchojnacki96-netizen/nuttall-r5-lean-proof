import Nuttall.PointWitnessArithmeticData
import Nuttall.SignedRadixCoefficientBounds
import Nuttall.SignedRadixDecodeArray
import Mathlib.Data.Fin.Rev

namespace Nuttall.PointWitnessArithmeticData

open scoped BigOperators

private def flipRow (d : PointWitnessArithmeticData) (i : Fin d.dimension) (j : ℕ) : ℤ :=
  if h : j<d.dimension then d.c i (Fin.rev ⟨j,h⟩) else 0

def hankelCoeff (d : PointWitnessArithmeticData) (j : ℕ) : ℤ :=
  d.coefficients[j]?.getD 0

private theorem abs_flipRow_sum (d : PointWitnessArithmeticData) (i : Fin d.dimension) :
    (∑ j ∈ Finset.range d.dimension, |d.flipRow i j|) = ∑ j : Fin d.dimension, |d.c i j| := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [flipRow,Fin.isLt,dite_eq_left,Fin.eta]
  exact Equiv.sum_comp Fin.revPerm (fun j => |d.c i j|)

private theorem flip_convolution_eq_f (d : PointWitnessArithmeticData) (i j : Fin d.dimension) :
    (radixPolynomial d.dimension (d.flipRow i) *
      radixPolynomial (2*d.dimension-1) d.hankelCoeff).coeff (d.dimension-1+j.val) = d.f i j := by
  let k := d.dimension-1+j.val
  rw [radixPolynomial_mul_coeff,← Fin.sum_univ_eq_sum_range]
  rw [f,Matrix.mul_apply,← Equiv.sum_comp Fin.revPerm
    (fun l : Fin d.dimension => d.c i l*d.b l j)]
  apply Finset.sum_congr rfl
  intro l hl
  have h₀ : l.val ≤ k := by have := l.isLt; omega
  have hh : k-l.val = (Fin.rev l).val+j.val := by rw [Fin.val_rev]; have := l.isLt; omega
  have h₁ : k-l.val < 2*d.dimension-1 := by
    rw [hh]
    have := (Fin.rev l).isLt
    have := j.isLt
    omega
  change d.flipRow i l.val * (if l.val ≤ k ∧ k-l.val < 2*d.dimension-1 then
    d.hankelCoeff (k-l.val) else 0) = d.c i (Fin.rev l)*d.b (Fin.rev l) j
  rw [if_pos (And.intro h₀ h₁)]
  simp only [flipRow,Fin.isLt,dite_eq_left,Fin.eta,hh,
    hankelCoeff,b,Matrix.of_apply]

/-- Precompute the second factor once and decode each signed convolution in
one traversal. Only a small lower triangle of its entries is later used. -/
def packedRows (d : PointWitnessArithmeticData) (half : ℕ) :
    Array (Array ℤ) :=
  let b := 2*(half:ℤ)
  let v := signedRadixPack b (2*d.dimension-1) d.hankelCoeff
  Array.ofFn fun i : Fin d.dimension =>
    signedRadixDecodeArray half (3*d.dimension-2)
      (signedRadixPack b d.dimension (d.flipRow i) * v)

def packedEntry (d : PointWitnessArithmeticData) (rows : Array (Array ℤ))
    (i j : Fin d.dimension) : ℤ :=
  ((rows[i.val]?.getD #[])[d.dimension-1+j.val]?).getD 0

theorem packedRows_entry_eq (d : PointWitnessArithmeticData) {half V : ℕ}
    (hhalf : d.rowBound*V < half)
    (hrow : ∀ i : Fin d.dimension, ∑ j : Fin d.dimension, |d.c i j| ≤ (d.rowBound:ℤ))
    (hV : ∀ j<2*d.dimension-1, |d.hankelCoeff j| ≤ (V:ℤ))
    (i j : Fin d.dimension) : d.packedEntry (d.packedRows half) i j = d.f i j := by
  have hn : 0<d.dimension := by have := i.isLt; omega
  have hm : 0<2*d.dimension-1 := by omega
  have hk : d.dimension-1+j.val<3*d.dimension-2 := by have := j.isLt; omega
  have hlen : 3*d.dimension-2=d.dimension+(2*d.dimension-1)-1 := by omega
  have hpos : 0<half := by omega
  have hhalf' : (d.rowBound:ℤ)*(V:ℤ)<(half:ℤ) := by exact_mod_cast hhalf
  have hc (k : ℕ) :
      |(radixPolynomial d.dimension (d.flipRow i) *
        radixPolynomial (2*d.dimension-1) d.hankelCoeff).coeff k| ≤
        (d.rowBound:ℤ)*(V:ℤ) :=
    abs_radixPolynomial_mul_coeff_le _ _ _ _ _ (by positivity)
      ((d.abs_flipRow_sum i).trans_le (hrow i)) hV
  simp only [packedEntry,packedRows,Array.getElem?_ofFn,dite_eq_left i.isLt,Option.getD_some]
  rw [signedRadixDecodeArray_getD _ _ _ hk]
  rw [signedRadixRead_mul_packed hpos hn hm _ _ _ (by omega)]
  · exact d.flip_convolution_eq_f i j
  · intro l hl
    have h := abs_lt.mp ((hc l).trans_lt hhalf')
    exact ⟨h.1.le,h.2⟩

#print axioms packedRows_entry_eq

end Nuttall.PointWitnessArithmeticData
