import Nuttall.WitnessNativeOriginMeshError

namespace Nuttall

open scoped BigOperators

/-- Convert a common local bound into a single executable mesh radius. -/
theorem witnessNativeOriginVector_uniform_error {D den : ℤ} {N count s : ℕ}
    (mass weight : Array ℤ) (hs : s<count) (G : ℕ → ℝ) (ε : ℝ)
    (h : ∀ j ∈ Finset.range (N/2),
      |(witnessNativeOriginNode D den (mass[j]?.getD 0) (weight[j]?.getD 0) j s:ℝ) /
          (D:ℝ) - G j| ≤ ε) :
    |(((witnessNativeOriginVector D den N count mass weight)[s]?.getD 0:ℤ):ℝ) /
        (D:ℝ) - ∑ j ∈ Finset.range (N/2), G j| ≤
      ((N/2:ℕ):ℝ)*ε := by
  simpa using witnessNativeOriginVector_error mass weight hs G (fun _ => ε) h

/-- Isolate the calculation of the local relative error budget from the
exact seed and factorial propagation proof. -/
theorem witnessNativeOriginNode_uniform_error {D den mass weight : ℤ} {j : ℕ}
    (hD : 0 < D) (hden : 0 < den) (hj : j ≠ 0)
    {M W eM eW A B C Y : ℝ} (hm : |(mass:ℝ)/(D:ℝ)-M| ≤ eM)
    (hw : |(weight:ℝ)/(D:ℝ)-W| ≤ eW)
    (hM : |(mass:ℝ)/(D:ℝ)| ≤ A) (hW : |W| ≤ B)
    (he : eM ≤ C) (hC : 1/(D:ℝ)+B*eM+A*eW ≤ C)
    (hx : (3*(j:ℝ))/(den:ℝ) ≤ Y) (s : ℕ) :
    let x := (3*(j:ℝ))/(den:ℝ)
    |(witnessNativeOriginNode D den mass weight j s:ℝ)/(D:ℝ) -
      (if s%2=0 then M else M*W) * (x^s/(s.factorial:ℝ))| ≤
      C * Real.exp Y := by
  have hm0 : 0 ≤ eM := (abs_nonneg _).trans hm
  have hw0 : 0 ≤ eW := (abs_nonneg _).trans hw
  have H := witnessNativeOriginNode_error hD hden hj hm hw s
  dsimp only at H ⊢
  refine H.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr hx) (Real.exp_nonneg _) (hm0.trans he))
  refine max_le he ?_
  rw [add_assoc] at hC
  exact (add_le_add_right
    (add_le_add (mul_le_mul_of_nonneg_right hW hm0) (mul_le_mul_of_nonneg_right hM hw0)) _).trans hC

#print axioms witnessNativeOriginVector_uniform_error
#print axioms witnessNativeOriginNode_uniform_error

end Nuttall
