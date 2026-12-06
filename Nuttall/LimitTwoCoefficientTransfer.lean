import Nuttall.LimitTwoThetaGeronimus

/-! Finite coefficient transfer for (7.4). The analytic comparison and
the normalized first-column estimates are inputs, not consequences. -/
namespace Nuttall.LimitTwo

/-- Opposite signs of the constant terms keep normalization of the
difference from amplifying the common envelope. -/
theorem normalized_columnDifference_abs_le {q : ℕ} (hq : 0 < q)
    (c : Fin q → ℝ) (C : Fin (q+1) → ℝ) (F : ℕ → ℝ)
    (hab : |columnDifference c C 0| = |C 0| + |c ⟨0,hq⟩|)
    (hd : columnDifference c C 0 ≠ 0)
    (hc : ∀ j, |c j| ≤ |c ⟨0,hq⟩| * F j.val)
    (hC : ∀ j, |C j| ≤ |C 0| * F j.val) (hF : ∀ j, 0 ≤ F j)
    (j : Fin (q+1)) :
    |columnDifference c C j / columnDifference c C 0| ≤ F j.val := by
  have hh : |appendZero c j| ≤ |c ⟨0,hq⟩| * F j.val := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [appendZero] using mul_nonneg (abs_nonneg (c ⟨0,hq⟩)) (hF q)
    · simpa [appendZero] using hc i
  rw [abs_div, div_le_iff₀ (abs_pos.mpr hd)]
  calc
    |columnDifference c C j| ≤ |C j| + |appendZero c j| := abs_sub _ _
    _ ≤ |C 0| * F j.val + |c ⟨0,hq⟩| * F j.val := add_le_add (hC j) hh
    _ = _ := by rw [hab]; ring

/-- The first coefficient in (7.2) bounds the single scalar times the
constant of the first column. No sign hypothesis on d₁ is needed. -/
theorem modelScalar_mul_columnZero_le {q : ℕ} (hq : 0 < q)
    (h : ℕ → ℝ) (c : Fin q → ℝ) (C : Fin (q+1) → ℝ) (x : ℝ)
    (hx : 0 ≤ x)
    (hγ : (momentPair h 0 (columnDifference c C) / columnDifference c C 0) *
      c ⟨0,hq⟩ ≤ 0)
    (hcoeff : -x = geronimusCorrection h c C (⟨0,hq⟩ : Fin q).succ) :
    |momentPair h 0 (columnDifference c C) / columnDifference c C 0| *
      |c ⟨0,hq⟩| ≤
      |columnDifference c C (⟨0,hq⟩ : Fin q).succ / columnDifference c C 0| := by
  rw [← abs_mul, abs_of_nonpos hγ]
  simp only [geronimusCorrection, shift, Fin.cases_succ] at hcoeff
  linarith [neg_abs_le (columnDifference c C (⟨0,hq⟩ : Fin q).succ /
    columnDifference c C 0)]

private theorem nat_le_two_pow (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hn : 0 < (2:ℕ)^n := pow_pos (by decide) _
    omega

/-- Assuming the normalized column bounds and the scalar comparison,
the true border coefficient has the factorial envelope in (7.4).
A factor of two in the scale absorbs the loss of one factorial. -/
theorem borderVector_factorial_bound (h : ℕ → ℝ) {q : ℕ} (hq : 0 < q)
    (A K M : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (c : Fin q → ℝ) (C : Fin (q+1) → ℝ)
    (hQ : borderPolynomialCoeffs h q = geronimusCorrection h c C)
    (hab : |columnDifference c C 0| = |C 0| + |c ⟨0,hq⟩|)
    (hd : columnDifference c C 0 ≠ 0)
    (hc : ∀ j, |c j| ≤ |c ⟨0,hq⟩| * (A * K^j.val / (j.val.factorial : ℝ)))
    (hC : ∀ j, |C j| ≤ |C 0| * (A * K^j.val / (j.val.factorial : ℝ)))
    (hγ : |momentPair h 0 (columnDifference c C) / columnDifference c C 0| *
      |c ⟨0,hq⟩| ≤ M*A*K) (i : Fin q) :
    |borderVector h q i| ≤ A*(1+M*A) * (2*K)^(i.val+1) / ((i.val+1).factorial : ℝ) := by
  let d := columnDifference c C
  let γ := momentPair h 0 d / d 0
  let F (j : ℕ) : ℝ := A * K^j / (j.factorial : ℝ)
  have hF (j : ℕ) : 0 ≤ F j := by dsimp [F]; positivity
  have hD := normalized_columnDifference_abs_le hq c C F hab hd hc hC hF i.succ
  change |d i.succ / d 0| ≤ F (i.val+1) at hD
  have E := congrFun hQ i.succ
  change -borderVector h q i = d i.succ / d 0 - γ * c i at E
  have hG : |γ * c i| ≤ M*A*K * F i.val := by
    rw [abs_mul]
    calc
      _ ≤ |γ| * (|c ⟨0,hq⟩| * F i.val) := mul_le_mul_of_nonneg_left (hc i) (abs_nonneg _)
      _ = (|γ| * |c ⟨0,hq⟩|) * F i.val := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hγ (hF _)
  have hnum : (i.val+1 : ℝ) ≤ 2^(i.val+1) := by exact_mod_cast nat_le_two_pow (i.val+1)
  have hpow : (0 : ℝ) ≤ K^(i.val+1) / ((i.val+1).factorial : ℝ) := by positivity
  have hp : (1:ℝ) ≤ 2^(i.val+1) := by
    have hn : (1:ℝ) ≤ (i.val+1 : ℝ) := by
      linarith [show (0:ℝ) ≤ (i.val:ℝ) by positivity]
    exact hn.trans hnum
  have hprod : 1 + M*A*(i.val+1) ≤ (1+M*A) * 2^(i.val+1) := by
    dsimp at *
    calc
      _ ≤ 2^(i.val+1) + M*A*2^(i.val+1) :=
        add_le_add hp (mul_le_mul_of_nonneg_left hnum (mul_nonneg hM hA))
      _ = _ := by ring
  calc
    |borderVector h q i| = |d i.succ / d 0 - γ * c i| := by rw [← E, abs_neg]
    _ ≤ |d i.succ / d 0| + |γ * c i| := abs_sub _ _
    _ ≤ F (i.val+1) + M*A*K * F i.val := add_le_add hD hG
    _ = A * (1+M*A*(i.val+1)) * (K^(i.val+1) / ((i.val+1).factorial : ℝ)) := by
      dsimp [F]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      have hfac : (i.val.factorial : ℝ) ≠ 0 := by positivity
      have hi : (i.val+1 : ℝ) ≠ 0 := by positivity
      field_simp
    _ ≤ A * ((1+M*A)*2^(i.val+1)) * (K^(i.val+1) / ((i.val+1).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hA) hpow
    _ = _ := by rw [mul_pow]; ring

/-- The conditional envelope specialized to the actual theta correction.
Only the two normalized inverse-column estimates and the one scalar
estimate remain as quantitative inputs. -/
theorem thetaBorderVector_factorial_bound_of_rr {p r : ℕ}
    (hRR : reverseSignRegular (psi (2*(p+1))) r) (hr : p+1+1 < r)
    {t : ℝ} (ht : 0 < t) (A K M : ℝ) (hA : 0 ≤ A) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    let q := p+1
    let h := thetaMoment t
    let c := firstInverseColumn h q
    let C := firstInverseColumn h (q+1)
    let d := columnDifference c C
    (∀ j, |c j| ≤ |c 0| * (A * K^j.val / (j.val.factorial : ℝ))) →
    (∀ j, |C j| ≤ |C 0| * (A * K^j.val / (j.val.factorial : ℝ))) →
    |momentPair h 0 d / d 0| * |c 0| ≤ M*A*K →
    ∀ i : Fin q, |borderVector h q i| ≤
      A*(1+M*A) * (2*K)^(i.val+1) / ((i.val+1).factorial : ℝ) := by
  dsimp only
  intro hc hC hγ i
  obtain ⟨hQ, hab, hd, _⟩ := thetaGeronimus_of_reverseSignRegular hRR hr ht
  exact borderVector_factorial_bound _ (by omega) A K M hA hK hM _ _
    hQ hab hd hc hC hγ i

#print axioms thetaBorderVector_factorial_bound_of_rr
#print axioms normalized_columnDifference_abs_le
#print axioms modelScalar_mul_columnZero_le
#print axioms borderVector_factorial_bound
end Nuttall.LimitTwo
