import Nuttall.ShiftCoreNorm
import Nuttall.ShiftSymmetricParity
import Nuttall.ShiftParityLayerWeights

namespace Nuttall

open scoped BigOperators Matrix.Norms.L2Operator

/-- A parity class, labeled from the final index rather than from the first. -/
noncomputable def shiftLayerParity (M k p : ℕ) (d : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    if (k-1-i.val)%2 = p ∧ (k-1-j.val)%2 = p
    then shiftCore M k d i j * (-1:ℝ)^j.val else 0

/-- Frobenius estimate retaining the different envelopes of the first
`m` layers, as in §4.4. The contraction bound may be used for all
remaining layers. -/
theorem norm_shiftLayerParity_le {M k p m : ℕ} {d : ℝ}
    (hd : 0 < d) (hd₁ : d < 1) (hk : 2*(k-1) ≤ M)
    (F : ℕ → ℝ) (hF : ∀ a, 0 ≤ F a) (htail : ∀ a, m ≤ a → F a ≤ 1)
    (hentry : ∀ (i j : Fin k) (a : ℕ),
      (M:ℝ)/2-i.val ≤ ((M-2*(k-1):ℕ):ℝ)/2+p+2*a →
      (M:ℝ)/2-j.val ≤ ((M-2*(k-1):ℕ):ℝ)/2+p+2*a →
      |shiftReflectionPower M k d i j| ≤ F a) :
    let s := shiftScale d
    let x := s^4
    ‖shiftLayerParity M k p d‖ ≤ s^(M-2*(k-1)+2*p) *
      Real.sqrt ((∑ a ∈ Finset.range m,
        x^a * (2 * (∑ j ∈ Finset.range a, x^j) + x^a) * (F a)^2) +
        2*x^m/(1-x)^2) := by
  let s := shiftScale d
  let S := Finset.univ.filter (fun i : Fin k => (k-1-i.val)%2 = p)
  let e (i : Fin k) := (k-1-i.val)/2
  have hs : 0 ≤ s := (shiftScale_pos hd.le hd₁).le
  have hs₁ : s < 1 := by
    change Real.sqrt ((1-d)/(1+d)) < 1
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr
    rw [one_pow]
    exact (div_lt_one (by linarith)).2 (by linarith)
  have he (i : Fin k) (hi : i ∈ S) : k-1-i.val = p+2*e i := by
    have H := (Finset.mem_filter.mp hi).2
    dsimp [e]
    omega
  have hcenter (i : Fin k) (hi : i ∈ S) (a : ℕ) (ha : e i ≤ a) :
      (M:ℝ)/2-i.val ≤ ((M-2*(k-1):ℕ):ℝ)/2+p+2*a := by
    have H : 2*i.val ≤ M := by have := i.isLt; omega
    have H' : M-2*i.val ≤ M-2*(k-1)+2*p+4*a := by
      have := he i hi
      have := i.isLt
      omega
    have HR : ((M-2*i.val:ℕ):ℝ) ≤ ((M-2*(k-1)+2*p+4*a:ℕ):ℝ) := by
      exact_mod_cast H'
    push_cast [Nat.cast_sub H, Nat.cast_sub hk, Nat.cast_add, Nat.cast_mul] at HR
    rw [Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [HR]
  have hinj : Set.InjOn e S := by
    intro i hi j hj h
    have Hi := he i hi
    have Hj := he j hj
    have hi' := i.isLt
    have hj' := j.isLt
    apply Fin.ext
    omega
  have hrange : S.image e ⊆ Finset.range k := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    apply Finset.mem_range.mpr
    have := i.isLt
    dsimp [e]
    omega
  have hzero (i j : Fin k) (h : i ∉ S ∨ j ∉ S) : shiftLayerParity M k p d i j = 0 := by
    rcases h with hi | hj
    · have h' : (k-1-i.val)%2 ≠ p := by simpa [S] using hi
      simp [shiftLayerParity, h']
    · have h' : (k-1-j.val)%2 ≠ p := by simpa [S] using hj
      simp [shiftLayerParity, h']
  change ‖shiftLayerParity M k p d‖ ≤ _
  apply norm_le_of_geom_max_layers_on (n := k) _ S e hinj hrange hzero
    (pow_nonneg hs 4) (by simpa using pow_lt_pow_left₀ hs₁ hs (show (4:ℕ) ≠ 0 by decide))
    (pow_nonneg hs _) (fun a => (F a)^2) (fun a => sq_nonneg _) (fun a ha => by
      simpa using pow_le_pow_left₀ (hF a) (htail a ha) 2)
  intro i hi j hj
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  have hpow : M-(i.val+j.val) = (M-2*(k-1)+2*p)+2*e i+2*e j := by
    have := he i hi
    have := he j hj
    have := i.isLt
    have := j.isLt
    omega
  simp only [shiftLayerParity, Matrix.of_apply, hi', hj', and_self, ite_true]
  rw [← sq_abs, abs_mul, abs_neg_one_pow, mul_one, shiftCore_eq_scaled_reflectionPower hd.le hd₁ hk,
    abs_mul, abs_of_nonneg (pow_nonneg hs _)]
  have hE := hentry i j (max (e i) (e j))
    (hcenter i hi _ (le_max_left _ _)) (hcenter j hj _ (le_max_right _ _))
  calc
    _ ≤ (s^(M-(i.val+j.val))*F (max (e i) (e j)))^2 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hE (pow_nonneg hs _)) 2
    _ = _ := by
      rw [hpow, pow_add, pow_add]
      have h4 (a : ℕ) : (s^(2*a))^2 = (s^4)^a := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        omega
      simp only [mul_pow, h4]
      ring

/-- The two reverse-distance parity blocks jointly control the full
symmetric part of the signed coefficient matrix. -/
theorem norm_signedShiftCore_le_of_layerParity {M k : ℕ} {d B : ℝ} (hB : 0 ≤ B)
    (h : ∀ p : ℕ, p ≤ 1 → ‖shiftLayerParity M k p d‖ ≤ B) :
    ‖realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k)‖ ≤ B := by
  let c (i : Fin k) : Bool := decide ((k-1-i.val)%2 = 0)
  have hc (i : Fin k) (b : Bool) : c i = b ↔ (k-1-i.val)%2 = if b then 0 else 1 := by
    cases b <;> simp [c] <;> omega
  have hsame (i j : Fin k) : (Even i.val ↔ Even j.val) ↔
      (k-1-i.val)%2 = (k-1-j.val)%2 := by
    have := i.isLt
    have := j.isLt
    simp only [Nat.even_iff]
    omega
  let A := realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k)
  change ‖A‖ ≤ B
  apply norm_le_of_matrixColor_bounds c hB
  · intro i j hij
    change realMatrixSymmetricPart (shiftCore M k d * shiftSignMatrix k) i j = 0
    rw [realMatrixSymmetricPart_shiftCore_parity]
    apply ite_eq_right
    intro he
    have H := (hsame i j).mp he
    apply hij
    simp only [c, H]
  · intro b
    have hb : (if b then 0 else (1:ℕ)) ≤ 1 := by cases b <;> decide
    have hkeep : keepMatrixColor c b A = shiftLayerParity M k (if b then 0 else 1) d := by
      ext i j
      simp only [keepMatrixColor, shiftLayerParity, Matrix.of_apply, hc]
      by_cases hp : (k-1-i.val)%2 = (if b then 0 else 1) ∧
          (k-1-j.val)%2 = (if b then 0 else 1)
      · have ho : Even i.val ↔ Even j.val := (hsame i j).2 (hp.1.trans hp.2.symm)
        simp only [ite_eq_left hp, A, realMatrixSymmetricPart_shiftCore_parity, ite_eq_left ho]
      · simp only [ite_eq_right hp]
    rw [hkeep]
    exact h _ hb

#print axioms norm_shiftLayerParity_le
#print axioms norm_signedShiftCore_le_of_layerParity

end Nuttall
