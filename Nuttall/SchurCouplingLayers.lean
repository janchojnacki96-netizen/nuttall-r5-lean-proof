import Nuttall.ShiftParityGaussian
import Mathlib.Algebra.Ring.GeomSum

namespace Nuttall

open scoped BigOperators

private theorem geom_layer_prefix {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, x^j) ≤ 1/(1-x) := by
  apply (le_div_iff₀ (sub_pos.mpr hx₁)).2
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hx _)

/-- The weighted sum for a single coupling column needs a geometric tail
with one denominator, rather than the squared denominator for a matrix. -/
theorem sum_geom_column_le_prefix {x : ℝ} (hx : 0 ≤ x) (hx₁ : x < 1)
    (f : ℕ → ℝ) (hf : ∀ a, 0 ≤ f a) {m : ℕ} (htail : ∀ a, m ≤ a → f a ≤ 1) (n : ℕ) :
    (∑ a ∈ Finset.range n, x^a*f a) ≤
      (∑ a ∈ Finset.range m, x^a*f a)+x^m/(1-x) := by
  calc
    _ ≤ ∑ a ∈ Finset.range (m+n), x^a*f a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun a _ _ => mul_nonneg (pow_nonneg hx a) (hf a))
    _ = (∑ a ∈ Finset.range m, x^a*f a) +
          ∑ a ∈ Finset.range n, x^(m+a)*f (m+a) := by rw [Finset.sum_range_add]
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      calc
        _ ≤ ∑ a ∈ Finset.range n, x^(m+a) := by
          exact Finset.sum_le_sum fun a _ => by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left (htail (m+a) (by omega)) (pow_nonneg hx _)
        _ = x^m*(∑ a ∈ Finset.range n, x^a) := by simp only [pow_add,Finset.mul_sum]
        _ ≤ _ := by
          simpa only [mul_one_div] using
            mul_le_mul_of_nonneg_left (geom_layer_prefix hx hx₁ n) (pow_nonneg hx m)

/-- The center column after retaining the matching parity and deleting
the center itself, as used in the Schur comparison. -/
noncomputable def shiftCoreSchurColumn (l : ℕ) (d : ℝ) (i : Fin l) : ℝ :=
  if (l-i.val)%2=0 then
    (shiftCore (2*l) (l+1) d * shiftSignMatrix (l+1)) i.castSucc (Fin.last l) else 0

/-- The non-first theta coupling column is bounded by the same Gaussian
table as the parity blocks, but with weight x^a for layer a. -/
theorem sum_sq_shiftCoreSchurColumn_le_gaussianTable {l m : ℕ} {d : ℝ}
    (hd : 0 < d) (hd₁ : d < 1) (hm : 0 < m)
    (F : ℕ → ℝ) (hF : ∀ a, 0 ≤ F a)
    (hcheck : ∀ a, 0 < a → a < m →
      shiftAngularGaussianMean (parityLayerGaussianParameter (2*l) 0 0 a d) ≤ F a) :
    let x := shiftScale d^4
    (∑ i : Fin l, (shiftCoreSchurColumn l d i)^2) ≤
      (∑ a ∈ Finset.range m, if a=0 then 0 else x^a*(F a)^2)+x^m/(1-x) := by
  let s := shiftScale d
  let x := s^4
  let S := Finset.univ.filter (fun i : Fin l => (l-i.val)%2=0)
  let e (i : Fin l) := (l-i.val)/2
  let f (a : ℕ) := if a=0 then 0 else if a < m then (F a)^2 else 1
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₁ : s < 1 := by
    change Real.sqrt ((1-d)/(1+d)) < 1
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr
    rw [one_pow]
    exact (div_lt_one (by linarith)).2 (by linarith)
  have hx : 0 ≤ x := pow_nonneg hs _
  have hx₁ : x < 1 := by
    simpa only [one_pow] using pow_lt_pow_left₀ hs₁ hs (by decide : (4:ℕ) ≠ 0)
  have he (i : Fin l) (hi : i ∈ S) : l-i.val=2*e i := by
    have H := (Finset.mem_filter.mp hi).2
    dsimp [e]
    omega
  have he₀ (i : Fin l) (hi : i ∈ S) : 0 < e i := by
    have := he i hi
    have := i.isLt
    omega
  have hinj : Set.InjOn e S := by
    intro i hi j hj h
    have := he i hi
    have := he j hj
    have := i.isLt
    have := j.isLt
    apply Fin.ext
    omega
  have hrange : S.image e ⊆ Finset.range (l+1) := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    have := i.isLt
    simp only [Finset.mem_range,e]
    omega
  have hf (a : ℕ) : 0 ≤ f a := by
    unfold f
    split_ifs <;> positivity
  have htail (a : ℕ) (ha : m ≤ a) : f a ≤ 1 := by
    simp [f,not_lt.mpr ha,show a≠0 by omega]
  have hentry (i : Fin l) (hi : i ∈ S) :
      (shiftCoreSchurColumn l d i)^2 ≤ x^(e i)*f (e i) := by
    have hlabel := (Finset.mem_filter.mp hi).2
    have hk : 2*((l+1)-1) ≤ 2*l := by omega
    let j := Fin.last l
    have hp : (2*l)-(i.castSucc.val+j.val)=2*e i := by
      simpa [j,Fin.val_castSucc,Fin.val_last,show 2*l-(i.val+l)=l-i.val by omega] using he i hi
    have hri : ((2*l:ℕ):ℝ)/2-i.castSucc.val ≤
        (((2*l)-2*((l+1)-1):ℕ):ℝ)/2+(0:ℕ)+2*e i := by
      have H : ((l-i.val:ℕ):ℝ) = 2*(e i:ℝ) := by exact_mod_cast he i hi
      have hin : i.val ≤ l := i.isLt.le
      simp only [Nat.cast_sub hin,Nat.cast_mul,Nat.cast_ofNat] at H
      simp only [Fin.val_castSucc,show 2*l-2*(l+1-1)=0 by omega,Nat.cast_zero,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [H]
    have hrj : ((2*l:ℕ):ℝ)/2-j.val ≤
        (((2*l)-2*((l+1)-1):ℕ):ℝ)/2+(0:ℕ)+2*e i := by
      simp only [j,Fin.val_last,show 2*l-2*(l+1-1)=0 by omega,Nat.cast_zero,Nat.cast_mul,Nat.cast_ofNat]
      nlinarith only [Nat.cast_nonneg (α:=ℝ) (e i)]
    have H : |shiftReflectionPower (2*l) (l+1) d i.castSucc j|^2 ≤ f (e i) := by
      by_cases h : e i < m
      · have hb := abs_shiftReflectionPower_entry_parityGaussian (p:=0) hd hd₁ hk i.castSucc j hri hrj
        have hE := hcheck (e i) (he₀ i hi) h
        have hh : |shiftReflectionPower (2*l) (l+1) d i.castSucc j| ≤ F (e i) :=
          hb.trans (by simpa only [show 2*l-2*(l+1-1)=0 by omega] using hE)
        simpa [f,h,(he₀ i hi).ne'] using pow_le_pow_left₀ (abs_nonneg _) hh 2
      · have hh := abs_reflectionPower_entry_le_one
          (M:=2*l) (by omega) hd.le hd₁.le i.castSucc j
        simpa [f,h,(he₀ i hi).ne'] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    simp only [shiftCoreSchurColumn,hlabel,ite_true,shiftSignMatrix,Matrix.mul_diagonal]
    rw [shiftCore_eq_scaled_reflectionPower hd.le hd₁ hk]
    change (s^(2*l-(i.castSucc.val+j.val))*shiftReflectionPower (2*l) (l+1) d i.castSucc j*
      (-1:ℝ)^j.val)^2 ≤ (s^4)^(e i)*f (e i)
    have hjSign : ((-1:ℝ)^j.val)^2 = 1 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul]
      norm_num
    rw [mul_pow,mul_pow,hjSign,mul_one,hp]
    rw [show (s^(2*e i))^2 = (s^4)^(e i) by rw [← pow_mul,← pow_mul]; congr 1; omega]
    exact mul_le_mul_of_nonneg_left (by simpa only [sq_abs] using H) (pow_nonneg (pow_nonneg hs _) _)
  have hrestrict :
      (∑ i : Fin l, (shiftCoreSchurColumn l d i)^2) =
        ∑ i ∈ S, (shiftCoreSchurColumn l d i)^2 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    have h : (l-i.val)%2 ≠ 0 := by simpa [S] using hi
    simp [shiftCoreSchurColumn,h]
  rw [hrestrict]
  calc
    _ ≤ ∑ a ∈ Finset.range (l+1), x^a*f a :=
      Finset.sum_le_sum_of_injOn e hinj hrange hentry
        (fun a _ _ => mul_nonneg (pow_nonneg hx _) (hf a))
    _ ≤ (∑ a ∈ Finset.range m, x^a*f a)+x^m/(1-x) :=
      sum_geom_column_le_prefix hx hx₁ f hf htail _
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      by_cases h : a=0 <;> simp [f,h,x,s,Finset.mem_range.mp ha]

#print axioms sum_geom_column_le_prefix
#print axioms sum_sq_shiftCoreSchurColumn_le_gaussianTable

end Nuttall
