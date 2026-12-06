import Nuttall.FourierRadixTwoExact
import Nuttall.FourierRoundedTwiddles

namespace Nuttall

open scoped BigOperators

def FourierGridPair.add (a b : FourierGridPair) : FourierGridPair :=
  ⟨a.re+b.re,a.im+b.im⟩

def FourierGridPair.sub (a b : FourierGridPair) : FourierGridPair :=
  ⟨a.re-b.re,a.im-b.im⟩

private theorem FourierGridPair.decode_add (d : ℤ) (a b : FourierGridPair) :
    (a.add b).decode d = a.decode d+b.decode d := by
  apply Complex.ext <;> simp [FourierGridPair.add,FourierGridPair.decode,add_div]

private theorem FourierGridPair.decode_sub (d : ℤ) (a b : FourierGridPair) :
    (a.sub b).decode d = a.decode d-b.decode d := by
  apply Complex.ext <;> simp [FourierGridPair.sub,FourierGridPair.decode,sub_div]

/-- Divide-and-conquer specification of the signed integer radix-two
transform. This module does not identify it with an imperative in-place
bit reversal program; that array permutation is a separate step. -/
def roundedRadixDFT (d : ℤ) (root : ℕ → FourierGridPair) :
    ℕ → (ℕ → FourierGridPair) → ℕ → FourierGridPair
  | 0, a, _ => a 0
  | h+1, a, j =>
    let n := 2^h
    let j₀ := j % n
    let x := roundedRadixDFT d root h (fun k => a (2*k)) j₀
    let y := roundedRadixDFT d root h (fun k => a (2*k+1)) j₀
    let v := (FourierGridPair.powers d (root (h+1)) j₀).roundedProduct d y
    if j < n then x.add v else x.sub v

private theorem norm_witnessDFTRoot (n : ℕ) : ‖witnessDFTRoot n‖ = 1 := by
  unfold witnessDFTRoot
  rw [Complex.norm_exp]
  by_cases hn : n=0
  · simp [hn]
  · have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    have H : 2*(Real.pi:ℂ)*Complex.I/(n:ℂ) =
        (((2*Real.pi/(n:ℝ)):ℝ):ℂ)*Complex.I := by push_cast; field_simp [hnc]
    rw [H]
    simp [Complex.mul_re]

private theorem norm_radixDFT_le_length {n : ℕ} {w : ℂ}
    (hw : ‖w‖ = 1) (a : ℕ → ℂ) (ha : ∀ k<n, ‖a k‖ ≤ 1) (j : ℕ) :
    ‖radixDFT n w a j‖ ≤ (n:ℝ) := by
  unfold radixDFT
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range n, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      simpa only [norm_mul,norm_pow,hw,one_pow,mul_one] using ha k (Finset.mem_range.mp hk)
    _ = _ := by simp

/-- Uniform stage error for recursive integer FFTs of every length up
to 2^H. All bounds are local to the stated fixed-grid arithmetic. -/
theorem norm_roundedRadixDFT_le {d : ℤ} (hd : 0 < d) {H : ℕ}
    (roots : ℕ → FourierGridPair)
    (hroot : ∀ h ≤ H, ‖(roots h).decode d-witnessDFTRoot (2^h)‖ ≤ 2/(d:ℝ))
    (hsmall : ((2^H:ℕ):ℝ)* (2/(d:ℝ)) ≤ 1/2)
    (E : ℕ → ℝ)
    (hstep : ∀ h < H,
      (2+8*((2^H:ℕ):ℝ)/(d:ℝ))*E h +
        (8*((2^H:ℕ):ℝ)/(d:ℝ))*((2^H:ℕ):ℝ)+2/(d:ℝ) ≤ E (h+1))
    (h : ℕ) (hh : h ≤ H) (a : ℕ → FourierGridPair) (f : ℕ → ℂ)
    (hf : ∀ k<2^h, ‖f k‖ ≤ 1)
    (ha : ∀ k<2^h, ‖(a k).decode d-f k‖ ≤ E 0)
    (j : ℕ) (hj : j < 2^h) :
    ‖(roundedRadixDFT d roots h a j).decode d -
      radixDFT (2^h) (witnessDFTRoot (2^h)) f j‖ ≤ E h := by
  induction h generalizing a f j with
  | zero =>
    have hj₀ : j=0 := by simpa using hj
    simpa [roundedRadixDFT,radixDFT,hj₀] using ha 0 (by simp)
  | succ h ih =>
    let n := 2^h
    let N := 2^H
    let η := 8*(N:ℝ)/(d:ℝ)
    have hlen : 2^(h+1) = 2*n := by dsimp [n]; rw [pow_succ,mul_comm]
    have hn : 0 < n := by dsimp [n]; positivity
    have hNn : n ≤ N := by
      dsimp [n,N]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hbound : (n:ℝ) ≤ (N:ℝ) := by exact_mod_cast hNn
    let w := witnessDFTRoot (2*n)
    have hw : w^2 = witnessDFTRoot n := witnessDFTRoot_double_sq hn.ne'
    have hwₙ : w^n = -1 := witnessDFTRoot_half_pow hn.ne'
    let j₀ := j % n
    have hj₀ : j₀ < n := Nat.mod_lt _ hn
    let a₀ k := a (2*k)
    let a₁ k := a (2*k+1)
    let f₀ k := f (2*k)
    let f₁ k := f (2*k+1)
    have hf₀ (k : ℕ) (hk : k<n) : ‖f₀ k‖ ≤ 1 := hf _ (by rw [hlen]; omega)
    have hf₁ (k : ℕ) (hk : k<n) : ‖f₁ k‖ ≤ 1 := hf _ (by rw [hlen]; omega)
    have ha₀ (k : ℕ) (hk : k<n) : ‖(a₀ k).decode d-f₀ k‖ ≤ E 0 :=
      ha _ (by rw [hlen]; omega)
    have ha₁ (k : ℕ) (hk : k<n) : ‖(a₁ k).decode d-f₁ k‖ ≤ E 0 :=
      ha _ (by rw [hlen]; omega)
    let x := roundedRadixDFT d roots h a₀ j₀
    let y := roundedRadixDFT d roots h a₁ j₀
    let u := radixDFT n (w^2) f₀ j₀
    let v := radixDFT n (w^2) f₁ j₀
    have hx : ‖x.decode d-u‖ ≤ E h := by
      simpa only [x,u,hw,n] using ih (by omega) a₀ f₀ hf₀ ha₀ j₀ hj₀
    have hy : ‖y.decode d-v‖ ≤ E h := by
      simpa only [y,v,hw,n] using ih (by omega) a₁ f₁ hf₁ ha₁ j₀ hj₀
    have hM : ‖v‖ ≤ (N:ℝ) :=
      (norm_radixDFT_le_length (by rw [hw]; exact norm_witnessDFTRoot n) _ hf₁ _).trans hbound
    have hW : ‖w^j₀‖ ≤ 1 := by rw [norm_pow, show ‖w‖ = 1 from norm_witnessDFTRoot _,one_pow]
    let t := FourierGridPair.powers d (roots (h+1)) j₀
    have hT : ‖t.decode d-w^j₀‖ ≤ η := by
      have hR : ‖(roots (h+1)).decode d-w‖ ≤ 2/(d:ℝ) := by
        simpa [w,← hlen] using hroot (h+1) hh
      exact norm_rounded_twiddle_powers hd (norm_witnessDFTRoot _) _ hR hsmall
        (hj₀.le.trans hNn)
    have hE : (2+η)*E h+η*(N:ℝ)+2/(d:ℝ) ≤ E (h+1) := hstep h (by omega)
    have hj' : j<2*n := hlen ▸ hj
    by_cases hjn : j < n
    · have hJ : j₀ = j := Nat.mod_eq_of_lt hjn
      have hex : radixDFT (2*n) w f j = u+w^j₀*v := by
        rw [radixDFT_double]
        simp only [u,v,f₀,f₁,hJ]
      rw [hlen,hex]
      change ‖((if j<n then x.add (t.roundedProduct d y) else x.sub (t.roundedProduct d y)).decode d) -
        (u+w^j₀*v)‖ ≤ E (h+1)
      rw [if_pos hjn,FourierGridPair.decode_add]
      exact (norm_roundedButterfly_add_error hd x y t hx hy hM hW hT).trans hE
    · have hJ : j=j₀+n := by
        dsimp [j₀]
        rw [Nat.mod_eq_sub_mod (by omega : n ≤ j),Nat.mod_eq_of_lt (by omega : j-n<n)]
        omega
      have hex : radixDFT (2*n) w f j = u-w^j₀*v := by
        conv_lhs => rw [hJ]
        exact radixDFT_double_upper n w f j₀ hwₙ
      rw [hlen,hex]
      change ‖((if j<n then x.add (t.roundedProduct d y) else x.sub (t.roundedProduct d y)).decode d) -
        (u-w^j₀*v)‖ ≤ E (h+1)
      rw [if_neg hjn,FourierGridPair.decode_sub]
      exact (norm_roundedButterfly_sub_error hd x y t hx hy hM hW hT).trans hE

#print axioms norm_roundedRadixDFT_le

end Nuttall
