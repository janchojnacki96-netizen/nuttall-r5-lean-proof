import Nuttall.DeficitIIMomentNorm

namespace Nuttall.DeficitII
open Polynomial Matrix
open scoped Polynomial BigOperators Matrix

noncomputable section

def cdEvalVec (p : ℕ) (z : ℂ) : Fin p → ℂ :=
  fun i => z^i.val

def cdKernel (ℓ : CDFunctional)
    (p : ℕ) (w z : ℂ) : ℂ :=
  cdEvalVec p w ⬝ᵥ
    ((cdMoment ℓ p)⁻¹ *ᵥ cdEvalVec p z)

def cdKernelPoly (ℓ : CDFunctional)
    (p : ℕ) (z : ℂ) : ℂ[X] :=
  cdPoly ((cdMoment ℓ p)⁻¹ *ᵥ cdEvalVec p z)

theorem cd_poly_eval {p : ℕ}
    (c : Fin p → ℂ) (z : ℂ) :
    (cdPoly c).eval z = ∑ i, c i*z^i.val := by
  simp only [cdPoly, Polynomial.eval_finsetSum,
    Polynomial.eval_C_mul, Polynomial.eval_X_pow]

theorem cd_poly_split_last {n : ℕ}
    (c : Fin (n+1) → ℂ) :
    cdPoly c =
      cdPoly (fun i : Fin n => c i.castSucc) +
        C (c (Fin.last n))*X^n := by
  simp only [cdPoly, Fin.sum_univ_castSucc,
    Fin.val_castSucc, Fin.val_last]

theorem cd_kernel_eval (ℓ : CDFunctional)
    (p : ℕ) (w z : ℂ) :
    (cdKernelPoly ℓ p z).eval w =
      cdKernel ℓ p w z := by
  rw [cdKernelPoly, cd_poly_eval]
  unfold cdKernel dotProduct cdEvalVec
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem cd_reproduce_monomial
    (ℓ : CDFunctional) (p : ℕ)
    (hM : (cdMoment ℓ p).det ≠ 0)
    (z : ℂ) (i : Fin p) :
    ℓ (X^i.val * cdKernelPoly ℓ p z) = z^i.val := by
  rw [cdKernelPoly, cd_moment_poly,
    cd_moment_solve ℓ p hM] <;> rfl

/-- A polynomial of degree < p is determined by its
first p moments. Coefficient support handles zero. -/
theorem cd_zero_of_moments
    (ℓ : CDFunctional) (p : ℕ)
    (hM : (cdMoment ℓ p).det ≠ 0)
    (P : ℂ[X])
    (hcoeff : ∀ k : ℕ, p ≤ k → P.coeff k = 0)
    (hmom : ∀ i : Fin p, ℓ (X^i.val * P) = 0) :
    P = 0 := by
  let c : Fin p → ℂ := fun i => P.coeff i.val
  have hP : P = cdPoly c := by
    apply Polynomial.ext
    intro k
    by_cases hk : k < p
    · exact (cd_poly_coeff_in c ⟨k,hk⟩).symm
    · rw [cd_poly_coeff_ge c (Nat.le_of_not_gt hk),
        hcoeff k (Nat.le_of_not_gt hk)]

  have hc : cdMoment ℓ p *ᵥ c = 0 := by
    funext i
    rw [← cd_moment_poly, ← hP]
    exact hmom i

  have H := congrArg
    (fun v => (cdMoment ℓ p)⁻¹ *ᵥ v) hc
  have hz : c = 0 := by
    simpa only [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr hM),
      Matrix.one_mulVec,
      Matrix.mulVec_zero] using H

  rw [hP,hz]
  simp [cdPoly]

/-- Christoffel–Darboux, with p=n+1.
The identity before division holds on the diagonal too.
Only M_n and M_(n+1) need be invertible. -/
theorem cd_kernel_cross
    (ℓ : CDFunctional) (n : ℕ)
    (h0 : (cdMoment ℓ n).det ≠ 0)
    (h1 : (cdMoment ℓ (n+1)).det ≠ 0)
    (w z : ℂ) :
    cdNorm ℓ n * ((w-z)*cdKernel ℓ (n+1) w z) =
      (cdMonic ℓ (n+1)).eval w *
        (cdMonic ℓ n).eval z -
      (cdMonic ℓ n).eval w *
        (cdMonic ℓ (n+1)).eval z := by
  classical
  let c := (cdMoment ℓ (n+1))⁻¹ *ᵥ
    cdEvalVec (n+1) z
  let R := cdKernelPoly ℓ (n+1) z
  let P := cdMonic ℓ n
  let Q := cdMonic ℓ (n+1)
  let h := cdNorm ℓ n
  let a := c (Fin.last n)
  let b := Q.eval z / h

  have hh : h ≠ 0 := cd_norm_ne_zero ℓ n h0 h1

  have hrep (i : Fin (n+1)) :
      ℓ (X^i.val*R) = z^i.val :=
    cd_reproduce_monomial ℓ (n+1) h1 z i

  have hrepPoly (v : Fin (n+1) → ℂ) :
      ℓ (R*cdPoly v) = (cdPoly v).eval z := by
    rw [cd_pair_poly, cd_poly_eval]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm R, hrep i, mul_comm]

  have hrepLower (v : Fin n → ℂ) :
      ℓ (R*cdPoly v) = (cdPoly v).eval z := by
    rw [cd_pair_poly, cd_poly_eval]
    apply Finset.sum_congr rfl
    intro i _
    have H := hrep i.castSucc
    change ℓ (X^i.val*R) = z^i.val at H
    rw [mul_comm R, H, mul_comm]

  have hrepLast : ℓ (X^n*R) = z^n :=
    hrep (Fin.last n)

  have hPpair : ℓ (P*R) = P.eval z := by
    change ℓ ((X^n-cdPoly (cdLower ℓ n))*R) =
      (X^n-cdPoly (cdLower ℓ n)).eval z
    rw [sub_mul,map_sub,hrepLast,
      mul_comm (cdPoly (cdLower ℓ n)) R,
      hrepLower,Polynomial.eval_sub,
      Polynomial.eval_X_pow]

  have hnorm : ℓ (P*X^n) = h :=
    (cd_norm_eq_last_moment ℓ n h0).symm

  have hsplit : R =
      cdPoly (fun i : Fin n => c i.castSucc) +
        C a*X^n :=
    cd_poly_split_last c

  -- Identify the leading coefficient of R.
  have halead : a*h = P.eval z := by
    calc
      _ = ℓ (P*R) := by
        rw [hsplit,mul_add,map_add]
        have Hz :
            ℓ (P*cdPoly
              (fun i : Fin n => c i.castSucc)) = 0 :=
          cd_orthog_poly ℓ n h0 _
        rw [Hz,zero_add,cd_pair_C,hnorm]
      _ = _ := hPpair

  have ha : a = P.eval z/h :=
    (eq_div_iff hh).2 halead

  have hnext :
      ℓ (X^(n+1)*R) =
        (cdPoly (cdLower ℓ (n+1))).eval z := by
    have H := cd_orthog_poly ℓ (n+1) h1 c
    change ℓ ((X^(n+1)-
      cdPoly (cdLower ℓ (n+1)))*R) = 0 at H
    rw [sub_mul,map_sub,
      mul_comm (cdPoly (cdLower ℓ (n+1))) R,
      hrepPoly] at H
    exact sub_eq_zero.mp H

  let S : ℂ[X] := (X-C z)*R
  let F : ℂ[X] := S-C a*Q+C b*P

  have hS (i : Fin (n+1)) :
      ℓ (X^i.val*S) =
        ℓ (X^(i.val+1)*R) -
          z*ℓ (X^i.val*R) := by
    change ℓ (X^i.val*((X-C z)*R)) = _
    rw [show (X^i.val*((X-C z)*R) : ℂ[X]) =
      X^(i.val+1)*R-X^i.val*(C z*R) by
        rw [pow_succ]
        ring,
      map_sub,cd_pair_C]

  -- Every moment of F up to order n vanishes.
  have hm (i : Fin (n+1)) :
      ℓ (X^i.val*F) = 0 := by
    have hQzero : ℓ (X^i.val*Q) = 0 :=
      cd_monic_orthogonal ℓ (n+1) h1 i

    change ℓ (X^i.val*(S-C a*Q+C b*P)) = 0
    rw [mul_add,mul_sub,map_add,map_sub,
      cd_pair_C,cd_pair_C,hQzero,
      mul_zero,sub_zero,hS,hrep i]

    by_cases hi : i.val < n
    · have H := hrep ⟨i.val+1,by omega⟩
      change ℓ (X^(i.val+1)*R) =
        z^(i.val+1) at H
      have Hlow :=
        cd_monic_orthogonal ℓ n h0 ⟨i.val,hi⟩
      change ℓ (X^i.val*P) = 0 at Hlow
      rw [H,Hlow,pow_succ]
      ring
    · have hi' : i.val=n := by
        have := i.isLt
        omega
      rw [hi',hnext]
      have hn : ℓ (X^n*P) = h := by
        rw [mul_comm]
        exact hnorm
      have hb : b*h=Q.eval z :=
        div_mul_cancel₀ _ hh
      rw [hn,hb]
      change
        (cdPoly (cdLower ℓ (n+1))).eval z -
          z*z^n +
          (X^(n+1)-
            cdPoly (cdLower ℓ (n+1))).eval z = 0
      rw [Polynomial.eval_sub,
        Polynomial.eval_X_pow,pow_succ]
      ring

  -- The leading coefficient cancels exactly,
  -- so F has degree strictly smaller than p=n+1.
  have hc (k : ℕ) (hk : n+1 ≤ k) :
      F.coeff k = 0 := by
    obtain ⟨l,rfl⟩ :=
      Nat.exists_eq_succ_of_ne_zero
        (show k ≠ 0 by omega)

    have hRk : R.coeff (l+1) = 0 :=
      cd_poly_coeff_ge c hk
    have hPk : P.coeff (l+1) = 0 :=
      cd_monic_coeff_above ℓ (by omega)
    have hSk : S.coeff (l+1) =
        R.coeff l - z*R.coeff (l+1) :=
      Polynomial.coeff_X_sub_C_mul

    change (S-C a*Q+C b*P).coeff (l+1) = 0
    rw [Polynomial.coeff_add,
      Polynomial.coeff_sub,
      Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul,hSk,hRk,hPk]

    by_cases hl : l=n
    · subst l
      have hR : R.coeff n = a :=
        cd_poly_coeff_in c (Fin.last n)
      have hQ : Q.coeff (n+1) = 1 :=
        cd_monic_coeff ℓ (n+1)
      rw [hR,hQ]
      ring
    · have hlt : n<l := by omega
      have hR : R.coeff l = 0 :=
        cd_poly_coeff_ge c (by omega)
      have hQ : Q.coeff (l+1) = 0 :=
        cd_monic_coeff_above ℓ (by omega)
      rw [hR,hQ]
      ring

  -- Invertibility forces the residual polynomial to vanish.
  have hF := cd_zero_of_moments ℓ (n+1) h1 F hc hm

  have H := congrArg
    (fun T : ℂ[X] => T.eval w) hF
  change (S-C a*Q+C b*P).eval w =
    (0 : ℂ[X]).eval w at H

  simp only [Polynomial.eval_add,
    Polynomial.eval_sub,Polynomial.eval_C_mul,
    Polynomial.eval_zero,S,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_C] at H

  have hRval :
      R.eval w = cdKernel ℓ (n+1) w z :=
    cd_kernel_eval ℓ (n+1) w z

  rw [hRval,ha] at H
  dsimp only [b] at H

  change h*((w-z)*cdKernel ℓ (n+1) w z) =
    Q.eval w*P.eval z-P.eval w*Q.eval z

  field_simp [hh] at H
  linear_combination H

/-- Literal off-diagonal Christoffel–Darboux quotient. -/
theorem cd_kernel_quotient
    (ℓ : CDFunctional) (n : ℕ)
    (h0 : (cdMoment ℓ n).det ≠ 0)
    (h1 : (cdMoment ℓ (n+1)).det ≠ 0)
    {w z : ℂ} (hwz : w ≠ z) :
    cdKernel ℓ (n+1) w z =
      ((cdMonic ℓ (n+1)).eval w *
        (cdMonic ℓ n).eval z -
       (cdMonic ℓ n).eval w *
        (cdMonic ℓ (n+1)).eval z) /
      (cdNorm ℓ n*(w-z)) := by
  apply (eq_div_iff
    (mul_ne_zero (cd_norm_ne_zero ℓ n h0 h1)
      (sub_ne_zero.mpr hwz))).2
  rw [show cdKernel ℓ (n+1) w z*
      (cdNorm ℓ n*(w-z)) =
    cdNorm ℓ n*((w-z)*cdKernel ℓ (n+1) w z) by ring]
  exact cd_kernel_cross ℓ n h0 h1 w z

/-- Tempo §4: Y₁ = (P_p,-P_(p-1)/h_*)
and denominator z-w. -/
theorem cd_kernel_tempo_column_quotient
    (ℓ : CDFunctional) (n : ℕ)
    (h0 : (cdMoment ℓ n).det ≠ 0)
    (h1 : (cdMoment ℓ (n+1)).det ≠ 0)
    {w z : ℂ} (hwz : w ≠ z) :
    cdKernel ℓ (n+1) w z =
      ((cdMonic ℓ (n+1)).eval w *
        (-(cdMonic ℓ n).eval z/cdNorm ℓ n) -
       (-(cdMonic ℓ n).eval w/cdNorm ℓ n) *
        (cdMonic ℓ (n+1)).eval z)/(z-w) := by
  rw [cd_kernel_quotient ℓ n h0 h1 hwz]
  field_simp [cd_norm_ne_zero ℓ n h0 h1,
    sub_ne_zero.mpr hwz,
    sub_ne_zero.mpr hwz.symm] <;> ring

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.cd_reproduce_monomial
#print axioms Nuttall.DeficitII.cd_zero_of_moments
#print axioms Nuttall.DeficitII.cd_kernel_cross
#print axioms Nuttall.DeficitII.cd_kernel_quotient
#print axioms Nuttall.DeficitII.cd_kernel_tempo_column_quotient
