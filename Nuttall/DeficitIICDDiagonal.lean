import Nuttall.DeficitIIChristoffelDarboux
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Fin

/-! Tempo.tex §4: the diagonal CD kernel and the exact two-column gauge.
No positivity or new nonvanishing premise is used. -/
namespace Nuttall.DeficitII

open Polynomial Matrix Filter
open scoped Polynomial BigOperators Matrix Topology

noncomputable section

/-- The diagonal of the inverse-moment kernel, with p=n+1. -/
theorem cd_kernel_diagonal (ℓ : CDFunctional) (n : ℕ)
    (h0 : (cdMoment ℓ n).det ≠ 0)
    (h1 : (cdMoment ℓ (n+1)).det ≠ 0) (z : ℂ) :
    cdKernel ℓ (n+1) z z =
      ((cdMonic ℓ (n+1)).derivative.eval z *
        (cdMonic ℓ n).eval z -
       (cdMonic ℓ n).derivative.eval z *
        (cdMonic ℓ (n+1)).eval z) / cdNorm ℓ n := by
  let P := cdMonic ℓ n
  let Q := cdMonic ℓ (n+1)
  let R := cdKernelPoly ℓ (n+1) z
  let h := cdNorm ℓ n

  have heq : (fun w : ℂ => h*((w-z)*R.eval w)) =
      (fun w : ℂ => Q.eval w*P.eval z-P.eval w*Q.eval z) := by
    funext w
    have H := cd_kernel_cross ℓ n h0 h1 w z
    rw [← cd_kernel_eval ℓ (n+1) w z] at H
    exact H

  have hleft : HasDerivAt
      (fun w : ℂ => h*((w-z)*R.eval w))
      (h*R.eval z) z := by
    have H := (((hasDerivAt_id' z).sub_const z).mul
      (R.hasDerivAt z)).const_mul h
    simpa only [
      Pi.mul_apply, sub_self, one_mul, zero_mul, add_zero]
      using H

  have hright : HasDerivAt
      (fun w : ℂ => Q.eval w*P.eval z-P.eval w*Q.eval z)
      (Q.derivative.eval z*P.eval z-
        P.derivative.eval z*Q.eval z) z :=
    ((Q.hasDerivAt z).mul_const (P.eval z)).sub
      ((P.hasDerivAt z).mul_const (Q.eval z))

  rw [heq] at hleft
  have H := hleft.unique hright

  have hK : R.eval z = cdKernel ℓ (n+1) z z :=
    cd_kernel_eval ℓ (n+1) z z

  rw [hK] at H
  apply (eq_div_iff (cd_norm_ne_zero ℓ n h0 h1)).2

  change cdKernel ℓ (n+1) z z*h =
    Q.derivative.eval z*P.eval z-
      P.derivative.eval z*Q.eval z

  rw [mul_comm (cdKernel ℓ (n+1) z z), H]

/-- Determinant of two columns, in their written order. -/
def cdColumnDet (a b : Fin 2 → ℂ) : ℂ :=
  a 0*b 1-a 1*b 0

def cdTempoY (ℓ : CDFunctional) (n : ℕ)
    (z : ℂ) : Fin 2 → ℂ :=
  fun i => if i = 0 then (cdMonic ℓ (n+1)).eval z
    else -(cdMonic ℓ n).eval z / cdNorm ℓ n

def cdTempoYPrime (ℓ : CDFunctional) (n : ℕ)
    (z : ℂ) : Fin 2 → ℂ :=
  fun i => if i = 0 then
    (cdMonic ℓ (n+1)).derivative.eval z
    else -(cdMonic ℓ n).derivative.eval z / cdNorm ℓ n

theorem cd_tempoY_hasDerivAt (ℓ : CDFunctional) (n : ℕ)
    (z : ℂ) (i : Fin 2) :
    HasDerivAt (fun w => cdTempoY ℓ n w i)
      (cdTempoYPrime ℓ n z i) z := by
  by_cases hi : i = 0
  · simpa only [cdTempoY, cdTempoYPrime, if_pos hi] using
      (cdMonic ℓ (n+1)).hasDerivAt z
  · simpa only [cdTempoY, cdTempoYPrime, if_neg hi, neg_one_mul] using
      ((((cdMonic ℓ n).hasDerivAt z).const_mul (-1 : ℂ)).div_const
        (cdNorm ℓ n))

theorem cd_kernel_tempo_diagonal (ℓ : CDFunctional) (n : ℕ)
    (h0 : (cdMoment ℓ n).det ≠ 0)
    (h1 : (cdMoment ℓ (n+1)).det ≠ 0) (z : ℂ) :
    cdKernel ℓ (n+1) z z =
      cdColumnDet (cdTempoY ℓ n z) (cdTempoYPrime ℓ n z) := by
  rw [cd_kernel_diagonal ℓ n h0 h1 z]
  simp [cdColumnDet, cdTempoY, cdTempoYPrime,
    div_eq_mul_inv] <;> ring

theorem cd_kernel_tempo_offdiag (ℓ : CDFunctional) (n : ℕ)
    (h0 : (cdMoment ℓ n).det ≠ 0)
    (h1 : (cdMoment ℓ (n+1)).det ≠ 0)
    {w z : ℂ} (hwz : w ≠ z) :
    cdKernel ℓ (n+1) w z =
      cdColumnDet (cdTempoY ℓ n w) (cdTempoY ℓ n z)/(z-w) := by
  simpa [cdColumnDet, cdTempoY] using
    cd_kernel_tempo_column_quotient ℓ n h0 h1 hwz

/-- The physical column is obtained by a constant matrix and one scalar. -/
def cdGaugeY (ℓ : CDFunctional) (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (s : ℂ → ℂ) (z : ℂ) : Fin 2 → ℂ :=
  fun i => s z*(A *ᵥ cdTempoY ℓ n z) i

theorem cd_gaugeY_hasDerivAt (ℓ : CDFunctional) (n : ℕ)
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    {s : ℂ → ℂ} {s' z : ℂ}
    (hs : HasDerivAt s s' z) (i : Fin 2) :
    HasDerivAt (fun w => cdGaugeY ℓ n A s w i)
      (s'*(A *ᵥ cdTempoY ℓ n z) i +
       s z*(A *ᵥ cdTempoYPrime ℓ n z) i) z := by

  have hA : HasDerivAt
      (fun w => (A *ᵥ cdTempoY ℓ n w) i)
      ((A *ᵥ cdTempoYPrime ℓ n z) i) z := by
    have heq : (fun w => (A *ᵥ cdTempoY ℓ n w) i) =
        (fun w => A i 0 * cdTempoY ℓ n w 0) +
        (fun w => A i 1 * cdTempoY ℓ n w 1) := by
      funext w
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply]
    rw [heq]
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      ((HasDerivAt.const_mul (A i 0) (cd_tempoY_hasDerivAt ℓ n z (0 : Fin 2))).add
        (HasDerivAt.const_mul (A i 1) (cd_tempoY_hasDerivAt ℓ n z (1 : Fin 2))))

  exact hs.mul hA

private theorem cdColumnDet_gauge
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (a b : ℂ) (v u : Fin 2 → ℂ) :
    cdColumnDet
      (fun i => a*(A *ᵥ v) i)
      (fun i => b*(A *ᵥ u) i) =
      a*b*A.det*cdColumnDet v u := by
  simp only [cdColumnDet, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.det_fin_two]
  ring

private theorem cdColumnDet_gauge_derivative
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (s ds : ℂ) (v v' : Fin 2 → ℂ) :
    cdColumnDet (fun i => s*(A *ᵥ v) i)
      (fun i => ds*(A *ᵥ v) i+s*(A *ᵥ v') i) =
      s^2*A.det*cdColumnDet v v' := by
  simp only [cdColumnDet, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- The literal §4 kernel, including the derivative on the diagonal. -/
def cdColumnKernel (U : ℂ → Fin 2 → ℂ) (w z : ℂ) : ℂ := by
  classical
  exact if w = z then
    cdColumnDet (U w) (fun i => deriv (fun v => U v i) w)
  else cdColumnDet (U w) (U z)/(z-w)

/-- Local equality at the nodes is enough, even on the diagonal. -/
theorem cd_columnKernel_congr
    {U V : ℂ → Fin 2 → ℂ} {w z : ℂ}
    (hw : U =ᶠ[𝓝 w] V) (hz : U =ᶠ[𝓝 z] V) :
    cdColumnKernel U w z = cdColumnKernel V w z := by
  classical
  by_cases he : w = z
  · have hd : (fun i => deriv (fun v => U v i) w) =
        (fun i => deriv (fun v => V v i) w) := by
      funext i
      have hi : (fun v => U v i) =ᶠ[𝓝 w]
          (fun v => V v i) :=
        hw.mono (fun v H => congrFun H i)
      exact hi.deriv_eq
    simp only [cdColumnKernel, if_pos he, hw.eq_of_nhds, hd]
  · simp only [cdColumnKernel, if_neg he,
      hw.eq_of_nhds, hz.eq_of_nhds]

/-- Both scalar factors survive, including at a repeated node.
Differentiability is needed only at a diagonal node. -/
theorem cd_gauge_kernel_eq (ℓ : CDFunctional) (n : ℕ)
    (h0 : (cdMoment ℓ n).det ≠ 0)
    (h1 : (cdMoment ℓ (n+1)).det ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det = 1)
    (s : ℂ → ℂ) (w z : ℂ)
    (hs : w = z → DifferentiableAt ℂ s w) :
    cdColumnKernel (cdGaugeY ℓ n A s) w z =
      s w*s z*cdKernel ℓ (n+1) w z := by
  classical
  by_cases hwz : w = z

  · subst z
    have hd :
        (fun i => deriv (fun v => cdGaugeY ℓ n A s v i) w) =
        (fun i => deriv s w*(A *ᵥ cdTempoY ℓ n w) i +
          s w*(A *ᵥ cdTempoYPrime ℓ n w) i) := by
      funext i
      exact
        (cd_gaugeY_hasDerivAt ℓ n A
          (hs rfl).hasDerivAt i).deriv

    rw [cdColumnKernel, if_pos rfl, hd]

    change cdColumnDet
      (fun i => s w*(A *ᵥ cdTempoY ℓ n w) i)
      (fun i => deriv s w*(A *ᵥ cdTempoY ℓ n w) i +
        s w*(A *ᵥ cdTempoYPrime ℓ n w) i) = _

    rw [cdColumnDet_gauge_derivative, hA, mul_one,
      ← cd_kernel_tempo_diagonal ℓ n h0 h1 w, pow_two]

  · rw [cdColumnKernel, if_neg hwz]

    change cdColumnDet
      (fun i => s w*(A *ᵥ cdTempoY ℓ n w) i)
      (fun i => s z*(A *ᵥ cdTempoY ℓ n z) i)/(z-w) = _

    rw [cdColumnDet_gauge, hA, mul_one,
      cd_kernel_tempo_offdiag ℓ n h0 h1 hwz]

    ring

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.cd_kernel_diagonal
#print axioms Nuttall.DeficitII.cd_kernel_tempo_diagonal
#print axioms Nuttall.DeficitII.cd_columnKernel_congr
#print axioms Nuttall.DeficitII.cd_gauge_kernel_eq
