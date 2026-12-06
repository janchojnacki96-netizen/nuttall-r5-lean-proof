import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.FinCases

namespace Nuttall

open scoped BigOperators
open Finsupp

/-- Exponent with the two displayed coordinates. -/
noncomputable def phiFormalExponentPair (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem phiFormalExponentPair_zero (i j : ℕ) : phiFormalExponentPair i j 0 = i := by
  simp [phiFormalExponentPair]

@[simp] theorem phiFormalExponentPair_one (i j : ℕ) : phiFormalExponentPair i j 1 = j := by
  simp [phiFormalExponentPair]

theorem phiFormalExponentPair_eta (a : Fin 2 →₀ ℕ) :
    phiFormalExponentPair (a 0) (a 1) = a := by
  ext i
  fin_cases i <;> simp

/-- Multiplication by a series supported on the diagonal has a
single finite triangular convolution at each bivariate coefficient. -/
theorem phiFormal_coeff_mul_diagonal (F G : MvPowerSeries (Fin 2) ℝ)
    (hG : ∀ a : Fin 2 →₀ ℕ, a 0 ≠ a 1 → MvPowerSeries.coeff a G = 0)
    (i j : ℕ) :
    MvPowerSeries.coeff (phiFormalExponentPair i j) (F*G) =
      ∑ k ∈ Finset.range (min i j+1),
        MvPowerSeries.coeff (phiFormalExponentPair (i-k) (j-k)) F *
          MvPowerSeries.coeff (phiFormalExponentPair k k) G := by
  let a := phiFormalExponentPair i j
  let T (k : ℕ) := (phiFormalExponentPair (i-k) (j-k),phiFormalExponentPair k k)
  let e : ℕ ↪ ((Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) :=
    ⟨T,fun k l h => by
      have H := congrArg (fun z : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => z.2 0) h
      simpa only [T,phiFormalExponentPair_zero] using H⟩
  let K := Finset.range (min i j+1)
  have hsub : K.map e ⊆ Finset.antidiagonal a := by
    intro w hw
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hw
    have H := Finset.mem_range.mp hk
    apply Finset.mem_antidiagonal.mpr
    change (T k).1 + (T k).2 = a
    have H₀ : ((T k).1+(T k).2) (0:Fin 2) = a 0 := by
      simp only [T,a,Finsupp.add_apply,phiFormalExponentPair_zero]
      omega
    have H₁ : ((T k).1+(T k).2) (1:Fin 2) = a 1 := by
      simp only [T,a,Finsupp.add_apply,phiFormalExponentPair_one]
      omega
    ext z
    fin_cases z
    · exact H₀
    · exact H₁
  rw [MvPowerSeries.coeff_mul]
  change (∑ w ∈ Finset.antidiagonal a, MvPowerSeries.coeff w.1 F * MvPowerSeries.coeff w.2 G) = _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_map]
    rfl
  · intro w hw hnot
    have H := Finset.mem_antidiagonal.mp hw
    by_cases h : w.2 0 = w.2 1
    · exfalso
      apply hnot
      let k := w.2 0
      have H₀ := congrArg (fun v : Fin 2 →₀ ℕ => v 0) H
      have H₁ := congrArg (fun v : Fin 2 →₀ ℕ => v 1) H
      simp only [a,Finsupp.add_apply,phiFormalExponentPair_zero,phiFormalExponentPair_one] at H₀ H₁
      change w.1 0+k = i at H₀
      have hj : w.1 1+k = j := by simpa only [k,h] using H₁
      have hk : k ∈ K := Finset.mem_range.mpr (by omega)
      apply Finset.mem_map.mpr
      refine ⟨k,hk,Prod.ext ?_ ?_⟩
      · change phiFormalExponentPair (i-k) (j-k) = w.1
        rw [show i-k = w.1 0 by omega,show j-k = w.1 1 by omega,phiFormalExponentPair_eta]
      · change phiFormalExponentPair k k = w.2
        change phiFormalExponentPair (w.2 0) (w.2 0) = w.2
        calc
          _ = phiFormalExponentPair (w.2 0) (w.2 1) :=
            congrArg (phiFormalExponentPair (w.2 0)) h
          _ = _ := phiFormalExponentPair_eta w.2
    · rw [hG _ h,mul_zero]

#print axioms phiFormal_coeff_mul_diagonal

end Nuttall
