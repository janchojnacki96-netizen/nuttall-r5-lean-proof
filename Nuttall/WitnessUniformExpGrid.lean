import W5.FixedPointIntervalMultiplication
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace Nuttall

open W5

/-- All samples of exp on one uniform grid can be enclosed with two
transcendental evaluations and N outward-rounded multiplications. -/
def witnessUniformExpGrid (D : ℤ) (init step : FixedIntInterval) :
    ℕ → Array FixedIntInterval
  | 0 => #[init]
  | N+1 =>
      let a := witnessUniformExpGrid D init step N
      a.push ((a[N]?.getD init).mul D step)

@[simp] theorem witnessUniformExpGrid_size (D : ℤ) (init step : FixedIntInterval) (N : ℕ) :
    (witnessUniformExpGrid D init step N).size = N+1 := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [witnessUniformExpGrid,Array.size_push,ih]

theorem witnessUniformExpGrid_containsReal {D : ℤ} (hD : 0 < D)
    {init step : FixedIntInterval} {t s : ℝ}
    (ht : (init.asQInterval D).ContainsReal (Real.exp t))
    (hs : (step.asQInterval D).ContainsReal (Real.exp s))
    (N j : ℕ) (hj : j ≤ N) :
    (((witnessUniformExpGrid D init step N)[j]?.getD init).asQInterval D).ContainsReal
      (Real.exp (t+(j:ℝ)*s)) := by
  induction N generalizing j with
  | zero =>
    have H : j=0 := by omega
    subst j
    simpa [witnessUniformExpGrid] using ht
  | succ N ih =>
    by_cases H : j=N+1
    · subst j
      simp only [witnessUniformExpGrid,Array.getElem?_push,witnessUniformExpGrid_size,
        ite_true,Option.getD_some]
      have hmul := FixedIntInterval.mul_containsReal D hD _ _ _ _ (ih N le_rfl) hs
      rw [← Real.exp_add,show (t+(N:ℝ)*s)+s=t+((N+1:ℕ):ℝ)*s by push_cast; ring] at hmul
      exact hmul
    · have hJ : j≤N := by omega
      simp only [witnessUniformExpGrid,Array.getElem?_push,witnessUniformExpGrid_size,if_neg H]
      exact ih j hJ

#print axioms witnessUniformExpGrid_containsReal

end Nuttall
