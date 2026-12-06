import Nuttall.WronskianReduction
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! A recursive proof of the Wronskian quotient identity. -/
namespace Nuttall.LimitTwo

open Filter Set Matrix
open scoped Topology

noncomputable def prefixWronskian (F : ℕ → ℝ → ℝ) (q : ℕ) (t : ℝ) : ℝ :=
  familyWronskian (fun j : Fin q => F j.val) t

def splice (F : ℕ → ℝ → ℝ) (q : ℕ) (G : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ :=
  fun i => if i < q then F i else G (i-q)

noncomputable def jetOp (F : ℕ → ℝ → ℝ) (q : ℕ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  prefixWronskian (splice F q (fun _ => y)) (q+1) t / prefixWronskian F q t

noncomputable def quotientDerivative (b f : ℝ → ℝ) : ℝ → ℝ :=
  deriv (fun t => f t / b t)

noncomputable def reducedFamily (F : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ :=
  fun j => quotientDerivative (F 0) (F (j+1))

@[simp] theorem prefixWronskian_zero (F : ℕ → ℝ → ℝ) (t : ℝ) :
    prefixWronskian F 0 t = 1 := by simp [prefixWronskian, familyWronskian]

@[simp] theorem prefixWronskian_one (F : ℕ → ℝ → ℝ) (t : ℝ) :
    prefixWronskian F 1 t = F 0 t := by
  simp [prefixWronskian, familyWronskian]

@[simp] theorem jetOp_zero (F : ℕ → ℝ → ℝ) (y : ℝ → ℝ) (t : ℝ) :
    jetOp F 0 y t = y t := by simp [jetOp, splice]

theorem reducedFamily_splice_succ (F G : ℕ → ℝ → ℝ) (q : ℕ) :
    reducedFamily (splice F (q+1) G) =
      splice (reducedFamily F) q (fun j => quotientDerivative (F 0) (G j)) := by
  funext j
  rcases lt_or_ge j q with hj | hj
  · have hh : j+1 < q+1 := by omega
    simp [reducedFamily, splice, hj, hh]
  · have hh : ¬ j+1 < q+1 := by omega
    simp [reducedFamily, splice, not_lt.mpr hj, hh, Nat.add_sub_add_right]

theorem prefixWronskian_reduce (F : ℕ → ℝ → ℝ) (q : ℕ) (t : ℝ)
    (hF : ∀ j, AnalyticAt ℝ (F j) t) (h0 : F 0 t ≠ 0) :
    prefixWronskian F (q+1) t = F 0 t^(q+1) * prefixWronskian (reducedFamily F) q t := by
  exact familyWronskian_eq_pow_mul_reduced (fun j : Fin (q+1) => F j.val) t
    (fun j => (hF j.val).contDiffAt) h0

theorem jetOp_succ_reduce (F : ℕ → ℝ → ℝ) (q : ℕ) (y : ℝ → ℝ) (t : ℝ)
    (hF : ∀ j, AnalyticAt ℝ (F j) t) (hy : AnalyticAt ℝ y t)
    (h0 : F 0 t ≠ 0) :
    jetOp F (q+1) y t = F 0 t * jetOp (reducedFamily F) q
      (quotientDerivative (F 0) y) t := by
  have hh (j : ℕ) : AnalyticAt ℝ (splice F (q+1) (fun _ => y) j) t := by
    by_cases hj : j < q+1 <;> simp [splice, hj, hF, hy]
  have hfirst : splice F (q+1) (fun _ => y) 0 = F 0 := by simp [splice]
  unfold jetOp
  rw [prefixWronskian_reduce _ _ _ hh (by simpa only [hfirst] using h0),
    prefixWronskian_reduce _ _ _ hF h0, hfirst, reducedFamily_splice_succ, pow_succ]
  by_cases hn : prefixWronskian (reducedFamily F) q t = 0
  · simp [hn]
  · field_simp [h0, hn]

theorem analyticAt_jetOp (F : ℕ → ℝ → ℝ) (q : ℕ) (y : ℝ → ℝ) (t : ℝ)
    (hF : ∀ j, AnalyticAt ℝ (F j) t) (hy : AnalyticAt ℝ y t)
    (hden : prefixWronskian F q t ≠ 0) :
    AnalyticAt ℝ (jetOp F q y) t := by
  have han (G : ℕ → ℝ → ℝ) (k : ℕ) (hG : ∀ j, AnalyticAt ℝ (G j) t) :
      AnalyticAt ℝ (prefixWronskian G k) t := by
    unfold prefixWronskian familyWronskian
    rw [show (fun t => (Matrix.of fun (i j : Fin k) => iteratedDeriv i.val (G j.val) t).det) =
      (fun t => ∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
        ∏ i : Fin k, iteratedDeriv (σ i).val (G i.val) t) by
          funext x; simp [Matrix.det_apply]]
    apply Finset.analyticAt_fun_sum
    intro σ _
    have hh : AnalyticAt ℝ (fun x => ∏ i : Fin k, iteratedDeriv (σ i).val (G i.val) x) t := by
      apply Finset.analyticAt_fun_prod
      intro i _
      rw [iteratedDeriv_eq_iterate]
      exact (hG _).iterated_deriv _
    simp only [Units.smul_def, zsmul_eq_mul]
    exact analyticAt_const.mul hh
  have hn := han (splice F q (fun _ => y)) (q+1) (by
    intro j
    by_cases hj : j < q <;> simp [splice, hj, hF, hy])
  exact hn.div (han F q hF) hden

#print axioms jetOp_succ_reduce
#print axioms analyticAt_jetOp

end Nuttall.LimitTwo
