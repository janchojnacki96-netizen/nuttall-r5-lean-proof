import Nuttall.LimitTwoOperatorReduction

/-! Wronskian identity (2.1) via repeated reduction. -/
namespace Nuttall.LimitTwo

open Filter Set Matrix
open scoped Topology

private theorem prefixWronskian_congr {F G : ℕ → ℝ → ℝ} (k : ℕ) {t : ℝ}
    (h : ∀ j, F j =ᶠ[𝓝 t] G j) :
    prefixWronskian F k t = prefixWronskian G k t := by
  unfold prefixWronskian familyWronskian
  congr 1
  ext i j
  exact (h j.val).iteratedDeriv_eq i.val

private theorem prefixWronskian_mul_left (F : ℕ → ℝ → ℝ) (b : ℝ → ℝ)
    (k : ℕ) (t : ℝ) (hb : AnalyticAt ℝ b t) (hF : ∀ j, AnalyticAt ℝ (F j) t) :
    prefixWronskian (fun j x => b x * F j x) k t =
      b t ^ k * prefixWronskian F k t := by
  cases k with
  | zero => simp
  | succ k =>
    exact familyWronskian_mul_left b (fun j : Fin (k+1) => F j.val) t
      hb.contDiffAt (fun j => (hF j.val).contDiffAt)

/-- Equation (2.1) for analytic families on an open set. All initial
Wronskians through the operator order are required to be nonzero there. -/
theorem prefixWronskian_jetOp (q k : ℕ) (F G : ℕ → ℝ → ℝ) {I : Set ℝ}
    (hI : IsOpen I) (hF : ∀ j t, t ∈ I → AnalyticAt ℝ (F j) t)
    (hG : ∀ j t, t ∈ I → AnalyticAt ℝ (G j) t)
    (hn : ∀ p ≤ q, ∀ t ∈ I, prefixWronskian F p t ≠ 0)
    {t : ℝ} (ht : t ∈ I) :
    prefixWronskian (fun j => jetOp F q (G j)) k t =
      prefixWronskian (splice F q G) (q+k) t / prefixWronskian F q t := by
  induction q generalizing F G with
  | zero =>
    have he : (fun j => jetOp F 0 (G j)) = G := by funext j x; simp
    rw [he]
    rw [show splice F 0 G = G by funext j; simp [splice]]
    simp
  | succ q ih =>
    let R := reducedFamily F
    let H : ℕ → ℝ → ℝ := fun j => quotientDerivative (F 0) (G j)
    have h0 (x : ℝ) (hx : x ∈ I) : F 0 x ≠ 0 := by
      simpa only [prefixWronskian_one] using hn 1 (by omega) x hx
    have hder (g : ℝ → ℝ) (x : ℝ) (hx : x ∈ I) (hg : AnalyticAt ℝ g x) :
        AnalyticAt ℝ (quotientDerivative (F 0) g) x :=
      (hg.div (hF 0 x hx) (h0 x hx)).deriv
    have hR (j : ℕ) (x : ℝ) (hx : x ∈ I) : AnalyticAt ℝ (R j) x :=
      hder _ x hx (hF (j+1) x hx)
    have hH (j : ℕ) (x : ℝ) (hx : x ∈ I) : AnalyticAt ℝ (H j) x :=
      hder _ x hx (hG j x hx)
    have hnR (p : ℕ) (hp : p ≤ q) (x : ℝ) (hx : x ∈ I) :
        prefixWronskian R p x ≠ 0 := by
      have hh := hn (p+1) (by omega) x hx
      rw [prefixWronskian_reduce F p x (fun j => hF j x hx) (h0 x hx)] at hh
      exact right_ne_zero_of_mul hh
    have hlocal (j : ℕ) : jetOp F (q+1) (G j) =ᶠ[𝓝 t]
        (fun x => F 0 x * jetOp R q (H j) x) := by
      filter_upwards [hI.mem_nhds ht] with x hx
      exact jetOp_succ_reduce F q (G j) x (fun i => hF i x hx) (hG j x hx) (h0 x hx)
    rw [prefixWronskian_congr k hlocal, prefixWronskian_mul_left _ _ k t (hF 0 t ht)
      (fun j => analyticAt_jetOp R q (H j) t (fun i => hR i t ht) (hH j t ht) (hnR q le_rfl t ht)),
      ih R H hR hH hnR]
    have hS (j : ℕ) : AnalyticAt ℝ (splice F (q+1) G j) t := by
      by_cases hj : j < q+1 <;> simp [splice, hj, hF, hG, ht]
    have hS₀ : splice F (q+1) G 0 = F 0 := by simp [splice]
    rw [show (q+1)+k = (q+k)+1 by omega,
      prefixWronskian_reduce _ _ _ hS (by simpa only [hS₀] using h0 t ht),
      hS₀, reducedFamily_splice_succ,
      prefixWronskian_reduce F q t (fun i => hF i t ht) (h0 t ht)]
    change F 0 t ^ k * (prefixWronskian (splice R q H) (q+k) t / prefixWronskian R q t) =
      F 0 t ^ (q+k+1) * prefixWronskian (splice R q H) (q+k) t /
        (F 0 t ^ (q+1) * prefixWronskian R q t)
    rw [show q+k+1 = (q+1)+k by omega, pow_add]
    field_simp [h0 t ht, hnR q le_rfl t ht]

#print axioms prefixWronskian_jetOp

end Nuttall.LimitTwo
