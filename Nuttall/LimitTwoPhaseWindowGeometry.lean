import Nuttall.LimitTwoPhaseCounting
import Nuttall.LimitTwoCriticalZeros
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Explicit window geometry and the §2 consequence of the §12 count. -/
namespace Nuttall.LimitTwo
open Set
open scoped BigOperators

theorem phaseWindow_disjoint_of_log_shift {s : ℝ → ℝ} {n j : ℕ}
    (hn : 0 < n) (hnj : n < j) :
    Disjoint {t | |s t + 2*Real.log (n:ℝ)| ≤ 1/(2*(n:ℝ))}
      {t | |s t + 2*Real.log (j:ℝ)| ≤ 1/(2*(j:ℝ))} := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hjR : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hc : (n:ℝ)+1 ≤ j := by exact_mod_cast hnj
  have hd : (1:ℝ)/((n:ℝ)+1) ≤ Real.log ((n:ℝ)+1)-Real.log (n:ℝ) := by
    have H := Real.one_sub_inv_le_log_of_pos
      (show 0 < ((n:ℝ)+1)/(n:ℝ) by positivity)
    rw [Real.log_div (by positivity) hnR.ne'] at H
    have E : 1-(((n:ℝ)+1)/(n:ℝ))⁻¹ = 1/((n:ℝ)+1) := by
      field_simp
      ring
    rw [E] at H
    exact H
  have hL : Real.log ((n:ℝ)+1) ≤ Real.log (j:ℝ) := Real.log_le_log (by positivity) hc
  rw [Set.disjoint_left]
  intro t ht hj
  change |s t+2*Real.log (n:ℝ)| ≤ 1/(2*(n:ℝ)) at ht
  change |s t+2*Real.log (j:ℝ)| ≤ 1/(2*(j:ℝ)) at hj
  have hbound : 2*(Real.log (j:ℝ)-Real.log (n:ℝ)) ≤
      1/(2*(n:ℝ))+1/(2*(j:ℝ)) := by linarith [(abs_le.mp ht).1,(abs_le.mp hj).2]
  have hrad : (1:ℝ)/(2*(n:ℝ))+1/(2*(j:ℝ)) < 2/((n:ℝ)+1) := by
    have H : (1:ℝ)/(2*(j:ℝ)) ≤ 1/(2*((n:ℝ)+1)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    refine lt_of_le_of_lt (add_le_add le_rfl H) ?_
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    field_simp
    nlinarith
  have E : (2:ℝ)/((n:ℝ)+1) = 2*(1/((n:ℝ)+1)) := by ring
  rw [E] at hrad
  linarith

theorem phaseWindow_gap_of_deriv {s θ : ℝ → ℝ} {l r w a : ℝ} (hlr : l < r)
    (hs : ContinuousOn s (Icc l r)) (hθ : ContinuousOn θ (Icc l r))
    (hds : DifferentiableOn ℝ s (Ioo l r)) (hdθ : DifferentiableOn ℝ θ (Ioo l r))
    (hs' : ∀ t ∈ Ioo l r, deriv s t ≤ 5)
    (hθ' : ∀ t ∈ Ioo l r, 2*a ≤ deriv θ t)
    (ha : 0 ≤ a) (hw : w ≤ s r - s l) :
    2*a*w/5 ≤ θ r-θ l := by
  obtain ⟨x,hx,H⟩ := exists_deriv_eq_slope s hlr hs hds
  obtain ⟨y,hy,J⟩ := exists_deriv_eq_slope θ hlr hθ hdθ
  have A := hs' x hx
  have B := hθ' y hy
  rw [H,div_le_iff₀ (sub_pos.mpr hlr)] at A
  rw [J,le_div_iff₀ (sub_pos.mpr hlr)] at B
  exact (by linarith [mul_le_mul_of_nonneg_left (hw.trans A) (show 0 ≤ 2*a by positivity)] :
    2*a*w/5 ≤ 2*a*(r-l)).trans B

/-- A ratio bound on the integer mode block suffices for the harmonic budget. -/
theorem phaseWindow_harmonic_budget {N m : ℕ} (hN : 0 < N)
    (h : Real.exp 15*(N:ℝ) ≤ ((N+m:ℕ):ℝ)) :
    15 ≤ ∑ i : Fin m, (1:ℝ)/((N+i.val:ℕ):ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (1:ℝ)/((N+i:ℕ):ℝ))]
  refine le_trans ?_ (harmonic_block_log_lower N m hN)
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hR : 0 < ((N+m:ℕ):ℝ)/(N:ℝ) := by positivity
  rw [← Real.log_div (by positivity) hN'.ne']
  have H := Real.log_le_log (Real.exp_pos 15) ((le_div_iff₀ hN').2 h)
  simpa only [Real.log_exp] using H

/-- The manuscript's mode window [η min √a, η max √a] satisfies
both finite budgets at explicit size thresholds. -/
theorem phaseWindow_mode_budget {η : ℝ} {a : ℕ} (hη : 0 < η)
    (hmin : 1 ≤ η*Real.exp (-20)*Real.sqrt (a:ℝ))
    (hlarge : 8*η < Real.sqrt (a:ℝ)) (hfour : 4 < Real.sqrt (a:ℝ)) :
    let N := ⌈η*Real.exp (-20)*Real.sqrt (a:ℝ)⌉₊
    let M := ⌊η*Real.sqrt (a:ℝ)⌋₊
    let m := M+1-N
    0 < N ∧ N ≤ M+1 ∧ 4*m < a ∧
      15 ≤ ∑ i : Fin m, (1:ℝ)/((N+i.val:ℕ):ℝ) := by
  dsimp only
  let s := Real.sqrt (a:ℝ)
  let x := η*Real.exp (-20)*s
  let y := η*s
  let N := ⌈x⌉₊
  let M := ⌊y⌋₊
  let m := M+1-N
  change 0 < N ∧ N ≤ M+1 ∧ 4*m < a ∧
    15 ≤ ∑ i : Fin m, (1:ℝ)/((N+i.val:ℕ):ℝ)
  have hx : 1 ≤ x := hmin
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by dsimp [y,s]; positivity
  have hN1 : (1:ℝ) ≤ N := hx.trans (Nat.le_ceil x)
  have hN : 0 < N := by exact_mod_cast hN1
  have hN2 : (N:ℝ) ≤ 2*x := by linarith [Nat.ceil_lt_add_one hx0]
  have hM : (M:ℝ) ≤ y := Nat.floor_le hy0
  have hM' : y < (M:ℝ)+1 := Nat.lt_floor_add_one y
  have hE : Real.exp 15*(2*x) ≤ y := by
    have H : 2*Real.exp (-5) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp 5]
    calc
      _ = (2*Real.exp (-5))*y := by
        dsimp [x,y]
        rw [show Real.exp (-5) = Real.exp (15+(-20)) by norm_num, Real.exp_add]
        ring
      _ ≤ y := by simpa using mul_le_mul_of_nonneg_right H hy0
  have hR : Real.exp 15*(N:ℝ) ≤ (M:ℝ)+1 :=
    ((mul_le_mul_of_nonneg_left hN2 (Real.exp_nonneg _)).trans hE).trans hM'.le
  have hNM : N ≤ M+1 := by
    have H : (N:ℝ) ≤ Real.exp 15*(N:ℝ) :=
      le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num))
    exact_mod_cast H.trans hR
  have hm : N+m = M+1 := by dsimp [m]; omega
  have hs : s^2 = (a:ℝ) := Real.sq_sqrt (by positivity)
  have hf : 4*(y+1) < (a:ℝ) := by
    have H := mul_lt_mul_of_pos_right (show 8*η < s from hlarge) (show 0 < s by linarith [hfour])
    have J := mul_lt_mul_of_pos_right (show 4 < s from hfour) (show 0 < s by linarith [hfour])
    have J' : 8 < s*s := by linarith [J,show 4 < s from hfour]
    dsimp [y]
    nlinarith
  have hcap : 4*(M+1) < a := by
    have H : 4*((M:ℝ)+1) < (a:ℝ) := by linarith
    exact_mod_cast H
  refine ⟨hN,hNM,lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.sub_le _ _)) hcap,?_⟩
  apply phaseWindow_harmonic_budget hN
  rw [hm, Nat.cast_add, Nat.cast_one]
  exact hR

/-- Once relative saddle data hold on the separated windows, §2
excludes weak RR. The saddle data themselves are explicit hypotheses. -/
theorem not_reverseSignRegular_of_phase_windows {ι : Type*} [Fintype ι] {m q r a : ℕ}
    (hnm : q+(a+1) ≤ m+1) (hnr : q+(a+1) < r)
    (l u w : ι → ℝ) (θ A : ι → ℝ → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hlu : ∀ i, l i ≤ u i)
    (hdisj : Pairwise fun i j => Disjoint (Ioo (l i) (u i)) (Ioo (l j) (u j)))
    (hf : ∀ i, ContinuousOn (criticalFamily m q a) (Icc (l i) (u i)))
    (hθ : ∀ i, ContinuousOn (θ i) (Icc (l i) (u i)))
    (hm : ∀ i, StrictMonoOn (θ i) (Icc (l i) (u i)))
    (hA : ∀ i t, t ∈ Icc (l i) (u i) → 0 < A i t)
    (herr : ∀ i t, t ∈ Icc (l i) (u i) →
      |criticalFamily m q a t / A i t - Real.cos (θ i t)| < 1)
    (hw : ∀ i, 0 ≤ w i) (hW : 15 ≤ ∑ i, w i)
    (hC : 4*Fintype.card ι < a)
    (hgap : ∀ i, 2*(a:ℝ)*w i/5 ≤ θ i (u i)-θ i (l i)) :
    ¬ reverseSignRegular (Nuttall.psi m) r := by
  intro hRR
  have hsgn (i : ι) (k : ℤ) (x y : ℝ) (hx : x ∈ Icc (l i) (u i))
      (hy : y ∈ Icc (l i) (u i)) (H : θ i x = (k:ℝ)*Real.pi)
      (J : θ i y = ((k+1:ℤ):ℝ)*Real.pi) :
      criticalFamily m q a x * criticalFamily m q a y < 0 :=
    phase_adjacent_product_neg (hA i x hx) (hA i y hy) k
      (H ▸ herr i x hx) (J ▸ herr i y hy)
  obtain ⟨z,hz,h0⟩ := phaseWindow_ordered_zeros l u w θ hl hlu hdisj hf hθ hm hsgn hw hW hC hgap
  exact criticalFamily_not_n_succ_ordered_zeros hRR hnm hnr z hz
    (fun i => (h0 i).1) (fun i => (h0 i).2)

#print axioms phaseWindow_disjoint_of_log_shift
#print axioms phaseWindow_gap_of_deriv
#print axioms phaseWindow_mode_budget
#print axioms phaseWindow_harmonic_budget
#print axioms not_reverseSignRegular_of_phase_windows
end Nuttall.LimitTwo
