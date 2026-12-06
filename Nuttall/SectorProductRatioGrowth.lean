import Nuttall.SectorInfiniteProductTailLower
import Mathlib.Analysis.SpecificLimits.Normed

namespace Nuttall

open Complex Filter
open scoped BigOperators Topology

/-- Geometric bounds of order 3/4 yield circles on which the entire
function divided by its candidate zero product has sublinear
logarithmic growth. The far reciprocal mass only needs to tend to zero. -/
theorem sublinear_ratio_on_circles_of_geometric_counts {ι : Type*} [DecidableEq ι]
    (w : ι → ℂ) (f : ℂ → ℂ) (S : ℕ → Finset ι) {A C : ℝ} (hA : 0≤A) (hC : 0≤C)
    (hne : ∀ i,w i≠0) (hs : Summable (fun i => ‖(w i)⁻¹‖))
    (hmem : ∀ n i, i∈S n ↔ ‖w i‖≤(16:ℝ)^(n+1))
    (hcard : ∀ n, ((S n).card:ℝ)≤C*8^n)
    (hGrow : ∀ n z, ‖z‖≤2*(16:ℝ)^n → ‖f z‖≤Real.exp (A*8^n)) :
    ∀ ε : ℝ, 0<ε → ∀ T : ℝ, ∃ R>T, ∀ z : ℂ, ‖z‖=R →
      let P := ∏' i,(1-z/w i)
      P≠0 ∧ ‖f z/P‖≤Real.exp (ε*R) := by
  classical
  let M (n : ℕ) := ∑' i : {i // i∉S n}, ‖(w i.val)⁻¹‖
  let D (n : ℕ) : ℝ := ((1:ℝ)/2)^n
  let E (n : ℕ) : ℝ := (A+C*Real.log 16*((n:ℝ)+1))*D n+2*M n
  have hPow (n : ℕ) : (8:ℝ)^n/(16:ℝ)^n=D n := by
    rw [← div_pow]
    norm_num [D]
  have hS : Monotone S := by
    intro m n h i hi
    exact (hmem n i).mpr (((hmem m i).mp hi).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right h 1)))
  have hCover (i : ι) : ∃ n, i∈S n := by
    obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ)<16)).eventually_ge_atTop ‖w i‖).exists
    exact ⟨n,(hmem n i).mpr (hn.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)))⟩
  have hM : Tendsto M atTop (𝓝 0) := tendsto_reciprocal_tail_zero_of_exhaustion w S hS hCover
  have hD : Tendsto D atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hND : Tendsto (fun n : ℕ => (n:ℝ)*D n) atTop (𝓝 0) := by
    simpa only [D,pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1
      (show (0:ℝ)≤1/2 by norm_num) (show (1:ℝ)/2<1 by norm_num)
  have hE : Tendsto E atTop (𝓝 0) := by
    have H := ((hD.const_mul (A+C*Real.log 16)).add
      (hND.const_mul (C*Real.log 16))).add (hM.const_mul 2)
    convert H using 1
    · funext n
      dsimp [E]
      ring
    · norm_num
  have hCsmall : Tendsto (fun n => (2*C)*D n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hD.const_mul (2*C)
  intro ε hε T
  have hLarge := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<16)).eventually_gt_atTop T
  have hEstimate : ∀ᶠ n in atTop, E n<ε := hE.eventually_lt_const hε
  have hSmall : ∀ᶠ n in atTop, (2*C)*D n<1 :=
    hCsmall.eventually_lt_const (by norm_num)
  obtain ⟨n,hnT,hnE,hnS⟩ := (hLarge.and (hEstimate.and hSmall)).exists
  let U := (16:ℝ)^n
  have hU : 0<U := by dsimp [U]; positivity
  have hSize : 2*((S n).card:ℝ)≤U := by
    apply (div_le_one hU).mp
    calc
      _ ≤ (2*C)*(8:ℝ)^n/U := div_le_div_of_nonneg_right
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hcard n) (by norm_num : (0:ℝ)≤2))
        hU.le
      _ = (2*C)*D n := by rw [mul_div_assoc]; exact congrArg ((2*C)*·) (hPow n)
      _ ≤ 1 := hnS.le
  obtain ⟨j,hsep⟩ := exists_radius_avoiding_finite_tags
    (α:=↥(S n)) U (fun i => ‖w i.val‖)
  let R := U+2*(j.val:ℝ)
  have hUR : U≤R := by
    dsimp [R]
    exact le_add_of_nonneg_right (by positivity)
  have hR : 0<R := hU.trans_le hUR
  have hR₂ : R≤2*U := by
    have hj : j.val≤(S n).card := by simpa only [Fintype.card_coe] using Nat.le_of_lt_succ j.isLt
    have hj' : (j.val:ℝ)≤(S n).card := by exact_mod_cast hj
    dsimp [R]
    linarith only [hSize,hj']
  refine ⟨R,hnT.trans_le hUR,?_⟩
  intro z hz
  let B := (16:ℝ)^(n+1)
  have hB : 0<B := by dsimp [B]; positivity
  have hB₀ : 0≤Real.log B := Real.log_nonneg (by dsimp [B]; exact one_le_pow₀ (by norm_num))
  have hSep (i) (hi : i∈S n) : 1≤‖w i-z‖ := by
    have H := hsep ⟨i,hi⟩
    change 1≤|R-‖w i‖| at H
    rw [← hz,abs_sub_comm] at H
    exact H.trans (abs_norm_sub_norm_le _ _)
  have hFar (i) (hi : i∉S n) : ‖z/w i‖≤1/2 := by
    have H : B<‖w i‖ := lt_of_not_ge (fun h => hi ((hmem n i).mpr h))
    rw [norm_div,hz]
    apply (div_le_iff₀ (hB.trans H)).2
    have hBU : B=U*16 := by dsimp [B,U]; rw [pow_succ]
    linarith only [hR₂,H,hBU,hU]
  have H := split_product_ratio_bound w z (S n) (f z) hB hs
    (fun i _ => hne i) (fun i hi => (hmem n i).mp hi) hSep hFar
    (hGrow n z (by simpa only [hz,U] using hR₂))
  dsimp only at H ⊢
  refine ⟨H.1,H.2.trans ?_⟩
  apply Real.exp_le_exp.mpr
  rw [hz]
  have h₁ : A*8^n+(S n).card*Real.log B ≤
      (A+C*Real.log 16*((n:ℝ)+1))*8^n := by
    have Hc := mul_le_mul_of_nonneg_right (hcard n) hB₀
    rw [show Real.log B=((n:ℝ)+1)*Real.log 16 by
      dsimp [B]; rw [Real.log_pow]; push_cast <;> rfl] at Hc ⊢
    nlinarith only [Hc]
  have h₀ : 0≤A+C*Real.log 16*((n:ℝ)+1) := by
    have : 0≤Real.log 16 := Real.log_nonneg (by norm_num)
    positivity
  have h₂ : (A+C*Real.log 16*((n:ℝ)+1))*8^n ≤
      (A+C*Real.log 16*((n:ℝ)+1))*D n*R := by
    have H : (8:ℝ)^n=D n*U := (div_eq_iff (ne_of_gt hU)).mp (hPow n)
    rw [H,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hUR (mul_nonneg h₀ (by dsimp [D]; positivity))
  change A*8^n + ((S n).card*Real.log B + 2*R*M n) ≤ ε*R
  have He := mul_le_mul_of_nonneg_right hnE.le hR.le
  dsimp [E] at He
  nlinarith only [h₁,h₂,He]

#print axioms sublinear_ratio_on_circles_of_geometric_counts

end Nuttall
