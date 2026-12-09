import Nuttall.LimitTwoCanonicalLogBudget
import Nuttall.LimitTwoShiftEntrySummation
import Nuttall.ShiftCriticalMargin
import Nuttall.ShiftCriticalCutoffQuantitative
import Nuttall.ShiftedMomentWronskianAtKnots

/-! The cutoff in §3 is spatial. A rank-uniform weighted prefix comparison
must keep the decay in the prefix deficit before summing. -/

namespace Nuttall.LimitTwo

open Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator

private theorem inv_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) :
    1/(1-Real.exp (-x)) ≤ 1+1/x := by
  have he : 0 < 1-Real.exp (-x) := by
    have H := Real.exp_lt_exp.mpr (neg_lt_zero.mpr hx)
    rwa [Real.exp_zero, ← sub_pos] at H
  have h := Real.add_one_le_exp x
  apply (div_le_iff₀ he).mpr
  rw [Real.exp_neg]
  have haux : (1+x)*(Real.exp x)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr (by linarith)
  have heq : x*((1+1/x)*(1-(Real.exp x)⁻¹)-1) =
      1-(1+x)*(Real.exp x)⁻¹ := by field_simp [hx.ne']; ring
  by_contra! hnt
  have hneg : x*((1+1/x)*(1-(Real.exp x)⁻¹)-1) < 0 :=
    mul_neg_of_pos_of_neg hx (by linarith)
  rw [heq] at hneg
  linarith

/-- Summing a deficit-decaying error with its actual triangular
multiplicity costs a geometric square, independently of rank. -/
theorem weighted_rank_deficit_exp_le (p L : ℕ) (hLp : p ≤ L)
    {x : ℝ} (hx : 0 < x) :
    (∑ i ∈ Finset.range p, ((p-i:ℕ):ℝ) * Real.exp (-x*((L-(i+1):ℕ):ℝ))) ≤
      (1+1/x)^2 := by
  let z := Real.exp (-x)
  have hz : 0 < z := Real.exp_pos _
  have hz₁ : z < 1 := by
    unfold z
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hx)
  calc
    _ ≤ ∑ i ∈ Finset.range p, ((p-i:ℕ):ℝ)*z^(p-1-i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hc : ((p-1-i:ℕ):ℝ) ≤ ((L-(i+1):ℕ):ℝ) := by
        exact_mod_cast (show p-1-i ≤ L-(i+1) by omega)
      linarith only [mul_le_mul_of_nonneg_left hc hx.le]
    _ = ∑ i ∈ Finset.range p, ((i:ℝ)+1)*z^i := by
      rw [← Finset.sum_range_reflect (fun i : ℕ => ((i:ℝ)+1)*z^i) p]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hc : ((p-i:ℕ):ℝ) = ((p-1-i:ℕ):ℝ)+1 := by
        exact_mod_cast (show p-i = (p-1-i)+1 by omega)
      rw [hc]
    _ ≤ (1/(1-z))^2 := canonicalWeight_weighted_geom_le p hz.le hz₁
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (inv_one_sub_exp_neg_le hx) _

/-- The spatial cutoff is eventually smaller than any fixed positive
power of the rank; this follows from the existing exponential bound. -/
theorem eventually_shiftCriticalCutoff_le_rpow {s : ℝ} (hs : 0 < s) :
    ∀ᶠ r : ℝ in atTop, shiftCriticalCutoff r ≤ r^s := by
  have H := (isLittleO_log_rpow_atTop hs).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [eventually_shiftCriticalCutoff_bounds, H] with r hr hsmall
  have hrp : 0 < r := by linarith [hr.1]
  have hh : shiftCriticalCutoff r ≤ Real.log r*(3/8:ℝ) := by
    apply Real.exp_le_exp.mp
    rw [← Real.rpow_def_of_pos hrp]
    exact hr.2.2.2
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hrp.le _), one_mul] at hsmall
  calc
    _ ≤ Real.log r := hh.trans (mul_le_of_le_one_right (Real.log_nonneg (by linarith [hr.1])) (by norm_num))
    _ ≤ |Real.log r| := le_abs_self _
    _ ≤ _ := hsmall

/-- Earlier modes, after the exact triangular multiplicity has been summed,
are summably small on the manuscript's shared spatial cutoff. The quadratic
exponential bound already suffices and avoids a second exponential limit. -/
theorem earlier_weighted_prefix_cap {a B M : ℝ} (ha : 0 < a) (hB : 1 ≤ B) (hM : 0 < M) :
    let D := a/B
    let C := 32*Real.sqrt (2*B)*Real.exp B/(D^3*Real.sqrt M)
    let P := (16/D^2)*Real.exp (-D*Real.sqrt M/32)
    (4*C+2*Real.exp B*P)*(1+1/(D/2))^2 ≤
      (1+2/a)^2*(256/a^3)*(Real.exp B*B^6/Real.sqrt M)
      + (1+2/a)^2*(65536/a^4)*(Real.exp B*B^6/M) := by
  intro D C P
  have hBp : 0 < B := by linarith
  have hDp : 0 < D := div_pos ha hBp
  have hs : Real.sqrt (2*B) ≤ 2*B := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith only [mul_nonneg (show 0 ≤ B by linarith) (show 0 ≤ B-1 by linarith), hB]
  have hC : 4*C ≤ (256/a^3)*(Real.exp B*B^4/Real.sqrt M) := by
    calc
      _ ≤ 4*(32*(2*B)*Real.exp B/(D^3*Real.sqrt M)) := by
        dsimp only [C]
        gcongr
      _ = _ := by dsimp [D]; field_simp [ha.ne', hBp.ne', (Real.sqrt_pos.mpr hM).ne']; ring
  let x := D*Real.sqrt M/32
  have hx : 0 < x := by dsimp [x]; positivity
  have he : Real.exp (-x) ≤ 2/x^2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hx)]
    simp only [one_mul]
    linarith only [Real.quadratic_le_exp_of_nonneg hx.le, hx.le]
  have hP : 2*Real.exp B*P ≤ (65536/a^4)*(Real.exp B*B^4/M) := by
    calc
      _ ≤ 2*Real.exp B*((16/D^2)*(2/x^2)) := by
        dsimp only [P]
        gcongr
        simpa [x, neg_div, neg_mul] using he
      _ = _ := by
        dsimp [x,D]
        field_simp [ha.ne', hBp.ne', hM.ne', (Real.sqrt_pos.mpr hM).ne']
        rw [Real.sq_sqrt hM.le]
        ring
  have hw : (1+1/(D/2))^2 ≤ ((1+2/a)*B)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    have H : 1/(D/2) = 2*B/a := by dsimp [D]; field_simp [ha.ne', hBp.ne']
    rw [H]
    linarith only [hB, show (1+2/a)*B=B+2*B/a by ring]
  calc
    _ ≤ ((256/a^3)*(Real.exp B*B^4/Real.sqrt M)+(65536/a^4)*(Real.exp B*B^4/M)) *
        (((1+2/a)*B)^2) := by
      exact mul_le_mul (add_le_add hC hP) hw (by positivity) (by positivity)
    _ = (1+2/a)^2*(256/a^3)*(Real.exp B*B^6/Real.sqrt M)
      + (1+2/a)^2*(65536/a^4)*(Real.exp B*B^6/M) := by ring

/-- Two powers of rank suffice for the earlier-mode budget after summation.
This uses the exponent 1/64 for the spatial cutoff, not 1/32. -/
theorem tendsto_critical_weighted_early_ratios :
    Tendsto (fun r : ℝ => Real.exp (shiftCriticalCutoff r)*(shiftCriticalCutoff r)^6 /
      Real.sqrt (r/2)) atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ => Real.exp (shiftCriticalCutoff r)*(shiftCriticalCutoff r)^6 /
      (r/2)) atTop (𝓝 0) := by
  let B := shiftCriticalCutoff
  have H (s : ℝ) (hs : 15/32 < s) :
      Tendsto (fun r : ℝ => Real.exp (B r)*(B r)^6/r^s) atTop (𝓝 0) := by
    have hc := tendsto_rpow_neg_atTop (show 0 < s-15/32 by linarith)
    apply squeeze_zero' ?_ ?_ hc
    · filter_upwards [eventually_shiftCriticalCutoff_bounds] with r hr
      have hb : 0 ≤ B r := hr.2.1.le
      have hR : 0 ≤ r := by linarith [hr.1]
      positivity
    · filter_upwards [eventually_shiftCriticalCutoff_bounds,
        eventually_shiftCriticalCutoff_le_rpow (s := 1/64) (by norm_num)] with r hr hbr
      have hb : 0 ≤ B r := hr.2.1.le
      have hR : 0 < r := by linarith [hr.1]
      have hp := pow_le_pow_left₀ hb hbr 6
      calc
        _ ≤ r^(3/8:ℝ)*(r^(1/64:ℝ))^6/r^s :=
          div_le_div_of_nonneg_right (mul_le_mul hr.2.2.2 hp (by positivity) (by positivity))
            (by positivity)
        _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_add hR,
            ← Real.rpow_sub hR]
          congr 1
          norm_num <;> ring
  constructor
  · have Hh := (H (1/2) (by norm_num)).const_mul (Real.sqrt 2)
    apply (by simpa only [mul_zero] using Hh :
      Tendsto (fun r : ℝ => Real.sqrt 2*(Real.exp (B r)*(B r)^6/r^(1/2:ℝ))) atTop (𝓝 0)).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div]
    · have hR : 0 ≤ r := by linarith
      have hRn : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      dsimp [B]
      field_simp [hRn, htwo]
    · linarith
  · have Hh := (H 1 (by norm_num)).const_mul 2
    have H' : Tendsto (fun r : ℝ => 2*(Real.exp (B r)*(B r)^6/r)) atTop (𝓝 0) := by
      simpa only [mul_zero, Real.rpow_one] using Hh
    apply H'.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    dsimp [B]
    have hrn : r ≠ 0 := by linarith
    field_simp [hrn]
    <;> ring

/-- A fixed majorant for the weighted sum of prefix errors.
This applies after the earlier modes have been bounded at a common
lower value of M, allowing for the actual variation of M with k. -/
theorem weighted_logErrors_le {p L : ℕ} (hLp : p ≤ L) (E : ℕ → ℝ)
    {A J D : ℝ} (hA : 0 ≤ A) (hJ : 0 ≤ J) (hD : 0 < D)
    (hE : ∀ i < p, E i ≤ J*Real.exp (-(1/4:ℝ)*((L-(i+1):ℕ):ℝ)) +
      A*Real.exp (-(D/2)*((L-(i+1):ℕ):ℝ))) :
    (∑ i ∈ Finset.range p, ((p-i:ℕ):ℝ)*E i) ≤ 25*J+A*(1+1/(D/2))^2 := by
  calc
    _ ≤ ∑ i ∈ Finset.range p, ((p-i:ℕ):ℝ) *
      (J*Real.exp (-(1/4:ℝ)*((L-(i+1):ℕ):ℝ)) +
      A*Real.exp (-(D/2)*((L-(i+1):ℕ):ℝ))) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hE i (Finset.mem_range.mp hi)) (Nat.cast_nonneg _)
    _ = J*(∑ i ∈ Finset.range p, ((p-i:ℕ):ℝ) * Real.exp (-(1/4:ℝ)*((L-(i+1):ℕ):ℝ))) +
      A*(∑ i ∈ Finset.range p, ((p-i:ℕ):ℝ) * Real.exp (-(D/2)*((L-(i+1):ℕ):ℝ))) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> (apply Finset.sum_congr rfl; intros; ring)
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_left (weighted_rank_deficit_exp_le p L hLp
        (x := 1/4) (by norm_num)) hJ
      have HA := mul_le_mul_of_nonneg_left (weighted_rank_deficit_exp_le p L hLp
        (x := D/2) (by positivity)) hA
      have he : J*(1+1/(1/4:ℝ))^2 = 25*J := by norm_num <;> ring
      rw [he] at H
      exact add_le_add H HA

/-- Same correction factor for all prefixes, written without a
matrix norm or an implicit dependence on the order of the prefix. -/
private theorem correction_scalar_uniform {r N u B : ℝ} (hr : 0 < r) (hrN : r ≤ N)
    (hu : 0 ≤ u) (huB : u ≤ B) :
    u/N*(1+Real.sqrt (Real.pi*N)) ≤ B*(1/r+Real.sqrt (Real.pi/r)) := by
  have hN := hr.trans_le hrN
  have ht : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have he : u/N*(1+Real.sqrt (Real.pi*N)) = u*(1/N+Real.sqrt (Real.pi/N)) := by
    rw [Real.sqrt_mul Real.pi_nonneg, Real.sqrt_div Real.pi_nonneg]
    field_simp [hN.ne', ht.ne']
    linear_combination (u*Real.sqrt Real.pi) * (Real.sq_sqrt hN.le)
  rw [he]
  have hdiv := one_div_le_one_div_of_le hr hrN
  have hroot := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_nonneg hr hrN)
  exact (mul_le_mul_of_nonneg_left (add_le_add hdiv hroot) hu).trans
    (mul_le_mul_of_nonneg_right huB (by positivity))

private theorem eventually_critical_scalar_small :
    ∀ᶠ r : ℝ in atTop,
      shiftCriticalCutoff r*(1/r+Real.sqrt (Real.pi/r)) ≤ 1/8 := by
  let B := shiftCriticalCutoff
  have H := tendsto_critical_weighted_early_ratios.1.const_mul (1+Real.sqrt Real.pi)
  simp only [mul_zero] at H
  have H' := (tendsto_order.1 H).2 (1/8) (by norm_num)
  filter_upwards [eventually_ge_atTop (10^11:ℝ), H'] with r hr hsmall
  have hrp : 0 < r := by norm_num at hr; linarith
  have hr₁ : 1 ≤ r := by norm_num at hr; linarith
  have hb : 1 ≤ B r := by
    have hh := (shiftCriticalCutoff_large_rank_bounds hr).1
    dsimp [B]
    linarith
  have hbr : B r ≤ Real.exp (B r)*(B r)^6 := by
    have hOne := Real.one_le_exp (by linarith : 0 ≤ B r)
    have hPow : B r ≤ (B r)^6 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hb (show 1 ≤ (6:ℕ) by decide))
    exact hPow.trans (le_mul_of_one_le_left (by positivity) hOne)
  have hsr : Real.sqrt (r/2) ≤ Real.sqrt r := Real.sqrt_le_sqrt (by linarith)
  have hrr : Real.sqrt r ≤ r := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨hrp.le, by nlinarith only [mul_nonneg hrp.le (sub_nonneg.mpr hr₁)]⟩
  have hrp' : 0 < Real.sqrt (r/2) := Real.sqrt_pos.mpr (by positivity)
  have h1 := one_div_le_one_div_of_le hrp' (hsr.trans hrr)
  have h2 := div_le_div_of_nonneg_left (Real.sqrt_nonneg Real.pi) hrp' hsr
  calc
    _ ≤ B r*((1+Real.sqrt Real.pi)/Real.sqrt (r/2)) := by
      rw [Real.sqrt_div Real.pi_nonneg, add_div]
      exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by linarith)
    _ ≤ Real.exp (B r)*(B r)^6*((1+Real.sqrt Real.pi)/Real.sqrt (r/2)) :=
      mul_le_mul_of_nonneg_right hbr (by positivity)
    _ = _ := by
      show _ = ((1+Real.sqrt Real.pi)*(Real.exp (B r)*(B r)^6/Real.sqrt (r/2)))
      ring
    _ ≤ _ := hsmall.le

private theorem earlier_envelope_mono {a B X Y : ℝ} (ha : 0 < a) (hB : 0 < B)
    (hX : 0 < X) (hXY : X ≤ Y) :
    let D := a/B
    4*(32*Real.sqrt (2*B)*Real.exp B/(D^3*Real.sqrt Y)) +
      2*Real.exp B*((16/D^2)*Real.exp (-D*Real.sqrt Y/32)) ≤
    4*(32*Real.sqrt (2*B)*Real.exp B/(D^3*Real.sqrt X)) +
      2*Real.exp B*((16/D^2)*Real.exp (-D*Real.sqrt X/32)) := by
  intro D
  have hD : 0 < D := by dsimp [D]; positivity
  have hS := Real.sqrt_le_sqrt hXY
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hS (by positivity))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_left hS hD.le]

/-- Genuine full-theta and first-mode prefix log-Wronskians have a
uniform weighted error at the exact shared spatial cutoff. This covers
the full family used before omitting one column, and makes no claim yet
about the canonical integral representation of the omitted minor. -/
theorem eventually_weighted_fullTheta_prefix_logWronskians_le :
    ∀ᶠ r : ℕ in atTop, ∀ p L : ℕ, p ≤ r → r ≤ L →
      ∃ U : ℕ → ℝ, (∀ i, 0 ≤ U i) ∧
        (∑ i ∈ Finset.range p, ((p-i:ℕ):ℝ) * U i) ≤ 26000 ∧
        ∀ i < p, ∀ u : ℝ, 0 < u → u ≤ shiftCriticalCutoff r →
          (∀ n : ℕ, 0 < n → u ≠ thetaKnot n) →
          |Real.log (shiftedMomentWronskian L (i+1) u) -
            Real.log (modelTailWeightWronskian L (i+1) u)| ≤ U i := by
  let a := thetaKnot 2
  have ha : 0 < a := thetaKnot_two_pos
  let F₁ : ℝ := (1+2/a)^2*(256/a^3)
  let F₂ : ℝ := (1+2/a)^2*(65536/a^4)
  have ih := (tendsto_critical_weighted_early_ratios.1.const_mul F₁).add
    (tendsto_critical_weighted_early_ratios.2.const_mul F₂)
  simp only [mul_zero, add_zero] at ih
  have hsml := (tendsto_order.1 ih).2 1 zero_lt_one
  have hroot : 1/Real.sqrt 2 ≤ 3/4 := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : 0 < (2:ℝ)))).mpr
    have Hs : (4/3:ℝ) ≤ Real.sqrt 2 := by
      apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hcast.eventually hsml, hcast.eventually eventually_critical_scalar_small,
      hcast.eventually (eventually_ge_atTop (10^11:ℝ)), eventually_shiftCriticalMargin (1/8) (by norm_num)]
    with r hsmall hcorr hr hmargin p L hpr hrL
  let B := shiftCriticalCutoff r
  let X : ℝ := (r:ℝ)/2
  let D := a/B
  let A := 4*(32*Real.sqrt (2*B)*Real.exp B/(D^3*Real.sqrt X)) +
    2*Real.exp B*((16/D^2)*Real.exp (-D*Real.sqrt X/32))
  let U (i : ℕ) := 1024*Real.exp (-(1/4:ℝ)*((L-(i+1):ℕ):ℝ)) +
        (16*A)*Real.exp (-(D/2)*((L-(i+1):ℕ):ℝ))
  have hB : 1 ≤ B := by
    have h := (shiftCriticalCutoff_large_rank_bounds hr).1
    dsimp [B]
    linarith
  have hre : (10^11:ℝ) ≤ (r:ℝ) := hr
  have hR : 0 < (r:ℝ) := (by norm_num : (0:ℝ) < 10^11).trans_le hre
  have hr₂ : 2 ≤ r := by
    exact_mod_cast ((by norm_num : (2:ℝ) ≤ 10^11).trans hre)
  have hX : 0 < X := by dsimp [X]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have huw : A*(1+1/(D/2))^2 ≤ 1 :=
    (earlier_weighted_prefix_cap ha hB hX).trans hsmall.le
  refine ⟨U, (fun _ => by dsimp [U]; positivity), ?_, ?_⟩
  · have hsum := weighted_logErrors_le (hpr.trans hrL) U
      (A := 16*A) (J := 1024) (by positivity) (by norm_num) hD (fun _ _ => le_rfl)
    calc
      _ ≤ 25*1024+16*A*(1+1/(D/2))^2 := hsum
      _ = 25*1024+16*(A*(1+1/(D/2))^2) := by ring
      _ ≤ _ := by linarith only [huw]
  · intro i hi u hu huB hKnot
    let E := |Real.log (shiftedMomentWronskian L (i+1) u) -
          Real.log (modelTailWeightWronskian L (i+1) u)|
    let k := i+1
    let M := L+k-2
    let g : ℕ := L-k
    let K := lastActiveTheta u
    let G := 1+u/((M:ℝ)+1)*(1+Real.sqrt (Real.pi*((M:ℝ)+1)))
    let C := 4*(32*Real.sqrt (2*B)*Real.exp B/(D^3*Real.sqrt M)) +
      2*Real.exp B*((16/D^2)*Real.exp (-D*Real.sqrt M/32))
    have hkr : k ≤ r := by dsimp [k]; omega
    have hkL : k ≤ L := hkr.trans hrL
    have hM : 0 < M := by dsimp [M,k]; omega
    have hMr : r-1 ≤ M := by dsimp [M,k]; omega
    have hdim : 2*(k-1) ≤ M := by dsimp [M]; omega
    have hg : M-2*(k-1) = g := by dsimp [M,k,g]; omega
    have hMr' : (r:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast (show r ≤ M+1 by omega)
    have hXM : X ≤ (M:ℝ) := by
      have hR2 : (2:ℝ) ≤ r := by exact_mod_cast hr₂
      dsimp [X]
      linarith
    have hC : C ≤ A := earlier_envelope_mono ha (by linarith) hX hXM
    have hG : G ≤ 2 := by
      dsimp [G]
      have h := (correction_scalar_uniform hR hMr' hu.le huB).trans hcorr
      linarith
    have hG₀ : 0 ≤ G := by dsimp [G]; positivity
    have hNorm₀ : ‖correctedShiftCore M k u 0 - shiftSignMatrix k‖ ≤ 7/8 := by
      rw [← shiftCore_zero M k (by omega)]
      have hbase := norm_correctedShiftCore_sub_le_uniform hdim hR hMr' hu.le huB
        (d := 0) le_rfl zero_le_one
      refine hbase.trans ((mul_le_mul_of_nonneg_right hcorr (norm_nonneg _)).trans ?_)
      exact (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 1/8)
        (norm_shiftCore_le_one (d := 0) le_rfl zero_le_one hdim)).trans (by norm_num)
    have hNorm₁ : ‖summedCorrectedShiftCore M k u - shiftSignMatrix k‖ ≤ 7/8 := by
      have h := hmargin M k hMr hkr hdim u hu huB
      linarith only [h, hroot]
    have h := shiftedWeightWronskian_log_abs_le_shiftEnvelope hkL hM hu huB hKnot
      (ρ := 7/8) (by norm_num) hNorm₀ hNorm₁
    change E ≤ (1-(7/8:ℝ))⁻¹*(if 2 ≤ K then G*(64*Real.exp (-(↑(M-2*(k-1)):ℝ)/4)/
      Real.sqrt (K:ℝ) + Real.exp (-D*(↑(M-2*(k-1)):ℝ)/2)*C) else 0) at h
    rw [hg] at h
    norm_num only [show (1-(7/8:ℝ))⁻¹ = 8 by norm_num] at h
    apply h.trans
    split_ifs with hK
    · have hrt : 1 ≤ Real.sqrt (K:ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ K by omega))
      have hair : 64*Real.exp (-(g:ℝ)/4)/Real.sqrt (K:ℝ) ≤
          64*Real.exp (-(g:ℝ)/4) := div_le_self (by positivity) hrt
      have hf : 0 ≤ 64*Real.exp (-(g:ℝ)/4) + Real.exp (-D*(g:ℝ)/2)*A := by positivity
      have hga := add_le_add hair (mul_le_mul_of_nonneg_left hC (Real.exp_nonneg (-D*(g:ℝ)/2)))
      calc
        _ ≤ 8*(2*(64*Real.exp (-(g:ℝ)/4) + Real.exp (-D*(g:ℝ)/2)*A)) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hga hG₀).trans (mul_le_mul_of_nonneg_right hG hf)) (by norm_num)
        _ = _ := by
          change _ = 1024*Real.exp (-(1/4:ℝ)*(g:ℝ)) +
            (16*A)*Real.exp (-(D/2)*(g:ℝ))
          rw [show -(g:ℝ)/4 = -(1/4:ℝ)*(g:ℝ) by ring,
            show -D*(g:ℝ)/2 = -(D/2)*(g:ℝ) by ring]
          ring
    · simpa only [mul_zero] using (show 0 ≤ U i by dsimp [U]; positivity)

/-- For the same common spatial cutoff, the full and model prefixes
have positive signs off knots, and across knots when the full prefix
has not yet used its last possibly discontinuous derivative. -/
theorem eventually_fullModel_prefix_pos :
    ∀ᶠ r : ℕ in atTop, ∀ L k : ℕ, r ≤ L → 1 ≤ k → k ≤ r →
      ∀ u : ℝ, 0 < u → u ≤ shiftCriticalCutoff r →
        0 < modelTailWeightWronskian L k u ∧
        ((k < L ∨ (∀ n : ℕ, 0 < n → u ≠ thetaKnot n)) →
          0 < shiftedMomentWronskian L k u) := by
  have hroot : 1/Real.sqrt 2 ≤ 3/4 := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : 0 < (2:ℝ)))).mpr
    have Hs : (4/3:ℝ) ≤ Real.sqrt 2 := by
      apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    linarith
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hcast.eventually eventually_critical_scalar_small, eventually_ge_atTop (2:ℕ),
    eventually_shiftCriticalMargin (1/8) (by norm_num)] with r hcorr hr hmargin L k hL hk hkr u hu huB
  let M := L+k-2
  have hMr : r-1 ≤ M := by dsimp [M]; omega
  have hdim : 2*(k-1) ≤ M := by dsimp [M]; omega
  have hMr' : (r:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast (show r ≤ M+1 by omega)
  have hR : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hModel : ‖correctedShiftCore M k u 0-shiftSignMatrix k‖ < 1 := by
    rw [← shiftCore_zero M k (by omega)]
    have hbase := norm_correctedShiftCore_sub_le_uniform hdim hR hMr' hu.le huB
      (d := 0) le_rfl zero_le_one
    have H := hbase.trans ((mul_le_mul_of_nonneg_right hcorr (norm_nonneg _)).trans
      (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 1/8)
        (norm_shiftCore_le_one (d := 0) le_rfl zero_le_one hdim)))
    linarith
  have hFull : ‖summedCorrectedShiftCore M k u-shiftSignMatrix k‖ < 1 := by
    have h := hmargin M k hMr hkr hdim u hu huB
    linarith only [h, hroot]
  refine ⟨modelTailWeightWronskian_pos_of_norm_margin (hkr.trans hL) hu hModel, ?_⟩
  rintro (hkL | hkn)
  · exact shiftedMomentWronskian_pos_at_knots_of_norm_margin hkL hdim hu hFull
  · exact shiftedMomentWronskian_pos_of_norm_margin (hkr.trans hL) hu hkn hFull

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.weighted_rank_deficit_exp_le
#print axioms Nuttall.LimitTwo.eventually_shiftCriticalCutoff_le_rpow
#print axioms Nuttall.LimitTwo.earlier_weighted_prefix_cap

#print axioms Nuttall.LimitTwo.tendsto_critical_weighted_early_ratios
#print axioms Nuttall.LimitTwo.weighted_logErrors_le

#print axioms Nuttall.LimitTwo.eventually_weighted_fullTheta_prefix_logWronskians_le

#print axioms Nuttall.LimitTwo.eventually_fullModel_prefix_pos
