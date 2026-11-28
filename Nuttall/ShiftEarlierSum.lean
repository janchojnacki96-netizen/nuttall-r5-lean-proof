import Nuttall.ShiftEarlierTerms
import Nuttall.ShiftCriticalSplit
import Nuttall.ShiftWeightSum
import Nuttall.ShiftEarlierQuantitative

namespace Nuttall

open scoped BigOperators Matrix.Norms.L2Operator

theorem lastActiveTheta_lt_exp (u : ℝ) :
    (lastActiveTheta u : ℝ) < Real.exp (2*u) := by
  apply Nat.lt_ceil.1
  have h : 0 < ⌈Real.exp (2*u)⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast Real.exp_pos (2*u))
  unfold lastActiveTheta
  omega

theorem thetaKnot_two_pos : 0 < thetaKnot 2 := by
  unfold thetaKnot
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem thetaKnot_two_div_le {u B : ℝ} (hu : 0 < u) (huB : u ≤ B)
    {n : ℕ} (hn : 2 ≤ n) :
    thetaKnot 2 / B ≤ thetaKnot n / u := by
  have hlog : Real.log 2 ≤ Real.log (n:ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  calc
    _ ≤ thetaKnot 2 / u := div_le_div_of_nonneg_left thetaKnot_two_pos.le hu huB
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hu.le
      unfold thetaKnot
      exact div_le_div_of_nonneg_right hlog (by norm_num)

/-- Explicit uniform majorant for the earlier positive shifts in the critical block. -/
noncomputable def shiftEarlierError (M k : ℕ) (B : ℝ) : ℝ :=
  4*(2*Real.sqrt (2*B)*Real.exp B/((thetaKnot 2/B)^2*Real.sqrt M)) +
    2*Real.exp B*((k:ℝ)*Real.exp (-(thetaKnot 2/B)*Real.sqrt M/16))

private theorem sum_earlier_inv_sqrt_le {K : ℕ} {B : ℝ}
    (hK : ((K-1:ℕ):ℝ) ≤ Real.exp (2*B)) :
    (∑ n ∈ Finset.Ico 2 K, 1/Real.sqrt (n:ℝ)) ≤ 2*Real.exp B := by
  calc
    _ ≤ ∑ m ∈ Finset.range (K-1), 1/Real.sqrt ((m:ℝ)+1) := by
      apply Finset.sum_le_sum_of_injOn (fun n : ℕ => n-1)
      · intro x hx y hy he
        change x-1 = y-1 at he
        have := (Finset.mem_Ico.mp hx).1
        have := (Finset.mem_Ico.mp hy).1
        omega
      · intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        apply Finset.mem_range.mpr
        change n-1 < K-1
        obtain ⟨hn₂, hnK⟩ := Finset.mem_Ico.mp hn
        omega
      · intro n hn
        have h : ((n-1:ℕ):ℝ)+1 = n := by
          rw [Nat.cast_sub (show 1 ≤ n by have := (Finset.mem_Ico.mp hn).1; omega),
            Nat.cast_one, sub_add_cancel]
        exact le_of_eq (by rw [h])
      · intro m _ _
        positivity
    _ ≤ 2*Real.sqrt (K-1:ℕ) := sum_inv_sqrt_succ_le _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (Real.sqrt_le_iff).2 ⟨Real.exp_nonneg _, ?_⟩
      rwa [← Real.exp_nat_mul, show (↑(2:ℕ):ℝ)*B = 2*B by norm_num]

theorem norm_earlier_shift_sum_le {M k : ℕ} (hM : 0 < M) (hk : 2*(k-1) ≤ M)
    {u B : ℝ} (hu : 0 < u) (huB : u ≤ B) :
    (∑ n ∈ Finset.Ico 2 (lastActiveTheta u),
      (Real.sqrt (n:ℝ))⁻¹ * ‖shiftCore M k (thetaKnot n/u)‖) ≤ shiftEarlierError M k B := by
  let K := lastActiveTheta u
  let D := thetaKnot 2/B
  let C := 2*Real.sqrt (2*B)*Real.exp B/(D^2*Real.sqrt M)
  let P := (k:ℝ)*Real.exp (-D*Real.sqrt M/16)
  have hB := hu.trans_le huB
  have hD : 0 < D := div_pos thetaKnot_two_pos hB
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hK : (K:ℝ) ≤ Real.exp (2*u) := (lastActiveTheta_lt_exp u).le
  have hb (n : ℕ) (hn : n ∈ Finset.Ico 2 K) :
      (Real.sqrt (n:ℝ))⁻¹ * ‖shiftCore M k (thetaKnot n/u)‖ ≤
        C*(1/Real.sqrt ((n:ℝ)*((K:ℝ)-n))) + P*(1/Real.sqrt (n:ℝ)) := by
    obtain ⟨hn₂, hnK⟩ := Finset.mem_Ico.mp hn
    let d := thetaKnot n/u
    have hd : D ≤ d := thetaKnot_two_div_le hu huB hn₂
    have hd₁ : d < 1 := (activeTheta_shiftFraction hu (by
      rw [activeThetaIndices_eq_Icc]
      exact Finset.mem_Icc.mpr ⟨by omega, hnK.le⟩)).2
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hgap' : (0:ℝ) < (K:ℝ)-n := sub_pos.2 (by exact_mod_cast hnK)
    have hgap := shiftKnot_gap_lower hu huB (show 0 < n by omega) hnK.le hK
    have hv : Real.sqrt ((K:ℝ)-n)/(Real.sqrt (2*B)*Real.exp B) ≤ Real.sqrt (1-d) := by
      have hh := Real.sqrt_le_sqrt hgap
      rw [Real.sqrt_div hgap'.le, Real.sqrt_mul (by positivity),
        show Real.exp (2*B) = (Real.exp B)^2 by rw [← Real.exp_nat_mul]; norm_num,
        Real.sqrt_sq (Real.exp_nonneg _)] at hh
      exact hh
    let q := Real.sqrt (2*B)*Real.exp B
    have hq : 0 < q := by dsimp [q]; positivity
    have hv' : Real.sqrt ((K:ℝ)-n) ≤ Real.sqrt (1-d)*q := (div_le_iff₀ hq).1 hv
    have hds := pow_le_pow_left₀ hD.le hd 2
    have hden : D^2*Real.sqrt M*Real.sqrt ((K:ℝ)-n) ≤
        d^2*Real.sqrt (1-d)*Real.sqrt M*q := by
      calc
        _ ≤ (d^2*Real.sqrt M)*(Real.sqrt (1-d)*q) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hds (Real.sqrt_nonneg _)) hv'
            (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    have hdp : 0 < d := hD.trans_le hd
    have hdm : 0 < 1-d := sub_pos.2 hd₁
    have hcentral : 2/(d^2*Real.sqrt (1-d)*Real.sqrt M) ≤ C/Real.sqrt ((K:ℝ)-n) := by
      rw [show C = 2*q/(D^2*Real.sqrt M) by dsimp [C, q]; ring]
      rw [div_div]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      linarith only [hden]
    have hout : (k:ℝ)*Real.exp (-d*Real.sqrt M/16) ≤ P := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply Real.exp_le_exp.2
      nlinarith only [mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg (M:ℝ))]
    have hnrm := (norm_shiftCore_le_earlierTerms hM (hD.trans_le hd) hd₁ hk).trans
      (add_le_add hcentral hout)
    apply (mul_le_mul_of_nonneg_left hnrm (by positivity)).trans_eq
    rw [Real.sqrt_mul hn'.le]
    ring
  have hweights : (∑ n ∈ Finset.Ico 2 K, 1/Real.sqrt ((n:ℝ)*((K:ℝ)-n))) ≤ 4 := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)).trans
      (sum_cross_inv_sqrt_le_four K)
    intro n hn
    obtain ⟨hn₂, hnK⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_Ico.mpr ⟨by omega, hnK⟩
  have hcount := sum_earlier_inv_sqrt_le ((show ((K-1:ℕ):ℝ) ≤ K by exact_mod_cast Nat.sub_le K 1).trans
    (hK.trans (Real.exp_le_exp.2 (by linarith : 2*u ≤ 2*B))))
  change (∑ n ∈ Finset.Ico 2 K, _) ≤ _
  calc
    _ ≤ (∑ n ∈ Finset.Ico 2 K, (C*(1/Real.sqrt ((n:ℝ)*((K:ℝ)-n))) + P*(1/Real.sqrt (n:ℝ)))) :=
      Finset.sum_le_sum hb
    _ ≤ C*4+P*(2*Real.exp B) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hweights hC) (mul_le_mul_of_nonneg_left hcount hP)
    _ = _ := by change C*4+P*(2*Real.exp B) = 4*C+2*Real.exp B*P; ring

/-- A finite bound on the norm distance, with no lower bound on the order
other than the dimension and the validity of the core estimate. -/
theorem norm_summedCorrectedShiftCore_sub_le_explicit {M k : ℕ}
    (hM : 0 < M) (hk : 2*(k-1) ≤ M) {r u B : ℝ} (hr : 0 < r)
    (hrM : r ≤ (M:ℝ)+1) (hu : 0 < u) (huB : u ≤ B) :
    let E := B*(1/r+Real.sqrt (Real.pi/r))
    ‖summedCorrectedShiftCore M k u-shiftSignMatrix k‖ ≤
      E+(1+E)*(1/Real.sqrt 2+shiftEarlierError M k B) := by
  have h := norm_summedCorrectedShiftCore_sub_le_split hk hr hrM hu huB
  have hB := hu.le.trans huB
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (norm_earlier_shift_sum_le hM hk hu huB))
      (by positivity)))

/-- The split at d=1/2 retains the sharper numerical coefficients of §4.2. -/
theorem norm_earlier_shift_sum_le_quantitative {M k : ℕ} {r u b : ℝ}
    (hr : 1 < r) (hrM : r-1 ≤ (M:ℝ)) (hkr : (k:ℝ) ≤ 2*r)
    (hk : 2*(k-1) ≤ M) (hu : 0 < u) (hub : u ≤ b) :
    (∑ n ∈ Finset.Ico 2 (lastActiveTheta u),
      (Real.sqrt (n:ℝ))⁻¹ * ‖shiftCore M k (thetaKnot n/u)‖) ≤
      shiftEarlierP r b + shiftEarlierQ r b + shiftEarlierD r b := by
  classical
  let K := lastActiveTheta u
  let I := Finset.Ico 2 K
  let d (n : ℕ) := thetaKnot n/u
  let low := I.filter fun n => d n ≤ 1/2
  let high := I.filter fun n => ¬ d n ≤ 1/2
  let v (n : ℕ) := 1/Real.sqrt (n:ℝ)
  let w (n : ℕ) := 1/Real.sqrt ((n:ℝ)*((K:ℝ)-n))
  let a := thetaKnot 2/b
  let L := 2/(a^2*Real.sqrt (r-1))
  let H := 6*(Real.sqrt (2*b)*Real.exp b)/Real.sqrt (r-1)
  let T := (2*r)*Real.exp (-shiftEarlierLambda r b)
  have hb := hu.trans_le hub
  have ha : 0 < a := div_pos thetaKnot_two_pos hb
  have hMr : 0 < (M:ℝ) := (sub_pos.2 hr).trans_le hrM
  have hM : 0 < M := by exact_mod_cast hMr
  have hs := Real.sqrt_le_sqrt hrM
  have hsr : 0 < Real.sqrt (r-1) := Real.sqrt_pos.2 (sub_pos.2 hr)
  have hK := (lastActiveTheta_lt_exp u).le
  have hKb : ((K-1:ℕ):ℝ) ≤ Real.exp (2*b) :=
    (show ((K-1:ℕ):ℝ) ≤ K by exact_mod_cast Nat.sub_le K 1).trans
      (hK.trans (Real.exp_le_exp.2 (by linarith)))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hpoint (n : ℕ) (hn : n ∈ I) :
      v n * ‖shiftCore M k (d n)‖ ≤
        (if d n ≤ 1/2 then L*v n else H*w n) + T*v n := by
    obtain ⟨hn₂, hnK⟩ := Finset.mem_Ico.mp hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hg : 0 < (K:ℝ)-n := sub_pos.2 (by exact_mod_cast hnK)
    have hd := thetaKnot_two_div_le hu hub hn₂
    have hdp := ha.trans_le hd
    have hd₁ : d n < 1 := (activeTheta_shiftFraction hu (by
      rw [activeThetaIndices_eq_Icc]
      exact Finset.mem_Icc.mpr ⟨by omega, hnK.le⟩)).2
    have hdiff : 0 < 1-d n := sub_pos.2 hd₁
    let N := (1-(shiftScale (d n))^2)*shiftCosine (d n)*(d n)
    have htail : (k:ℝ)*Real.exp (-(d n)*Real.sqrt M/16) ≤ T := by
      apply mul_le_mul hkr _ (Real.exp_nonneg _) (by linarith)
      apply Real.exp_le_exp.2
      have hh := mul_le_mul hd hs hsr.le hdp.le
      change _ ≤ -shiftEarlierLambda r b
      unfold shiftEarlierLambda
      change thetaKnot 2 / b * Real.sqrt (r-1) ≤ d n * Real.sqrt M at hh
      calc
        _ ≤ -(thetaKnot 2/b*Real.sqrt (r-1))/16 :=
          div_le_div_of_nonneg_right (by linarith only [hh]) (by norm_num)
        _ = _ := by ring
    have hbase := norm_shiftCore_le_eq_shift hM hdp hd₁ hk
    have hcases := shiftCentral_denominator_split hdp hd₁
    by_cases hlow : d n ≤ 1/2
    · rw [if_pos hlow]
      have hden : a^2*Real.sqrt (r-1) ≤ N*Real.sqrt M :=
        mul_le_mul ((pow_le_pow_left₀ ha.le hd 2).trans (hcases.1 hlow))
          hs hsr.le ((sq_nonneg _).trans (hcases.1 hlow))
      have hc : 2/(N*Real.sqrt M) ≤ L :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      have hv := mul_le_mul_of_nonneg_left (hbase.trans (add_le_add hc htail))
        (show 0 ≤ v n by dsimp [v]; positivity)
      exact hv.trans_eq (by ring)
    · rw [if_neg hlow]
      have hgap := shiftKnot_gap_lower hu hub (show 0 < n by omega) hnK.le hK
      let q := Real.sqrt (2*b)*Real.exp b
      have hq : 0 < q := by dsimp [q]; positivity
      have hroot : Real.sqrt ((K:ℝ)-n)/q ≤ Real.sqrt (1-d n) := by
        have h := Real.sqrt_le_sqrt hgap
        rw [Real.sqrt_div hg.le, Real.sqrt_mul (by positivity),
          show Real.exp (2*b) = (Real.exp b)^2 by rw [← Real.exp_nat_mul]; norm_num,
          Real.sqrt_sq (Real.exp_nonneg _)] at h
        exact h
      have hl : Real.sqrt ((K:ℝ)-n) ≤ 3*N*q := by
        apply ((div_le_iff₀ hq).1 hroot).trans
        apply mul_le_mul_of_nonneg_right _ hq.le
        have := hcases.2 (lt_of_not_ge hlow)
        linarith only [this]
      have hN : 0 < N := (by positivity : 0 < Real.sqrt (1-d n)/3).trans_le
        (hcases.2 (lt_of_not_ge hlow))
      have hden : Real.sqrt (r-1)*Real.sqrt ((K:ℝ)-n) ≤
          3*q*(N*Real.sqrt M) := by
        calc
          _ ≤ Real.sqrt M*(3*N*q) :=
            mul_le_mul hs hl (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = _ := by ring
      have hc : 2/(N*Real.sqrt M) ≤ H/Real.sqrt ((K:ℝ)-n) := by
        change _ ≤ (6*q/Real.sqrt (r-1))/Real.sqrt ((K:ℝ)-n)
        rw [div_div]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        linear_combination 2*hden
      have hv := mul_le_mul_of_nonneg_left (hbase.trans (add_le_add hc htail))
        (show 0 ≤ v n by dsimp [v]; positivity)
      apply hv.trans_eq
      dsimp [v, w]
      rw [Real.sqrt_mul hn'.le]
      ring
  have hlow : (∑ n ∈ low, v n) ≤ 2*Real.exp (b/2) := by
    let J := ⌊Real.exp u⌋₊ + 1
    have hJ : ((J-1:ℕ):ℝ) ≤ Real.exp (2*(b/2)) := by
      dsimp [J]
      rw [show 2*(b/2) = b by ring]
      exact (Nat.floor_le (Real.exp_nonneg _)).trans (Real.exp_le_exp.2 hub)
    apply (Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)).trans
      (sum_earlier_inv_sqrt_le hJ)
    intro n hn
    obtain ⟨hn, hn'⟩ := Finset.mem_filter.mp hn
    have hkn : Real.log (n:ℝ) ≤ u := by
      have h := (div_le_iff₀ hu).1 hn'
      unfold thetaKnot at h
      linarith only [h]
    have hn₁ : (0:ℝ) < n := by
      exact_mod_cast (show 0 < n by have := (Finset.mem_Ico.mp hn).1; omega)
    have hnJ := Nat.le_floor ((Real.log_le_iff_le_exp hn₁).1 hkn)
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hn).1, Nat.lt_succ_of_le hnJ⟩
  have hhigh : (∑ n ∈ high, w n) ≤ 4 := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)).trans
      (sum_cross_inv_sqrt_le_four K)
    intro n hn
    obtain ⟨hn₂, hnK⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_Ico.mpr ⟨by omega, hnK⟩
  have hV := sum_earlier_inv_sqrt_le hKb
  simp_rw [← one_div]
  change (∑ n ∈ I, v n * ‖shiftCore M k (d n)‖) ≤ _
  calc
    _ ≤ ∑ n ∈ I, ((if d n ≤ 1/2 then L*v n else H*w n) + T*v n) :=
      Finset.sum_le_sum hpoint
    _ = L*(∑ n ∈ low, v n)+H*(∑ n ∈ high, w n)+T*(∑ n ∈ I, v n) := by
      simp only [Finset.mul_sum]
      dsimp only [low, high]
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n _
      by_cases h : d n ≤ 1/2 <;>
        simp only [h, not_true_eq_false, not_false_eq_true, if_true, if_false, add_zero, zero_add]
    _ ≤ L*(2*Real.exp (b/2))+H*4+T*(2*Real.exp b) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hlow hL)
        (mul_le_mul_of_nonneg_left hhigh hH)) (mul_le_mul_of_nonneg_left hV hT)
    _ = _ := by
      unfold shiftEarlierP shiftEarlierQ shiftEarlierD L H T a
      field_simp [thetaKnot_two_pos.ne', hb.ne', hsr.ne']
      <;> ring

#print axioms norm_earlier_shift_sum_le_quantitative

#print axioms norm_earlier_shift_sum_le
#print axioms norm_summedCorrectedShiftCore_sub_le_explicit

end Nuttall
