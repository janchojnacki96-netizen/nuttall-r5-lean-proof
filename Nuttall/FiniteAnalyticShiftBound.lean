import Nuttall.FiniteScalarFirstNormTable
import Nuttall.ShiftEarlierSum

namespace Nuttall

open scoped BigOperators Matrix.Norms.L2Operator

private noncomputable def centralFactor (d : ℝ) : ℝ :=
  (1+d)/(2*d^2*Real.sqrt (1-d^2))

private theorem centralFactor_le_of_interval {x y c d : ℝ}
    (hx : 0 < x) (hxd : x ≤ d) (hdy : d ≤ y)
    (hc : 0 < c) (hc₂ : c^2 ≤ 1-y^2) :
    centralFactor d ≤ (1+y)/(2*x^2*c) := by
  have hd := hx.trans_le hxd
  have hsq := pow_le_pow_left₀ hd.le hdy 2
  have hroot : c ≤ Real.sqrt (1-d^2) :=
    (Real.le_sqrt hc.le (by linarith only [hc₂, hsq, sq_nonneg c])).2
      (hc₂.trans (by linarith only [hsq]))
  unfold centralFactor
  apply (div_le_div_of_nonneg_right (by linarith : 1+d ≤ 1+y) (by positivity)).trans
  apply div_le_div_of_nonneg_left (by linarith) (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxd 2)
    (by norm_num)) hroot hc.le (by positivity)

private theorem centralFactor_high_le {d : ℝ} (hd : 82/100 < d) (hd₁ : d < 1) :
    centralFactor d ≤ (71/100)/((82/100)^2*Real.sqrt (1-d)) := by
  have hd₀ : 0 < d := (by norm_num : (0:ℝ) < 82/100).trans hd
  have hp : 0 < 1+d := by positivity
  have hn : 0 < 1-d := by linarith
  have he : Real.sqrt (1-d^2) = Real.sqrt (1+d)*Real.sqrt (1-d) := by
    rw [← Real.sqrt_mul hp.le]
    congr 1
    ring
  have hm : Real.sqrt (1+d) ≤ 142/100 :=
    (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
  unfold centralFactor
  rw [he, show (1+d)/(2*d^2*(Real.sqrt (1+d)*Real.sqrt (1-d))) =
      (Real.sqrt (1+d)/2)/(d^2*Real.sqrt (1-d)) by
    field_simp [(Real.sqrt_pos.2 hp).ne', (Real.sqrt_pos.2 hn).ne', hd₀.ne']
    nlinarith only [Real.sq_sqrt hp.le]]
  refine (div_le_div_of_nonneg_right (by linarith only [hm] :
    Real.sqrt (1+d)/2 ≤ 71/100) (by positivity)).trans ?_
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hd.le 2)
    (Real.sqrt_nonneg _)

private theorem shift_correction_root_le_inv {d : ℝ} (hd : 0 < d) (hd₁ : d < 1) :
    let s := shiftScale d
    Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2) ≤ 1/d := by
  refine (Real.sqrt_le_iff).2 ⟨by positivity, (scalarNormBin_correction_sq hd le_rfl hd₁.le).trans ?_⟩
  have hc₁ : (1-d)^2*(1+d) ≤ 1 := by
    rw [show (1-d)^2*(1+d) = (1-d)*(1-d^2) by ring]
    have hs : 0 ≤ 1-d^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hd₁.le) (by positivity : 0 ≤ 1+d)]
    simpa only [one_mul] using mul_le_mul (show 1-d ≤ 1 by linarith)
      (show 1-d^2 ≤ 1 by nlinarith) hs (by norm_num : (0:ℝ) ≤ 1)
  have hc₂ : (1-d)*(1+d) ≤ 1 := by nlinarith
  calc
    _ ≤ 1/(8*d)+1/(4*d^2) := add_le_add
      (div_le_div_of_nonneg_right hc₁ (by positivity))
      (div_le_div_of_nonneg_right hc₂ (by positivity))
    _ ≤ (1/d)^2 := by
      have hh : 1/(8*d) ≤ 1/(8*d^2) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith only [mul_nonneg hd.le (sub_nonneg.mpr hd₁.le)]
      refine (add_le_add hh le_rfl).trans ?_
      field_simp [hd.ne']
      norm_num

private theorem norm_finiteAnalyticShift_smallDeficit {M k R : ℕ} {u d : ℝ}
    (hR : 0 < R) (hM : R+320800 ≤ M) (hk : 2*(k-1) ≤ M)
    (hu : 0 ≤ u) (hd : 0 < d) (hd₁ : d < 1) :
    ‖realMatrixSymmetricPart (correctedShiftCore M k u d * shiftSignMatrix k)‖ ≤
      ((887/1000)/Real.sqrt (R:ℝ))*centralFactor d+
      2*shiftScale d^400+2*u/((M:ℝ)+1)*(1/d) := by
  let V : ℝ := (M:ℝ)-2*400-2*400^2
  let A : ℝ := (887/1000)/(shiftCosine d*d*Real.sqrt (R:ℝ))
  let s := shiftScale d
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  have hMV : (R:ℝ) ≤ V := by
    have h := (show (R:ℝ)+320800 ≤ M by exact_mod_cast hM)
    norm_num [V] at *
    linarith only [h]
  have hV : 0 < V := hR'.trans_le hMV
  have hc : 0 < shiftCosine d := by
    unfold shiftCosine
    exact Real.sqrt_pos.2 (by nlinarith only [mul_pos (sub_pos.2 hd₁) (by linarith : 0 < 1+d)])
  have hs : 0 ≤ s := (shiftScale_pos hd.le hd₁).le
  have hs₁ : s < 1 := (shiftScale_le_exp_neg hd.le hd₁.le).trans_lt
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd))
  have hs₄ : 0 < 1-s^4 := sub_pos.2
    (by simpa only [one_pow] using pow_lt_pow_left₀ hs₁ hs (by decide : (4:ℕ) ≠ 0))
  have he (i j : Fin k) (hi : (M:ℝ)/2-i.val ≤ 400) (hj : (M:ℝ)/2-j.val ≤ 400) :
      |shiftReflectionPower M k d i j| ≤ A :=
    (abs_shiftReflectionPower_entry_scalar_central hd hd₁ hk i j hi hj hV).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMV) (by positivity)))
  have hnorm := norm_scalarCorrected_fine_le hk hu hd hd₁ (show 0 ≤ A by positivity) he
  have hpow : shiftScale d^(400:ℝ) = shiftScale d^(400:ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (shiftScale d) 400
  dsimp only at hnorm
  rw [hpow] at hnorm
  apply hnorm.trans
  have hbase : A/(1-s^4) ≤ ((887/1000)/Real.sqrt (R:ℝ))*centralFactor d := by
    rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_left (scalarNormBin_parity_denominator hd le_rfl hd₁.le)
      (by positivity : 0 ≤ A)).trans ?_
    have hfac : (1+d)^2 ≤ 2*(1+d) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hd₁.le) (by positivity : 0 ≤ 1+d)]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfac (by positivity))
      (by positivity : 0 ≤ A)).trans_eq ?_
    change A*(2*(1+d)/(4*d)) = ((887/1000)/Real.sqrt (R:ℝ))*centralFactor d
    unfold A centralFactor shiftCosine
    have hroot : 0 < Real.sqrt (1-d^2) := hc
    field_simp [hroot.ne', hd.ne', (Real.sqrt_pos.2 hR').ne']
    ring
  have hcorr :
      (2*u/((M:ℝ)+1))*s^(M-2*(k-1))*
        Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2) ≤
          (2*u/((M:ℝ)+1))*(1/d) := by
    calc
      _ ≤ (2*u/((M:ℝ)+1))*1*(1/d) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hs hs₁.le) (by positivity))
          (shift_correction_root_le_inv hd hd₁) (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by rw [mul_one]
  exact add_le_add (add_le_add hbase le_rfl) hcorr

private theorem shiftScale_pow_400_le {b d : ℝ} (hb : 0 < b) (hb₇ : b ≤ 7)
    (hd : (173/500)/b ≤ d) (hd₁ : d < 1) : shiftScale d^400 ≤ 1/10^8 := by
  have hd₀ := (by positivity : 0 < (173/500:ℝ)/b).trans_le hd
  have h : (19:ℝ) ≤ 400*d := by
    have hlow : (173/500:ℝ)/7 ≤ (173/500)/b :=
      div_le_div_of_nonneg_left (by norm_num) hb hb₇
    linarith only [hlow.trans hd]
  have hbig : (10:ℝ)^8 ≤ Real.exp 19 := by
    rw [show Real.exp 19 = (Real.exp 1)^19 by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 19]
    exact (show (10:ℝ)^8 ≤ (27/10:ℝ)^19 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9]) 19)
  calc
    _ ≤ Real.exp (-d*(400:ℝ)) := shiftScale_pow_le_exp_neg hd₀.le hd₁.le 400
    _ ≤ Real.exp (-19) := Real.exp_le_exp.2 (by linarith)
    _ = 1/Real.exp 19 := by rw [Real.exp_neg, one_div]
    _ ≤ _ := one_div_le_one_div_of_le (by norm_num) hbig

private theorem finiteAnalyticCorrection_le {R : ℕ} {b : ℝ}
    (hR : 16405453 ≤ R) (hb₇ : b ≤ 7) :
    b*(1/(R:ℝ)+Real.sqrt (Real.pi/(R:ℝ))) ≤ 1/250 := by
  have hr : (16405453:ℝ) ≤ R := by exact_mod_cast hR
  have hpos : 0 < (R:ℝ) := by linarith
  have hrecip : 1/(R:ℝ) ≤ 1/10^7 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hroot : Real.sqrt (Real.pi/(R:ℝ)) ≤ 1/2000 := by
    refine (Real.sqrt_le_iff).2 ⟨by norm_num, ?_⟩
    apply (div_le_iff₀ hpos).2
    linarith only [hr, Real.pi_lt_d6]
  exact (mul_le_mul hb₇ (add_le_add hrecip hroot) (by positivity) (by norm_num)).trans
    (by norm_num)

private theorem finiteAnalytic_lastTerm_le {M k R K : ℕ} {u b d : ℝ}
    (hR : 16405453 ≤ R) (hrM : R ≤ M+1) (hk : 2*(k-1) ≤ M)
    (hK : 10000 ≤ K) (hu : 0 ≤ u) (hub : u ≤ b) (hb : b ≤ 7)
    (hd₀ : 0 ≤ d) (hd₁ : d < 1) :
    (1/Real.sqrt (K:ℝ))*
      ‖realMatrixSymmetricPart (correctedShiftCore M k u d * shiftSignMatrix k)‖ ≤
      (1+1/250)/100 := by
  have hRpos : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hrM' : (R:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast hrM
  have hcomp : 1+u*(1/((M:ℝ)+1)+Real.sqrt (Real.pi/((M:ℝ)+1))) ≤ 1+1/250 := by
    have hmono := add_le_add (one_div_le_one_div_of_le hRpos hrM')
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le hRpos hrM'))
    exact add_le_add le_rfl
      ((mul_le_mul hub hmono (by positivity) (hu.trans hub)).trans
        (finiteAnalyticCorrection_le hR hb))
  have hs : 0 ≤ shiftScale d := Real.sqrt_nonneg _
  have hs₁ : shiftScale d ≤ 1 := (shiftScale_le_exp_neg hd₀ hd₁.le).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd₀))
  have hn : ‖realMatrixSymmetricPart (correctedShiftCore M k u d * shiftSignMatrix k)‖ ≤
      1+1/250 :=
    (norm_scalarCorrected_coarse_le hk hu hd₀ hd₁).trans
      ((mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs hs₁)).trans hcomp)
  have hweight : 1/Real.sqrt (K:ℝ) ≤ 1/100 := by
    apply one_div_le_one_div_of_le (by norm_num)
    apply (Real.le_sqrt (by norm_num) (by positivity)).2
    norm_num
    exact_mod_cast hK
  exact (mul_le_mul hweight hn (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem sum_weight_of_thetaKnot_le {u a b : ℝ} (hu : 0 < u) (hub : u ≤ b)
    (ha : 0 ≤ a) (K : ℕ) :
    by
      classical
      exact (∑ n ∈ (Finset.Ico 2 K).filter (fun n => thetaKnot n/u ≤ a),
        1/Real.sqrt (n:ℝ)) ≤ 2*Real.exp (a*b) := by
  classical
  let L := ⌊Real.exp (2*(a*b))⌋₊
  have hL : ((L+1-1:ℕ):ℝ) ≤ Real.exp (2*(a*b)) := by
    rw [Nat.add_sub_cancel]
    exact Nat.floor_le (Real.exp_nonneg _)
  apply (Finset.sum_le_sum_of_subset_of_nonneg
    (t := Finset.Ico 2 (L+1)) _ (fun _ _ _ => by positivity)).trans
    (sum_earlier_inv_sqrt_le hL)
  intro n hn
  obtain ⟨hnK, hnA⟩ := Finset.mem_filter.mp hn
  have hn₂ := (Finset.mem_Ico.mp hnK).1
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : Real.log (n:ℝ) ≤ 2*(a*b) := by
    have htheta := (div_le_iff₀ hu).1 hnA
    have hmul := mul_le_mul_of_nonneg_left hub ha
    unfold thetaKnot at htheta
    linarith only [htheta, hmul]
  exact Finset.mem_Ico.mpr ⟨hn₂, Nat.lt_succ_of_le
    (Nat.le_floor ((Real.log_le_iff_le_exp hn₀).mp hlog))⟩

noncomputable def finiteAnalyticEarlierBound (R b : ℝ) : ℝ :=
  let x := (173/500)/b
  ((887/1000)/Real.sqrt R)*
    (2*Real.exp ((35/100)*b)*(1+35/100)/(2*x^2*(93/100))+
     2*Real.exp ((60/100)*b)*(1+60/100)/(2*(35/100)^2*(80/100))+
     2*Real.exp ((82/100)*b)*(1+82/100)/(2*(60/100)^2*(57/100))+
     4*Real.sqrt (2*b)*Real.exp b*(71/100)/(82/100)^2)+
  2*Real.exp b*(2*(1/10^8)+(2*b/R)*(1/x))

private theorem norm_finiteAnalyticEarlierSum_le {R M k : ℕ} {u b : ℝ}
    (hR : 16405453 ≤ R) (hrM : R ≤ M+1)
    (hM : M-2*(k-1) < R/20 → R+320800 ≤ M)
    (hk : 2*(k-1) ≤ M) (hu : 0 < u) (hub : u ≤ b) (hb₇ : b ≤ 7) :
    (∑ n ∈ Finset.Ico 2 (lastActiveTheta u), (1/Real.sqrt (n:ℝ))*
      ‖realMatrixSymmetricPart (correctedShiftCore M k u (thetaKnot n/u) * shiftSignMatrix k)‖) ≤
      finiteAnalyticEarlierBound (R:ℝ) b := by
  classical
  let K := lastActiveTheta u
  let I := Finset.Ico 2 K
  let x := (173/500:ℝ)/b
  let a := (887/1000:ℝ)/Real.sqrt (R:ℝ)
  let C₁ := a*((1+35/100)/(2*x^2*(93/100)))
  let C₂ := a*((1+60/100)/(2*(35/100)^2*(80/100)))
  let C₃ := a*((1+82/100)/(2*(60/100)^2*(57/100)))
  let C₄ := a*(71/100)/(82/100)^2*(Real.sqrt (2*b)*Real.exp b)
  let F := 2*(1/10^8)+(2*b/(R:ℝ))*(1/x)
  let d (n : ℕ) := thetaKnot n/u
  let w (n : ℕ) := 1/Real.sqrt (n:ℝ)
  let z (n : ℕ) := 1/Real.sqrt ((n:ℝ)*((K:ℝ)-n))
  let wBelow (q : ℝ) (n : ℕ) := if d n ≤ q then w n else 0
  have hb := hu.trans_le hub
  have hR' : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hx : 0 < x := by unfold x; positivity
  have ha : 0 ≤ a := by unfold a; positivity
  have hN : (R:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast hrM
  have hE := finiteAnalyticCorrection_le hR hb₇
  have hfar (n : ℕ) (hxD : x ≤ d n) (hd₁ : d n < 1) :
      shiftScale (d n)^400 ≤ 1/10^8 := shiftScale_pow_400_le hb hb₇ hxD hd₁
  have hpoint (n : ℕ) (hn : n ∈ I) :
      w n*‖realMatrixSymmetricPart (correctedShiftCore M k u (d n)*shiftSignMatrix k)‖ ≤
        C₁*wBelow (35/100) n+C₂*wBelow (60/100) n+C₃*wBelow (82/100) n+C₄*z n+F*w n := by
    obtain ⟨hn₂, hnK⟩ := Finset.mem_Ico.mp hn
    have hq : thetaKnot 2/b ≤ d n := thetaKnot_two_div_le hu hub hn₂
    have ha₂ : (173/500:ℝ) ≤ thetaKnot 2 := by linarith only [shiftEarlier_thetaKnot_two_lower]
    have hxD : x ≤ d n := (div_le_div_of_nonneg_right ha₂ hb.le).trans hq
    have hd := hx.trans_le hxD
    have hd₁ : d n < 1 := (activeTheta_shiftFraction hu (by
      rw [activeThetaIndices_eq_Icc]
      exact Finset.mem_Icc.mpr ⟨by omega, hnK.le⟩)).2
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hg : 0 < (K:ℝ)-n := sub_pos.2 (by exact_mod_cast hnK)
    have hw : 0 ≤ w n := by unfold w; positivity
    have hZ : 0 ≤ z n := by unfold z; positivity
    have hC₁ : 0 ≤ C₁ := by unfold C₁; positivity
    have hC₂ : 0 ≤ C₂ := by unfold C₂; positivity
    have hC₃ : 0 ≤ C₃ := by unfold C₃; positivity
    have hC₄ : 0 ≤ C₄ := by unfold C₄; positivity
    have hwb (q : ℝ) : 0 ≤ wBelow q n := by unfold wBelow; split <;> positivity
    have hrest :
        2*shiftScale (d n)^400+2*u/((M:ℝ)+1)*(1/d n) ≤ F := by
      unfold F
      apply add_le_add (mul_le_mul_of_nonneg_left (hfar n hxD hd₁) (by norm_num))
      have hbu : 2*u/((M:ℝ)+1) ≤ 2*b/(R:ℝ) :=
        (div_le_div_of_nonneg_right (by linarith only [hub] : 2*u ≤ 2*b) (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) hR' hN)
      exact mul_le_mul hbu (one_div_le_one_div_of_le hx hxD) (by positivity) (by positivity)
    by_cases hdef : M-2*(k-1) < R/20
    · have hlocal := norm_finiteAnalyticShift_smallDeficit (show 0 < R by omega) (hM hdef) hk hu.le hd hd₁
      have hnorm :
          ‖realMatrixSymmetricPart (correctedShiftCore M k u (d n)*shiftSignMatrix k)‖ ≤
            a*centralFactor (d n)+F := by
        apply hlocal.trans
        linarith only [hrest]
      apply (mul_le_mul_of_nonneg_left hnorm hw).trans
      rw [mul_add, mul_comm (w n) F]
      apply add_le_add _ le_rfl
      by_cases h₁ : d n ≤ 35/100
      · have h := centralFactor_le_of_interval hx hxD h₁ (by norm_num : (0:ℝ) < 93/100) (by norm_num)
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h ha) hw
        rw [show wBelow (35/100) n = w n from ite_eq_left h₁]
        have hm' : w n*(a*centralFactor (d n)) ≤ C₁*w n := by
          unfold C₁
          simpa only [mul_comm (w n)] using hm
        linarith only [hm', mul_nonneg hC₂ (hwb (60/100)), mul_nonneg hC₃ (hwb (82/100)),
          mul_nonneg hC₄ hZ]
      · by_cases h₂ : d n ≤ 60/100
        · have h := centralFactor_le_of_interval (by norm_num : (0:ℝ) < 35/100)
            (le_of_not_ge h₁) h₂ (by norm_num : (0:ℝ) < 80/100) (by norm_num)
          have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h ha) hw
          have hident : wBelow (60/100) n = w n := ite_eq_left h₂
          rw [hident]
          have hm' : w n*(a*centralFactor (d n)) ≤ C₂*w n := by
            unfold C₂
            simpa only [mul_comm (w n)] using hm
          linarith only [hm', mul_nonneg hC₁ (hwb (35/100)), mul_nonneg hC₃ (hwb (82/100)),
            mul_nonneg hC₄ hZ]
        · by_cases h₃ : d n ≤ 82/100
          · have h := centralFactor_le_of_interval (by norm_num : (0:ℝ) < 60/100)
              (le_of_not_ge h₂) h₃ (by norm_num : (0:ℝ) < 57/100) (by norm_num)
            have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h ha) hw
            have hident : wBelow (82/100) n = w n := ite_eq_left h₃
            rw [hident]
            have hm' : w n*(a*centralFactor (d n)) ≤ C₃*w n := by
              unfold C₃
              simpa only [mul_comm (w n)] using hm
            linarith only [hm', mul_nonneg hC₁ (hwb (35/100)), mul_nonneg hC₂ (hwb (60/100)),
              mul_nonneg hC₄ hZ]
          · have h := centralFactor_high_le (lt_of_not_ge h₃) hd₁
            have hgap := shiftKnot_gap_lower hu hub (show 0 < n by omega) hnK.le
              (lastActiveTheta_lt_exp u).le
            let q := Real.sqrt (2*b)*Real.exp b
            have hq₀ : 0 < q := by unfold q; positivity
            have hroot : Real.sqrt ((K:ℝ)-n)/q ≤ Real.sqrt (1-d n) := by
              have hv := Real.sqrt_le_sqrt hgap
              rw [Real.sqrt_div hg.le, Real.sqrt_mul (by positivity),
                show Real.exp (2*b) = (Real.exp b)^2 by rw [← Real.exp_nat_mul]; norm_num,
                Real.sqrt_sq (Real.exp_nonneg _)] at hv
              exact hv
            have hhi : centralFactor (d n) ≤ ((71/100)/(82/100)^2)*q/
                Real.sqrt ((K:ℝ)-n) := by
              refine h.trans ?_
              rw [← div_div]
              exact (div_le_div_of_nonneg_left (by norm_num)
                (div_pos (Real.sqrt_pos.2 hg) hq₀) hroot).trans_eq (by
                  rw [div_div_eq_mul_div])
            have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hhi ha) hw
            have hm' : w n*(a*centralFactor (d n)) ≤ C₄*z n := by
              refine hm.trans_eq ?_
              unfold w z C₄ q
              rw [Real.sqrt_mul hn'.le]
              field_simp [(Real.sqrt_pos.2 hn').ne', (Real.sqrt_pos.2 hg).ne']
            linarith only [hm', mul_nonneg hC₁ (hwb (35/100)), mul_nonneg hC₂ (hwb (60/100)),
              mul_nonneg hC₃ (hwb (82/100))]
    · have hh : 400 ≤ M-2*(k-1) := by omega
      have hs : 0 ≤ shiftScale (d n) := Real.sqrt_nonneg _
      have hs₁ : shiftScale (d n) ≤ 1 := (shiftScale_le_exp_neg hd.le hd₁.le).trans
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd.le))
      have hpow := (pow_le_pow_of_le_one hs hs₁ hh).trans (hfar n hxD hd₁)
      have hCoarse : 1+u*(1/((M:ℝ)+1)+Real.sqrt (Real.pi/((M:ℝ)+1))) ≤ 2 := by
        have hm := add_le_add (one_div_le_one_div_of_le hR' hN)
          (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le hR' hN))
        have huB := (mul_le_mul hub hm (by positivity) hb.le).trans hE
        linarith only [huB]
      have h := (norm_scalarCorrected_coarse_le hk hu.le hd.le hd₁).trans
        (mul_le_mul hCoarse hpow (pow_nonneg hs _) (by norm_num : (0:ℝ) ≤ 2))
      have hz : 0 ≤ (2*b/(R:ℝ))*(1/x) := by positivity
      have hF : (2:ℝ)*(1/10^8) ≤ F := le_add_of_nonneg_right hz
      have hm := mul_le_mul_of_nonneg_left (h.trans hF) hw
      nlinarith only [hm,mul_nonneg hC₁ (hwb (35/100)),mul_nonneg hC₂ (hwb (60/100)),
        mul_nonneg hC₃ (hwb (82/100)),mul_nonneg hC₄ hZ]
  have hsumW (q : ℝ) (hq : 0 ≤ q) : (∑ n ∈ I, wBelow q n) ≤ 2*Real.exp (q*b) := by
    rw [show (∑ n ∈ I, wBelow q n) = ∑ n ∈ I.filter (fun n => d n ≤ q), w n by
      rw [Finset.sum_filter]]
    exact sum_weight_of_thetaKnot_le hu hub hq K
  have hsumFlat : (∑ n ∈ I, w n) ≤ 2*Real.exp b := by
    apply sum_earlier_inv_sqrt_le
    have hp := ((lastActiveTheta_lt_exp u).le).trans (Real.exp_le_exp.2 (by linarith : 2*u ≤ 2*b))
    exact (show ((K-1:ℕ):ℝ) ≤ K by exact_mod_cast Nat.sub_le K 1).trans hp
  have hsumCross : (∑ n ∈ I, z n) ≤ 4 := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)).trans
      (sum_cross_inv_sqrt_le_four K)
    intro n hn
    obtain ⟨hn₂, hnK⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_Ico.mpr ⟨by omega, hnK⟩
  apply (Finset.sum_le_sum hpoint).trans
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left (hsumW (35/100) (by norm_num)) (show 0 ≤ C₁ by unfold C₁; positivity)
  have h₂ := mul_le_mul_of_nonneg_left (hsumW (60/100) (by norm_num)) (show 0 ≤ C₂ by unfold C₂; positivity)
  have h₃ := mul_le_mul_of_nonneg_left (hsumW (82/100) (by norm_num)) (show 0 ≤ C₃ by unfold C₃; positivity)
  have h₄ := mul_le_mul_of_nonneg_left hsumCross (show 0 ≤ C₄ by unfold C₄; positivity)
  have h₅ := mul_le_mul_of_nonneg_left hsumFlat (show 0 ≤ F by unfold F; positivity)
  refine (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅).trans_eq ?_
  unfold finiteAnalyticEarlierBound C₁ C₂ C₃ C₄ F a x
  ring

theorem finiteAnalytic_symmetric_margin {r R p k : ℕ} {u b : ℝ}
    (hR : 16405453 ≤ R) (hr : R ≤ r) (hk : 1 ≤ k) (hkp : k ≤ p) (hpr : p ≤ r)
    (hu : 0 < u) (hub : u ≤ b) (hb₇ : b ≤ 7) (hK : 10000 ≤ lastActiveTheta u)
    (hscore : 1/250+(1+1/250)/100+finiteAnalyticEarlierBound (R:ℝ) b < 1) :
    ‖realMatrixSymmetricPart
      (summedCorrectedShiftCore (2*r-p+k-2) k u * shiftSignMatrix k)-1‖ < 1 := by
  let M := 2*r-p+k-2
  let K := lastActiveTheta u
  let A := fun n : ℕ => realMatrixSymmetricPart
    (correctedShiftCore M k u (thetaKnot n/u)*shiftSignMatrix k)
  have hdim := scalarRankBlock_dimensions (show 1 ≤ R by omega) hr hk hkp hpr
  have hM : M-2*(k-1) < R/20 → R+320800 ≤ M := by
    intro hd
    have heq : M-2*(k-1) = 2*r-p-k := by dsimp [M]; omega
    have hmin := hdim.2.2.2.1 (heq ▸ hd)
    omega
  have hRpos : 0 < (R:ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hfirst : ‖A 1-1‖ ≤ 1/250 := by
    unfold A
    simp only [thetaKnot, Nat.cast_one, Real.log_one, zero_div]
    refine (norm_firstScalarCorrected_term_le hdim.2.1 hRpos
      (by exact_mod_cast hdim.1) hu.le hub).trans ?_
    have hs : Real.sqrt (Real.pi/(R:ℝ))/2 ≤ Real.sqrt (Real.pi/(R:ℝ)) := by
      linarith only [Real.sqrt_nonneg (Real.pi/(R:ℝ))]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) (hu.le.trans hub)).trans
      (finiteAnalyticCorrection_le hR hb₇)
  have hd := activeTheta_shiftFraction hu (n := K) (by
    rw [activeThetaIndices_eq_Icc]
    exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hlast := finiteAnalytic_lastTerm_le (M := M) (k := k) hR hdim.1 hdim.2.1
    hK hu.le hub hb₇ hd.1 hd.2
  have hearly := norm_finiteAnalyticEarlierSum_le hR hdim.1 hM hdim.2.1 hu hub hb₇
  have hset : Finset.Icc 2 K = insert K (Finset.Ico 2 K) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [summedCorrectedShiftCore, activeThetaIndices_eq_Icc]
  apply summedShiftCore_symmetric_margin_of_score (K := K) (by omega)
  change ‖A 1-1‖+(∑ n ∈ Finset.Icc 2 K, (1/Real.sqrt (n:ℝ))*‖A n‖) < 1
  rw [hset, Finset.sum_insert (by simp)]
  apply lt_of_le_of_lt _ hscore
  rw [add_assoc]
  exact add_le_add hfirst (add_le_add hlast hearly)

end Nuttall
