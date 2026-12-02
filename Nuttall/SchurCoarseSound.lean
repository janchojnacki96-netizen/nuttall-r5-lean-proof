import Nuttall.SchurCoarseReplay
import Nuttall.MiddleSchurCell
import Nuttall.SchurParityNormBins
import Nuttall.SchurCoarseDiagonal

namespace Nuttall

open Polynomial
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open ScalarNormParameters (D H)
open ScalarRankBlock (scalarLogBin logScale weightUnits)

attribute [local irreducible] scalarLogBin ScalarRankBlock.scalarLogBins weightUnits

theorem schur_windowWithLower_sound {R S K l vLo vHi : ℕ} {u : ℝ} {lower : Option ℤ}
    (hR : 0 < R) (hRl : R ≤ l+1) (hlS : l+1 ≤ S) (hl : 0 < l)
    (hK : 2 ≤ K) (hKhi : K ≤ 12835)
    (hu : 0 < u) (hactive : lastActiveTheta u = K)
    (hno : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n)
    (hvL : (vLo:ℝ) ≤ (logScale:ℝ)*(2*u)) (hvU : (logScale:ℝ)*(2*u) ≤ (vHi:ℝ))
    (hc : schurWindowCheckWithLower R S K vLo vHi (schurCoarseCache R) lower = true)
    (hSigned : ∀ s : ℤ, lower = some s → (s:ℝ)/D ≤
      ∑ n ∈ Finset.Icc 2 K, (Real.sqrt (n:ℝ))⁻¹*aeval ((thetaKnot n/u)^2) (shiftedLegendre l)) :
    0 < shiftedMomentWronskian (l+1) (l+1) u := by
  let T := schurCoarseCache R
  let A := schurBinWindowSup T vLo vHi
  let w (n : ℕ) := (Real.sqrt (n:ℝ))⁻¹
  let p (f : SchurBinUnits → ℕ) (n : ℕ) := (A f n:ℝ)/D
  let cap (f : SchurBinUnits → ℕ) := (schurSumUnits D K weightUnits (A f):ℝ)/D
  let B := schurCeilUnits D ((vHi:ℚ)/(2*(logScale:ℚ)))
  let C := schurWindowScoreWithLower R S K vLo vHi T lower
  have hD : 0 < D := by decide
  have hH : 0 < H := by decide
  simp only [schurWindowCheckWithLower,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hv₀,hbins⟩,hcheck⟩ := hc
  have hub : u ≤ (B:ℝ)/D := by
    have H := le_schurCeilUnits hD ((vHi:ℚ)/(2*(logScale:ℚ)))
    push_cast at H
    have H' : u ≤ (vHi:ℝ)/(2*(logScale:ℝ)) :=
      (le_div_iff₀ (by norm_num [logScale])).2 (by linarith only [hvU])
    exact H'.trans H
  have hw (n : ℕ) (hn : n ∈ Finset.Icc 2 K) :
      0 ≤ w n ∧ w n ≤ (weightUnits n:ℝ)/D :=
    ⟨by dsimp [w]; positivity,by simpa only [w,one_div] using
      ScalarRankBlock.weightUnits_bound (by have := (Finset.mem_Icc.mp hn).1; omega)⟩
  have hsum (f : SchurBinUnits → ℕ) :
      ∑ n ∈ Finset.Icc 2 K, w n*p f n ≤ cap f :=
    schur_weighted_sum_le_units hD _ _ w _ hw (fun _ _ => le_rfl)
  have hdata (n : ℕ) (hn : n ∈ Finset.Icc 2 K) :
      let d := thetaKnot n/u
      ∃ j : ℕ, 0 < j ∧ j < H ∧ (j:ℝ)/H ≤ d ∧ d ≤ ((j:ℝ)+1)/H ∧
        0 < d ∧ d < 1 ∧ ∀ f : SchurBinUnits → ℕ, (f (schurBinUnits R j):ℝ)/D ≤ p f n := by
    let d := thetaKnot n/u
    let j := ⌊(H:ℝ)*d⌋₊
    obtain ⟨hn₀,hnK⟩ := Finset.mem_Icc.mp hn
    have Hn := scalarLogBin_bounds
      (ScalarRankBlock.scalarLogBins_checked n (Finset.mem_Icc.mpr ⟨hn₀,by omega⟩)).2
    have hb := parityWindow_lookup_bounds (H:=H) (J:=logScale) (n:=n)
      (by decide) hH hv₀ hu (by omega) (by rwa [hactive]) Hn.1 Hn.2 hvL hvU
    have hjL := of_decide_eq_true (List.all_eq_true.mp hbins n (by rw [List.mem_range'_1]; omega))
    have hj₀ : 0 < j := hjL.trans_le hb.1
    have hjH : j < H := (hb.2.trans (min_le_left _ _)).trans_lt (by decide)
    have hd : 0 < d := div_pos
      (div_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) (by norm_num)) hu
    have hd₁ : d < 1 := (div_lt_one hu).2 ((thetaKnot_lt_iff n (by omega) u).2
      ((le_lastActiveTheta_iff (by omega : 0 < n) u).mp (by rwa [hactive])))
    have hHr : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
    have hjl : (j:ℝ)/H ≤ d := (div_le_iff₀ hHr).2 (by
      simpa only [mul_comm] using Nat.floor_le (mul_nonneg hHr.le hd.le))
    have hjh : d ≤ ((j:ℝ)+1)/H := (le_div_iff₀ hHr).2 (by
      simpa only [mul_comm] using (Nat.lt_floor_add_one ((H:ℝ)*d)).le)
    refine ⟨j,hj₀,hjH,hjl,hjh,hd,hd₁,fun f => ?_⟩
    have J : j ∈ Finset.Icc (schurIndexLo vHi n) (schurIndexHi vLo n) := Finset.mem_Icc.2 hb
    rw [← schurCoarseCache_get (R:=R) hjH]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.le_sup (f:=fun i => f (T[i]?.getD _)) J)
      (Nat.cast_nonneg _)
  have hL : 2*(R-1) ≤ 2*l := by omega
  have Htest := SchurScoreUnits.thresholds_of_check C hcheck
  have hdiag : -(cap SchurBinUnits.diagonal) ≤
      ∑ n ∈ Finset.Icc 2 K, w n*aeval ((thetaKnot n/u)^2) (shiftedLegendre l) := by
    refine (neg_le_neg (hsum SchurBinUnits.diagonal)).trans (schurSigned_lower_of_absolute_budget _ ?_)
    intro n hn
    obtain ⟨j,hj₀,hj,hjl,hjh,hd,hd₁,Hj⟩ := hdata n hn
    refine ⟨by dsimp [p]; positivity, (abs_schurCentralDiag_le_bin hj₀ hj hjl hjh hd hd₁ hL).trans ?_⟩
    have H := le_schurCeilUnits hD ((parityGaussianCachedUnit (parityLayerBinIndex H j (2*(R-1)) 0):ℚ)/parityGaussianScale)
    push_cast at H
    exact H.trans (Hj SchurBinUnits.diagonal)
  have hdiag' : (C.lowerLegendre:ℝ)/D ≤
      ∑ n ∈ Finset.Icc 2 K, w n*aeval ((thetaKnot n/u)^2) (shiftedLegendre l) := by
    cases lower with
    | none =>
      simpa only [C,schurWindowScoreWithLower,Option.getD,schurCoarseScore,Int.cast_neg,
        Int.cast_natCast,neg_div,cap,A] using hdiag
    | some s =>
      exact hSigned s rfl
  have hVC (n : ℕ) (hn : n ∈ Finset.Icc 2 K) :
      let d := thetaKnot n/u
      let s := shiftScale d
      Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2) ≤ p SchurBinUnits.correctionRoot n := by
    obtain ⟨j,hj₀,hj,hjl,hjh,hd,hd₁,Hj⟩ := hdata n hn
    exact (scalarNormBin_correction_of_check hD hH hj₀ hj hjl hd₁.le
      (parityCorrectionRoot_checked hH hj₀)).trans (Hj SchurBinUnits.correctionRoot)
  have hE : (∑ n ∈ Finset.Icc 2 K, let d := thetaKnot n/u; let s := shiftScale d
       w n*(2*u/((2:ℝ)*l+1))*Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2)) ≤
       (C.correction:ℝ)/D := by
    refine (le_trans ?_ (schur_correction_le_units (V:=schurSumUnits D K weightUnits (A SchurBinUnits.correctionRoot))
      hD hR hRl hu.le hub (hsum SchurBinUnits.correctionRoot)))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    let d := thetaKnot n/u
    let s := shiftScale d
    let V := Real.sqrt ((1-d)^2/(4*(1-s^2))+s^2/(1-s^2)^2)
    change w n*(2*u/((2:ℝ)*l+1))*V ≤ (2*u/((2:ℝ)*l+1))*(w n*p SchurBinUnits.correctionRoot n)
    calc
      _ = (2*u/((2:ℝ)*l+1))*(w n*V) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hVC n hn) (hw n hn).1) (by positivity)
  have hG := schur_firstCoupling_le_units hD hR hRl hlS hu.le hub
  have hE₀ := schur_firstNorm_le_units hD hR hRl hu.le hub
  have hU := schur_overN_le_units hD hR hRl hub
  have htestO : (C.firstError:ℝ)/D+(C.correction:ℝ)/D+(C.opposite:ℝ)/D < 1 := by
    rw [← add_div]
    exact Htest.1
  have htestP : 0 < 1-((C.firstError:ℝ)/D+(C.correction:ℝ)/D)-(C.sameOther:ℝ)/D := by
    rw [← add_div]
    exact Htest.2.1
  have htest : (C.uOverN:ℝ)/D+(C.correction:ℝ)/D-(C.lowerLegendre:ℝ)/D+
      ((C.coupling:ℝ)/D+(C.firstCoupling:ℝ)/D)^2/
        (1-((C.firstError:ℝ)/D+(C.correction:ℝ)/D)-(C.sameOther:ℝ)/D) < 1 := by
    rw [← add_div (C.coupling:ℝ) (C.firstCoupling:ℝ),
        ← add_div (C.firstError:ℝ) (C.correction:ℝ)]
    exact Htest.2.2
  apply shiftedMomentWronskian_pos_of_schurCell hu hno (by omega) hactive
    (p SchurBinUnits.opposite) (p SchurBinUnits.sameOther) (p SchurBinUnits.coupling)
    hE₀ (show 0 ≤ (C.correction:ℝ)/D by positivity) hE ?_ ?_ ?_
    (hsum SchurBinUnits.opposite) (hsum SchurBinUnits.sameOther) (hsum SchurBinUnits.coupling)
    hG hU hdiag' htestO htestP htest
  · intro n hn
    obtain ⟨j,hj₀,hj,hjl,hjh,hd,hd₁,Hj⟩ := hdata n hn
    exact (norm_schurOppositeCore_le_binUnits hD hj₀ hj hjl hjh hd hd₁ hL).trans
      (Hj SchurBinUnits.opposite)
  · intro n hn
    obtain ⟨j,hj₀,hj,hjl,hjh,hd,hd₁,Hj⟩ := hdata n hn
    exact (norm_schurSameWithoutCenterCore_le_binUnits hl hD hj₀ hj hjl hjh hd hd₁ hL).trans
      (Hj SchurBinUnits.sameOther)
  · intro n hn
    obtain ⟨j,hj₀,hj,hjl,hjh,hd,hd₁,Hj⟩ := hdata n hn
    refine ⟨by dsimp [p]; positivity, ?_⟩
    apply (sum_sq_shiftCoreSchurColumn_le_binUnits hD hj₀ hj hjl hjh hd hd₁ hL
      (by decide : 0 < 24)).trans
    exact pow_le_pow_left₀ (by positivity) (Hj SchurBinUnits.coupling) 2

theorem schur_coarseWindow_sound {R S K l vLo vHi : ℕ} {u : ℝ}
    (hR : 0 < R) (hRl : R ≤ l+1) (hlS : l+1 ≤ S) (hl : 0 < l)
    (hK : 2 ≤ K) (hKhi : K ≤ 12835)
    (hu : 0 < u) (hactive : lastActiveTheta u = K)
    (hno : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n)
    (hvL : (vLo:ℝ) ≤ (logScale:ℝ)*(2*u)) (hvU : (logScale:ℝ)*(2*u) ≤ (vHi:ℝ))
    (hc : schurCoarseWindowCheck R S K vLo vHi (schurCoarseCache R) = true) :
    0 < shiftedMomentWronskian (l+1) (l+1) u :=
  schur_windowWithLower_sound (lower:=none) hR hRl hlS hl hK hKhi hu hactive hno hvL hvU hc
    (by intro s h; contradiction)

theorem schur_coarseCell_sound {R S K l : ℕ} {u : ℝ}
    (hR : 0 < R) (hRl : R ≤ l+1) (hlS : l+1 ≤ S) (hl : 0 < l)
    (hK : 2 ≤ K) (hKhi : K ≤ 12835)
    (hu : 0 < u) (hactive : lastActiveTheta u = K)
    (hno : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n)
    (hc : schurCoarseCellCheck R S K (schurCoarseCache R) = true) :
    0 < shiftedMomentWronskian (l+1) (l+1) u := by
  let a := scalarLogBin K
  let b := scalarLogBin (K+1)
  have hl₀ := scalarLogBin_bounds
    (ScalarRankBlock.scalarLogBins_checked K (Finset.mem_Icc.mpr ⟨hK,by omega⟩)).2
  have hl₁ := scalarLogBin_bounds
    (ScalarRankBlock.scalarLogBins_checked (K+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)).2
  rw [Nat.cast_add,Nat.cast_one] at hl₁
  change (schurCoarseWindowCheck R S K a (b+1) (schurCoarseCache R) ||
    (List.range 4).all (fun p =>
      schurCoarseWindowCheck R S K (parityWindowLo a b p) (parityWindowHi a b p) (schurCoarseCache R))) =
      true at hc
  rcases Bool.or_eq_true_iff.mp hc with hc | hc
  · obtain ⟨H₁,H₂⟩ := scalarIndexWindow (show 0 < K by omega) hactive.symm.le hactive.symm.ge
    have H : 0 ≤ (logScale:ℝ) := by positivity
    apply schur_coarseWindow_sound hR hRl hlS hl hK hKhi hu hactive hno _ _ hc
    · exact hl₀.1.trans (mul_le_mul_of_nonneg_left H₁.le H)
    · rw [Nat.cast_add,Nat.cast_one]
      exact (mul_le_mul_of_nonneg_left H₂ H).trans hl₁.2
  · obtain ⟨p,hp,H₀,H₁⟩ := exists_parityWindow_of_active_index
      (J:=logScale) (K:=K) (by omega) hactive.symm hl₀.1 hl₀.2 hl₁.1 hl₁.2
    exact schur_coarseWindow_sound hR hRl hlS hl hK hKhi hu hactive hno H₀ H₁
      (List.all_eq_true.mp hc p (List.mem_range.mpr hp))

theorem schur_coarseRange_sound {R S Kmax l : ℕ} {u : ℝ}
    (hR : 0 < R) (hRl : R ≤ l+1) (hlS : l+1 ≤ S) (hl : 0 < l)
    (hK : 2 ≤ lastActiveTheta u) (hKu : lastActiveTheta u ≤ Kmax) (hKhi : Kmax ≤ 12835)
    (hu : 0 < u) (hno : ∀ n : ℕ, 0 < n → u ≠ thetaKnot n)
    (hc : schurCoarseRangeCheck R S Kmax = true) :
    0 < shiftedMomentWronskian (l+1) (l+1) u := by
  let K := lastActiveTheta u
  exact schur_coarseCell_sound hR hRl hlS hl hK (hKu.trans hKhi) hu rfl hno
    (List.all_eq_true.mp hc K (by rw [List.mem_range'_1]; omega))

#print axioms schur_coarseWindow_sound
#print axioms schur_coarseRange_sound

end Nuttall
