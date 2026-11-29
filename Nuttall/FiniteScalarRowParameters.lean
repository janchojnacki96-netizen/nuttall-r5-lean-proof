import Nuttall.FiniteScalarBlockCover
import Nuttall.FiniteScalarNormTable
import Nuttall.ShiftScalarFirstTerm

namespace Nuttall

namespace ScalarRankBlock

open ScalarNormParameters (D)

private def scalarReciprocal (R : ℕ) : ℕ := D ⌈/⌉ R

private def scalarPiRoot (R : ℕ) : ℕ :=
  Nat.sqrt ((3141593*D^2) ⌈/⌉ (1000000*R))+1

private def scalarDeficitScale (R : ℕ) : ℕ :=
  if R < 1450 then min R 320 else R

private def scalarWindowSizes (R M : ℕ) : List ℕ :=
  let candidates := if R < 1450 then List.range' 1 (Nat.sqrt M)
    else ([12, 19, 26, 34, 42, 50, 56, 62] : List ℕ).map
      (fun c => Nat.sqrt (M*c^2)/200)
  candidates.filter (fun x => decide (4*x+8*x^2 < M))

def normParameters (row : ScalarRankBlock) : ScalarNormParameters :=
  let R := row.firstRank
  let S := scalarDeficitScale R
  let M := 2*R-2-S/20
  let b := row.cutoffHundredths
  ⟨S, M, (b*D) ⌈/⌉ 100,
    D+((b*(scalarReciprocal R+scalarPiRoot R)) ⌈/⌉ 100), scalarWindowSizes R M⟩

def firstTermUnits (row : ScalarRankBlock) : ℕ :=
  let R := row.firstRank
  (row.cutoffHundredths*(2*scalarReciprocal R+scalarPiRoot R)) ⌈/⌉ 200

theorem normParameters_valid (row : ScalarRankBlock) : row.normParameters.ValidWindows := by
  intro x hx
  change x ∈ scalarWindowSizes row.firstRank row.normParameters.minimumDimension at hx
  have h := (List.mem_filter.mp hx).2
  simp only [decide_eq_true_eq] at h
  change 0 < row.normParameters.centralSize x ∧
    row.normParameters.centralSize x+4*x+8*x^2 ≤ row.normParameters.minimumDimension
  simp only [ScalarNormParameters.centralSize, Nat.sub_sub]
  omega

theorem normParameters_minimumDimension (row : ScalarRankBlock) {M h : ℕ}
    (hMh : M+h ≥ 2*row.firstRank-2) (hh : h < row.normParameters.deficitScale/20) :
    row.normParameters.minimumDimension ≤ M := by
  change h < scalarDeficitScale row.firstRank/20 at hh
  change 2*row.firstRank-2-scalarDeficitScale row.firstRank/20 ≤ M
  omega

private theorem scalarCeilDiv_bound (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (n:ℝ)/(d:ℝ) ≤ ((n ⌈/⌉ d : ℕ):ℝ) := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hd)).2
  rw [mul_comm]
  exact_mod_cast (ceilDiv_le_iff_le_mul hd).1 (le_refl (n ⌈/⌉ d))

private theorem scalarReciprocal_bound {R : ℕ} (hR : 0 < R) :
    1/(R:ℝ) ≤ (scalarReciprocal R:ℝ)/(D:ℝ) := by
  apply (le_div_iff₀ (by norm_num [D])).2
  unfold scalarReciprocal
  rw [div_mul_eq_mul_div, one_mul]
  exact scalarCeilDiv_bound D hR

private theorem scalarPiRoot_bound {R : ℕ} (hR : 0 < R) :
    Real.sqrt (Real.pi/(R:ℝ)) ≤ (scalarPiRoot R:ℝ)/(D:ℝ) := by
  refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
  have hn := ScalarNormParameters.correctionSquare_of_ceil (num := 3141593*D^2)
    (den := 1000000*R) (by omega)
  change 3141593*D^2 ≤ (scalarPiRoot R)^2*(1000000*R) at hn
  have hc : (3141593:ℝ)*(D:ℝ)^2 ≤ (scalarPiRoot R:ℝ)^2*(1000000*(R:ℝ)) := by
    exact_mod_cast hn
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hR
  have hD : 0 < (D:ℝ) := by norm_num [D]
  refine (div_le_div_of_nonneg_right Real.pi_lt_d6.le hR'.le).trans ?_
  norm_num only [show (3.141593:ℝ) = 3141593/1000000 by norm_num]
  rw [div_div, div_pow]
  apply (div_le_div_iff₀ (mul_pos (by norm_num) hR') (sq_pos_of_pos hD)).2
  simpa only [mul_comm _ ((scalarPiRoot R:ℝ)^2)] using hc

theorem cutoffUnits_bound (row : ScalarRankBlock) :
    row.cutoff ≤ (row.normParameters.cutoffUnits:ℝ)/(D:ℝ) := by
  have hD : 0 < (D:ℝ) := by norm_num [D]
  apply (le_div_iff₀ hD).2
  change ((row.cutoffHundredths:ℝ)/100)*(D:ℝ) ≤
    (((row.cutoffHundredths*D) ⌈/⌉ 100 : ℕ):ℝ)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, div_mul_eq_mul_div] using
    scalarCeilDiv_bound (row.cutoffHundredths*D) (by decide : 0 < 100)

theorem firstTermUnits_bound (row : ScalarRankBlock) (hr : 0 < row.firstRank) :
    row.cutoff*(1/(row.firstRank:ℝ)+Real.sqrt (Real.pi/(row.firstRank:ℝ))/2) ≤
      (row.firstTermUnits:ℝ)/(D:ℝ) := by
  let R := row.firstRank
  let b := row.cutoffHundredths
  have hD : 0 < (D:ℝ) := by norm_num [D]
  have hinv := scalarReciprocal_bound hr
  have hroot := scalarPiRoot_bound hr
  apply (le_div_iff₀ hD).2
  change ((b:ℝ)/100)*(1/(R:ℝ)+Real.sqrt (Real.pi/(R:ℝ))/2)*(D:ℝ) ≤ _
  calc
    _ ≤ ((b:ℝ)/100)*((scalarReciprocal R:ℝ)/(D:ℝ)+(scalarPiRoot R:ℝ)/(D:ℝ)/2)*(D:ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add hinv (div_le_div_of_nonneg_right hroot (by norm_num)))
          (by positivity)) hD.le
    _ = ((b:ℝ)*(2*(scalarReciprocal R:ℝ)+(scalarPiRoot R:ℝ)))/200 := by field_simp; ring
    _ ≤ _ := by
      simpa only [firstTermUnits, b, R, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
        scalarCeilDiv_bound (b*(2*scalarReciprocal R+scalarPiRoot R)) (by decide : 0 < 200)

theorem coarse_bound (row : ScalarRankBlock) {M : ℕ} {u : ℝ}
    (hr : 0 < row.firstRank) (hR : row.firstRank ≤ M+1) (hu : 0 ≤ u)
    (hub : u ≤ row.cutoff) :
    1+u*(1/((M:ℝ)+1)+Real.sqrt (Real.pi/((M:ℝ)+1))) ≤
      (row.normParameters.coarse:ℝ)/(D:ℝ) := by
  let R := row.firstRank
  let b := row.cutoffHundredths
  have hD : 0 < (D:ℝ) := by norm_num [D]
  have hR' : 0 < (R:ℝ) := by exact_mod_cast hr
  have hRM : (R:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast hR
  have hl : 1/((M:ℝ)+1) ≤ (scalarReciprocal R:ℝ)/(D:ℝ) :=
    (one_div_le_one_div_of_le hR' hRM).trans (scalarReciprocal_bound hr)
  have hs : Real.sqrt (Real.pi/((M:ℝ)+1)) ≤ (scalarPiRoot R:ℝ)/(D:ℝ) :=
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le hR' hRM)).trans
      (scalarPiRoot_bound hr)
  have hm := mul_le_mul hub (add_le_add hl hs)
    (by positivity : 0 ≤ 1/((M:ℝ)+1)+Real.sqrt (Real.pi/((M:ℝ)+1))) (hu.trans hub)
  change u*(1/((M:ℝ)+1)+Real.sqrt (Real.pi/((M:ℝ)+1))) ≤
    ((b:ℝ)/100)*((scalarReciprocal R:ℝ)/(D:ℝ)+(scalarPiRoot R:ℝ)/(D:ℝ)) at hm
  apply (le_div_iff₀ hD).2
  calc
    _ ≤ (1+((b:ℝ)/100)*((scalarReciprocal R:ℝ)/(D:ℝ)+(scalarPiRoot R:ℝ)/(D:ℝ)))*(D:ℝ) :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hm) hD.le
    _ = (D:ℝ)+(b:ℝ)*((scalarReciprocal R:ℝ)+(scalarPiRoot R:ℝ))/100 := by field_simp
    _ ≤ _ := by
      simpa only [normParameters, b, R, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
        add_le_add (le_refl (D:ℝ))
          (scalarCeilDiv_bound (b*(scalarReciprocal R+scalarPiRoot R)) (by decide : 0 < 100))

end ScalarRankBlock

end Nuttall
