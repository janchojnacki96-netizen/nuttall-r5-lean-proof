import Nuttall.PointWitnessFourierRecovery
import Nuttall.FourierExactInfiniteError
import Nuttall.FourierHalfWeightBudget
import Nuttall.WitnessFourierQuadratureBudget
import Mathlib.Data.Int.Interval

namespace Nuttall

open scoped BigOperators

/-- All modes strictly below the Nyquist boundary on both sides.
The data use N even, so the discarded absolute values start at N/2. -/
def witnessFourierBand (N : ℕ) : Finset ℤ :=
  Finset.Ioo (-((N/2:ℕ):ℤ)) ((N/2:ℕ):ℤ)

private theorem witnessFourierBand_low {N : ℕ} (hN : 2 ∣ N) {k : ℤ}
    (hk : k ∈ witnessFourierBand N) : 2*|k| < (N:ℤ) := by
  obtain ⟨m,hm⟩ := hN
  subst N
  simp only [witnessFourierBand,Nat.mul_comm 2 m,Nat.mul_div_cancel _ (by decide : 0<2),
    Finset.mem_Ioo,← abs_lt] at hk
  push_cast
  omega

private theorem witnessFourierBand_high {N : ℕ} {k : ℤ} (hk : k ∉ witnessFourierBand N) :
    N/2 ≤ k.natAbs := by
  have H : ((N/2:ℕ):ℤ) ≤ |k| := by
    simpa only [witnessFourierBand,Finset.mem_Ioo,← abs_lt,not_lt] using hk
  rw [← Int.natCast_natAbs] at H
  exact_mod_cast H

private theorem fourierHalfMode_eq_witness_positive_phase (T : ℝ) (k : ℤ) (x : ℝ) :
    fourierHalfMode T k x = fourierWitnessPhase (-(2*Real.pi*(k:ℝ)/T)) (x:ℂ) := by
  unfold fourierHalfMode fourierWitnessPhase
  congr 1
  push_cast
  ring

noncomputable def witnessMomentPeriodization (t L T : ℝ) (s : ℕ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, witnessComplexMoment t L s ((x+(n:ℝ)*T:ℝ):ℂ)

noncomputable def witnessMomentExactSamples (t L T : ℝ) (s N : ℕ) (j : ℕ) : ℂ :=
  witnessMomentPeriodization t L T s (T*(j:ℝ)/(N:ℝ))

noncomputable def witnessMomentExactQuadrature (t L T : ℝ) (s N : ℕ) : ℂ :=
  ∑ k ∈ witnessFourierBand N, fourierHalfWeight T k *
    witnessDFTSamples N (witnessDFTRoot N) (witnessMomentExactSamples t L T s N) k

/-- Omission and aliases for the concrete theta moment are within the
paper's first error allowance. The left side uses the exact DFT of the
infinite periodization. Fixed-point, real-space and moment-archive
errors are intentionally not included in this theorem. -/
theorem norm_witnessMomentPeriodization_quadrature_le
    (hpar : ∀ t : ℝ, phiWitnessComplex (-(t:ℂ)) = phiWitnessComplex (t:ℂ))
    {t L T : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hL : 0 ≤ L) (hL' : L ≤ 256)
    (htL : L*t ≤ 1) (hT : 0 < T) (hT' : T ≤ 12) (s : ℕ)
    {N : ℕ} (hN : 0 < N) (hN' : 2 ∣ N) (hNM : N ≤ 131072) :
    ‖(∫ x in (0:ℝ)..T/2, witnessMomentPeriodization t L T s x) -
      witnessMomentExactQuadrature t L T s N‖ ≤
      (10:ℝ)^9*Real.exp (L*(13/4))*Real.exp (-Real.pi*(N:ℝ)/(4*T)) := by
  let c := witnessFourierCoefficient t L T s
  let F := witnessMomentExactSamples t L T s N
  let a := witnessDFTSamples N (witnessDFTRoot N) F
  let K := witnessFourierBand N
  let E := Real.exp (L*(13/4))
  let C := 6840*E/T
  let B := ∑ k ∈ K, ‖fourierHalfWeight T k‖
  let q := witnessQuarterRatio T
  have hC : 0 ≤ C := by dsimp [C,E]; positivity
  have hq : 0 ≤ q := Real.exp_nonneg _
  have hq' : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos)
    (by positivity))
  have hc : ∀ k, ‖c k‖ ≤ C*q^k.natAbs :=
    norm_witnessFourierCoefficient_le_geometric hpar ht ht' hL hL' htL hT s
  have hs : ∀ j ∈ Finset.range N, F j = ∑' k : ℤ,c k*(witnessDFTRoot N^k)^j := by
    intro j _
    exact (hasSum_witnessFourier_exact_grid hpar ht ht' hL hL' htL hT s hN.ne' j).tsum_eq.symm
  have he (x : ℝ) :
      witnessMomentPeriodization t L T s x = ∑' k : ℤ, c k*fourierHalfMode T k x := by
    rw [show (fun k : ℤ => c k*fourierHalfMode T k x) =
      fun k : ℤ => c k*fourierWitnessPhase (-(2*Real.pi*(k:ℝ)/T)) (x:ℂ) by
        funext k; rw [fourierHalfMode_eq_witness_positive_phase]]
    exact (hasSum_witnessFourier_on_real hpar ht ht' hL hL' htL hT s x).tsum_eq.symm
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB' : B ≤ 600*T := by
    apply sum_norm_fourierHalfWeight_le_600 hT
    intro k hk
    have H := witnessFourierBand_low hN' hk
    have H' : (N:ℤ) ≤ 131072 := by exact_mod_cast hNM
    omega
  have hCE : T*C ≤ 6840*E := by dsimp [C]; field_simp [hT.ne'] <;> exact le_rfl
  have h := norm_witness_half_infinite_dft_error hN (witnessDFTRoot_primitive N hN.ne')
    hT.le K (fun _ hk => witnessFourierBand_low hN' hk)
    (fun _ hk => witnessFourierBand_high hk) c F a hq hq' hC hc hs
    (δ:=0) (fun k _ => by simp [a])
  have H := witness_fourier_quadrature_budget hT hT' hC hB hB'
    (Real.exp_nonneg _) hCE (δ:=0) le_rfl hN'
  simpa only [add_zero,mul_zero] using
    (show ‖(∫ x in (0:ℝ)..T/2, witnessMomentPeriodization t L T s x) -
      witnessMomentExactQuadrature t L T s N‖ ≤ _ from by
        simp_rw [he]
        apply h.trans
        simpa only [add_zero,mul_zero] using H)

#print axioms norm_witnessMomentPeriodization_quadrature_le

end Nuttall
