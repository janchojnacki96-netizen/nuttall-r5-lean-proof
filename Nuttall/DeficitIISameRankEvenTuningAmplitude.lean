import Nuttall.DeficitIISameRankEvenTuning
import Nuttall.DeficitIIPhaseAmplitudeComparison

namespace Nuttall.DeficitII

open Complex Set

noncomputable section

local notation "B" => (2*Real.log 2)

/-- The even point delivered by D59 also has the amplitude cap needed
for the physical Gaussian bound. The same center and rank are retained,
and no new phase search is performed. -/
theorem d105_same_rank_even_tuning_with_amplitude
    (q e₀ lam ec d C Nθ K N : ℝ)
    (A P L : TempoParam → ℂ)
    (n : ℤ)
    (hq : 0 < q)
    (he₀ : 0 < e₀)
    (he₀1 : e₀ ≤ 1)
    (hscale : 1 ≤ q*e₀^3)
    (hd : 0 ≤ d)
    (hdB : d < B)
    (hC : 0 ≤ C)
    (hNθ : 0 ≤ Nθ) (hK : 0 ≤ K) (hN : 0 ≤ N) :

    let ρ := (B-d)/(4*B)
    let κ := (1-ρ)*(2*B)

    let H (t : ℝ) := tempoLogAmplitude q t (A (t,lam)) (Complex.log (P (t,lam)))

    let θ (t : ℝ) :=
      tempoUnwrappedPhase q
        (A (t,lam)) (L (t,lam))

    let odd := (2*(n:ℝ)+1)*Real.pi

    H ec = 0 →

    (∀ t ∈ Icc (ec-10/q) (ec+10/q), e₀/2 ≤ t ∧ t ≤ 2*e₀ ∧
      HasDerivAt H (deriv H t) t ∧
      |deriv H t+2*B*q*t| ≤ K*q*t^2+(N+2)/t) →

    (2*C+Nθ)*e₀ ≤ ρ*(2*B) →

    |odd-θ ec| ≤ d →

    (∀ t ∈ Icc (ec-10/q) (ec+10/q),

      t ≤ 2*e₀ ∧

      HasDerivAt θ (deriv θ t) t ∧

      |deriv θ t+2*B*q|
        ≤ C*q*t+Nθ) →

    (∀ t ∈ Icc (ec-10/q) (ec+10/q),

      Complex.exp (L (t,lam)) =
        P (t,lam)) →

    ∃ (k : ℤ) (ep : ℝ),
      (k = n ∨ k = n+1) ∧
      ep ∈ Icc (ec-10/q) (ec+10/q) ∧
      θ ep = 2*(k:ℝ)*Real.pi ∧
      |ep-ec| ≤ Real.pi/(κ*q) ∧
      Real.cos (θ ep) = 1 ∧
      Complex.exp (L (ep,lam)) = P (ep,lam) ∧
      |H ep| ≤ ((4*B+4*K+2*(N+2))*Real.pi/B)*e₀ := by
  intro ρ κ H θ odd hZero hH hSmall hOdd hθ hExp
  obtain ⟨k,ep,hk,hep,hPhase,hDist,hCos,hLog⟩ :=
    d59_same_rank_even_tuning q e₀ lam ec d C Nθ A P L n hq he₀ he₀1 hscale
      hd hdB hC hNθ hSmall hOdd hθ hExp
  refine ⟨k,ep,hk,hep,hPhase,hDist,hCos,hLog,?_⟩
  let V := 4*B+4*K+2*(N+2)
  have hB : 0 < B := by positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hρ4 : ρ ≤ 1/4 := by
    unfold ρ
    apply (div_le_iff₀ (show 0 < 4*B by positivity)).mpr
    nlinarith only [hd]
  have hκB : B ≤ κ := by
    have H₀ := mul_le_mul_of_nonneg_right hρ4 (show 0 ≤ 2*B by positivity)
    unfold κ
    nlinarith only [H₀,hB]
  have hκ : 0 < κ := hB.trans_le hκB
  have hInv : 1/e₀ ≤ q*e₀^2 := by
    apply (div_le_iff₀ he₀).mpr
    nlinarith only [hscale]
  have hSlope (t : ℝ) (ht : t ∈ Icc (ec-10/q) (ec+10/q)) :
      |deriv H t| ≤ V*q*e₀ := by
    obtain ⟨htLo,htHi,_,hErr⟩ := hH t ht
    have htPos : 0 < t := (half_pos he₀).trans_le htLo
    have hti : 1/t ≤ 2/e₀ := by
      apply (div_le_div_iff₀ htPos he₀).mpr
      linarith only [htLo]
    have hti' : 1/t ≤ 2*(q*e₀) := by
      have hsq : e₀^2 ≤ e₀ := by nlinarith only [mul_nonneg he₀.le (sub_nonneg.mpr he₀1)]
      have hh := mul_le_mul_of_nonneg_left hsq hq.le
      calc
        _ ≤ 2/e₀ := hti
        _ = 2*(1/e₀) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hInv.trans hh) (by norm_num)
    have hts : t^2 ≤ 4*e₀ := by
      have h2 := pow_le_pow_left₀ htPos.le htHi 2
      have hsq : e₀^2 ≤ e₀ := by nlinarith only [mul_nonneg he₀.le (sub_nonneg.mpr he₀1)]
      nlinarith only [h2,hsq]
    have hA := mul_le_mul_of_nonneg_left hts (mul_nonneg hK hq.le)
    have hB' := mul_le_mul_of_nonneg_left htHi (show 0 ≤ 2*B*q by positivity)
    have hN' := mul_le_mul_of_nonneg_left hti' (show 0 ≤ N+2 by positivity)
    have hP : 0 ≤ 2*B*q*t := by positivity
    have htri := abs_add_le (deriv H t+2*B*q*t) (-(2*B*q*t))
    rw [show deriv H t+2*B*q*t+ -(2*B*q*t) = deriv H t by ring,
      abs_neg, abs_of_nonneg hP] at htri
    have hErr' : |deriv H t+2*B*q*t| ≤ K*q*t^2+(N+2)*(1/t) := by
      simpa only [div_eq_mul_inv, one_mul] using hErr
    unfold V
    nlinarith only [htri,hErr',hA,hB',hN']
  let a := ec-10/q
  let b := ec+10/q
  have hwindowPos : 0 ≤ 10/q := by positivity
  have hec : ec ∈ Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hOrdered (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x < y) :
      |H y-H x| ≤ (V*q*e₀)*(y-x) := by
    have hSubset : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hcont : ContinuousOn H (Icc x y) :=
      fun t ht => (hH t (hSubset ht)).2.2.1.continuousAt.continuousWithinAt
    obtain ⟨t,ht,htSlope⟩ := exists_hasDerivAt_eq_slope H (deriv H) hxy hcont
      (fun t ht => (hH t (hSubset (Ioo_subset_Icc_self ht))).2.2.1)
    have hEq : H y-H x = deriv H t*(y-x) :=
      ((eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp htSlope).symm
    rw [hEq, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy.le)]
    exact mul_le_mul_of_nonneg_right (hSlope t (hSubset (Ioo_subset_Icc_self ht))) (sub_nonneg.mpr hxy.le)
  have hDiff : |H ep-H ec| ≤ (V*q*e₀)*|ep-ec| := by
    rcases lt_trichotomy ec ep with ht | rfl | ht
    · rw [abs_of_nonneg (sub_nonneg.mpr ht.le)]
      exact hOrdered ec ep hec hep ht
    · simp
    · rw [abs_sub_comm (H ep) (H ec), abs_sub_comm ep ec, abs_of_nonneg (sub_nonneg.mpr ht.le)]
      exact hOrdered ep ec hep hec ht
  rw [hZero,sub_zero] at hDiff
  have hDist' : |ep-ec| ≤ Real.pi/(B*q) :=
    hDist.trans (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (mul_le_mul_of_nonneg_right hκB hq.le))
  calc
    _ ≤ (V*q*e₀)*(Real.pi/(B*q)) :=
      hDiff.trans (mul_le_mul_of_nonneg_left hDist' (by positivity))
    _ = _ := by dsimp [V]; field_simp [hB.ne',hq.ne'] <;> ring

end
end Nuttall.DeficitII
