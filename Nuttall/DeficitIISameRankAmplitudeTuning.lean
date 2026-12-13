import Nuttall.DeficitIILiteralZeroPair
import Nuttall.DeficitIIPhaseTuning
import Nuttall.DeficitIIPhaseAmplitudeComparison
import Nuttall.DeficitIIRelativeDerivatives
import Nuttall.DeficitIIFivePhaseConstants
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set

noncomputable section

local notation "B" => (2*Real.log 2)

/-- Tune the SAME physical rank, starting at its
actual D52 amplitude zero.

The derivative errors are those of D47 and
D38/D42, not an assumed derivative ratio. -/
theorem d58_same_rank_amplitude_tuning
    (E q e₀ lam ec d K N C Nθ M : ℝ)
    (X : TempoParam → TempoJointSpace)
    (A P L : TempoParam → ℂ)
    (n : ℤ)

    (hq : 0 < q)
    (he₀ : 0 < e₀)
    (he₀1 : e₀ ≤ 1)
    (hscale : 1 ≤ q*e₀^3)

    (hd : 0 ≤ d)
    (hdB : d < B)

    (hK : 0 ≤ K)
    (hN : 0 ≤ N)
    (hC : 0 ≤ C)
    (hNθ : 0 ≤ Nθ)
    (hM : 0 ≤ M)

    (hCenter :
      D52LiteralZeroAt
        B E q e₀ lam ec X A P) :

    let ρ := (B-d)/(4*B)
    let κ := (1-ρ)*(2*B)
    let s := (1+ρ)/(1-ρ)
    let dA := (B+d)/2

    let H (t : ℝ) :=
      tempoLogAmplitude q t
        (A (t,lam))
        (Complex.log (P (t,lam)))

    let θ (t : ℝ) :=
      tempoUnwrappedPhase q
        (A (t,lam)) (L (t,lam))

    let odd := (2*(n:ℝ)+1)*Real.pi

    let U := 4*K+2*(N+2)+2*B*M
    let V := 2*C+Nθ

    U*e₀ ≤ ρ*(2*B) →
    V*e₀ ≤ ρ*(2*B) →

    |odd-θ ec| ≤ d →

    (∀ t ∈ Icc (ec-10/q) (ec+10/q),

      e₀/2 ≤ t ∧
      t ≤ 2*e₀ ∧
      |t-e₀| ≤ M*e₀^3 ∧

      HasDerivAt H (deriv H t) t ∧
      HasDerivAt θ (deriv θ t) t ∧

      |deriv H t+2*B*q*t|
        ≤ K*q*t^2+(N+2)/t ∧

      |deriv θ t+2*B*q|
        ≤ C*q*t+Nθ) →

    (∀ t ∈ Icc (ec-10/q) (ec+10/q),

      Complex.exp (L (t,lam)) =
        P (t,lam)) →

    ∃ em ∈ Icc (ec-10/q) (ec+10/q),

      θ em = odd ∧

      |em-ec| ≤ d/(κ*q) ∧

      |H em| ≤ dA*e₀ ∧

      dA < B ∧

      Complex.exp (L (em,lam)) =
        P (em,lam) := by

  intro ρ κ s dA H θ odd U V
    hSmallH hSmallθ hOdd hLocal hExp

  have hB : 0 < B :=
    mul_pos (by norm_num)
      (Real.log_pos (by norm_num))

  have hρ : 0 ≤ ρ := by
    dsimp [ρ]
    exact div_nonneg
      (sub_nonneg.mpr hdB.le)
      (by positivity)

  have hρ4 : ρ ≤ 1/4 := by
    dsimp [ρ]
    apply (div_le_iff₀
      (show 0 < 4*B by positivity)).mpr
    nlinarith only [hd]

  have hρ1 : ρ < 1 := by
    linarith only [hρ4]

  have hκ : 0 < κ := by
    dsimp [κ]
    exact mul_pos
      (sub_pos.mpr hρ1)
      (by positivity)

  have hκB : B ≤ κ := by

    have J :=
      mul_le_mul_of_nonneg_left
        hρ4 hB.le

    dsimp [κ]
    nlinarith only [J,hB.le]

  have hs : 0 ≤ s := by
    dsimp [s]
    exact div_nonneg
      (by linarith only [hρ])
      (sub_nonneg.mpr hρ1.le)

  have hdAB : dA < B := by
    dsimp [dA]
    linarith only [hdB]

  -- Preserve the strict amplitude margin.
  have hsD : s*d ≤ dA := by

    have hsum : d+dA ≤ 2*B := by
      dsimp [dA]
      linarith only [hdB]

    have J :=
      mul_le_mul_of_nonneg_left hsum hρ

    have heq : ρ*(2*B) = (B-d)/2 := by
      dsimp [ρ]
      field_simp [hB.ne'] <;> ring

    rw [heq] at J

    dsimp only [s]
    rw [div_mul_eq_mul_div]

    apply
      (div_le_iff₀
        (sub_pos.mpr hρ1)).mpr

    dsimp only [dA] at J ⊢

    nlinarith only [J]

  have he₂ : e₀^2 ≤ e₀ := by
    nlinarith only [
      mul_nonneg he₀.le
        (sub_nonneg.mpr he₀1)]

  have he₃ : e₀^3 ≤ e₀^2 := by
    have J :=
      mul_le_mul_of_nonneg_left
        he₀1 (sq_nonneg e₀)
    nlinarith only [J]

  have hq₁ : 1 ≤ q*e₀ :=
    hscale.trans
      (mul_le_mul_of_nonneg_left
        (he₃.trans he₂) hq.le)

  have hInv : 1/e₀ ≤ q*e₀^2 := by
    apply (div_le_iff₀ he₀).mpr
    nlinarith only [hscale]

  -- Actual relative derivative comparison,
  -- obtained from the quantitative errors.
  have hRelative
      (t : ℝ)
      (ht : t ∈ Icc (ec-10/q) (ec+10/q)) :

      deriv θ t ≤ -(κ*q) ∧

      |deriv H t| ≤
        (s*e₀)*|deriv θ t| := by

    obtain ⟨htlo,hthi,htclose,_,_,
      hErrH,hErrθ⟩ :=
      hLocal t ht

    have htpos : 0 < t :=
      (by positivity : 0 < e₀/2).trans_le htlo

    have htSq : t^2 ≤ (2*e₀)^2 :=
      pow_le_pow_left₀ htpos.le hthi 2

    have hAction :=
      mul_le_mul_of_nonneg_left
        htSq (mul_nonneg hK hq.le)

    have htInv : 1/t ≤ 2/e₀ := by
      apply (div_le_div_iff₀ htpos he₀).mpr
      linarith only [htlo]

    have hPenalty :
        (N+2)/t ≤ 2*(N+2)*(q*e₀^2) := by

      calc
        _ = (N+2)*(1/t) := by ring

        _ ≤ (N+2)*(2/e₀) :=
          mul_le_mul_of_nonneg_left
            htInv (by positivity)

        _ = 2*(N+2)*(1/e₀) := by ring

        _ ≤ _ :=
          mul_le_mul_of_nonneg_left
            hInv (by positivity)

    have hShift :
        |(2*B*q)*(e₀-t)|
          ≤ (2*B*q*M)*e₀^2 := by

      rw [abs_mul,
        abs_of_nonneg
          (show 0 ≤ 2*B*q by positivity),
        abs_sub_comm e₀ t]

      have J :=
        mul_le_mul_of_nonneg_left
          htclose
          (show 0 ≤ 2*B*q by positivity)

      have J' :=
        mul_le_mul_of_nonneg_left
          he₃
          (show 0 ≤ 2*B*q*M by positivity)

      nlinarith only [J,J']

    have hHbudget :
        |deriv H t+2*B*q*e₀|
          ≤ U*q*e₀^2 := by

      rw [show deriv H t+2*B*q*e₀ =
        (deriv H t+2*B*q*t)+
          (2*B*q)*(e₀-t) by ring]

      have J :=
        abs_add_le
          (deriv H t+2*B*q*t)
          ((2*B*q)*(e₀-t))

      dsimp only [U]

      nlinarith only [
        J,hErrH,hAction,hPenalty,hShift]

    have hHrel :
        |deriv H t+(2*B*q)*e₀|
          ≤ ρ*(2*B*q)*e₀ := by

      have J :=
        mul_le_mul_of_nonneg_right
          hSmallH
          (mul_nonneg hq.le he₀.le)

      exact hHbudget.trans
        (by nlinarith only [J])

    have hθrel :
        |deriv θ t+2*B*q|
          ≤ ρ*(2*B*q) := by

      have J :=
        mul_le_mul_of_nonneg_left
          hthi (mul_nonneg hC hq.le)

      have JN :=
        mul_le_mul_of_nonneg_left
          hq₁ hNθ

      have Jsmall :=
        mul_le_mul_of_nonneg_right
          hSmallθ hq.le

      dsimp only [V] at Jsmall

      nlinarith only [hErrθ,J,JN,Jsmall]

    obtain ⟨hdown,_,hcompare⟩ :=
      phaseAmplitude_relative_derivatives
        (L:=2*B*q) (eps0:=e₀) (rho:=ρ)
        (by positivity)
        he₀.le hρ hρ1 hHrel hθrel

    refine ⟨?_,hcompare⟩

    calc
      _ ≤ -(1-ρ)*(2*B*q) := hdown
      _ = -(κ*q) := by dsimp [κ]; ring

  -- Original literal center: H(ec)=0.
  have hzero : H ec = 0 := by

    obtain ⟨A₀,P₀,_,_,_,hz,_⟩ :=
      hCenter

    exact hz

  have hcenter :
      ec ∈ Icc (ec-10/q) (ec+10/q) := by

    have J : 0 ≤ 10/q :=
      div_nonneg (by norm_num) hq.le

    exact ⟨by linarith,by linarith⟩

  have hHcont :
      ContinuousOn H
        (Icc (ec-10/q) (ec+10/q)) := by

    intro t ht

    exact (hLocal t ht).2.2.2.1
      .continuousAt.continuousWithinAt

  have hθcont :
      ContinuousOn θ
        (Icc (ec-10/q) (ec+10/q)) := by

    intro t ht

    exact (hLocal t ht).2.2.2.2.1
      .continuousAt.continuousWithinAt

  have hHd :
      ∀ t ∈ Ioo (ec-10/q) (ec+10/q),
        HasDerivAt H (deriv H t) t :=
    fun t ht =>
      (hLocal t (Ioo_subset_Icc_self ht)).2.2.2.1

  have hθd :
      ∀ t ∈ Ioo (ec-10/q) (ec+10/q),
        HasDerivAt θ (deriv θ t) t :=
    fun t ht =>
      (hLocal t (Ioo_subset_Icc_self ht)).2.2.2.2.1

  have hdown :
      ∀ t ∈ Ioo (ec-10/q) (ec+10/q),
        deriv θ t ≤ -(κ*q) :=
    fun t ht =>
      (hRelative t (Ioo_subset_Icc_self ht)).1

  have htarget : |odd-θ ec| ≤ 10*κ :=
    hOdd.trans
      (by linarith only [hdB,hκB,hκ])

  -- Existing D3: tune this exact rank.
  obtain ⟨em,hem,hmPhase,hmDist⟩ :=
    phaseTuning_hit_window
      θ (deriv θ) ec q κ odd
      hq hκ hθcont hθd
      (Or.inr hdown) htarget

  -- Existing D8: compare phase and amplitude,
  -- on the very same physical interval.
  have hCompare :=
    phaseAmplitude_compare
      H (deriv H) θ (deriv θ)
      (c:=s*e₀)
      (mul_nonneg hs he₀.le)
      hHcont hθcont hHd hθd

      (Or.inr (fun t ht =>
        (hdown t ht).trans
          (by
            have J := mul_pos hκ hq
            linarith only [J])))

      (fun t ht =>
        (hRelative t (Ioo_subset_Icc_self ht)).2)

      hcenter hem

  have hPhaseDist : |θ em-θ ec| ≤ d := by
    rw [hmPhase]
    exact hOdd

  have hAmplitude :=
    phaseAmplitude_scaled_from_center
      hs he₀.le hzero hCompare hPhaseDist

  exact ⟨em,hem,hmPhase,
    hmDist.trans
      (div_le_div_of_nonneg_right
        hOdd (mul_nonneg hκ.le hq.le)),
    hAmplitude.trans
      (mul_le_mul_of_nonneg_right
        hsD he₀.le),
    hdAB,hExp em hem⟩

end
end Nuttall.DeficitII
