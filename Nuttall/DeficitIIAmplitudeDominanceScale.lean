import Nuttall.DeficitIICentralAmplitudeScale
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Filter Set
open scoped Topology

noncomputable section

/-- Uniform dominance guards for D44,
throughout the physical tuning window. -/
theorem eventually_d45_amplitude_dominance
    (t₀ M B K N : ℝ)
    (hM : 0 ≤ M)
    (hB : 0 < B)
    (hK : 0 ≤ K)
    (hN : 0 ≤ N) :

    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (e : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |e-e₀| ≤ (M+1)*e₀^3 →

        0 < e ∧
        e ≤ 1 ∧
        K*e ≤ B/2 ∧
        N+2 ≤ (B/2)*(q:ℝ)*e^2 := by

  have hM1 : 0 < M+1 := by positivity

  have hK1 : 0 < K+1 := by positivity

  have hN2 : 0 < N+2 := by positivity

  filter_upwards [

    eventually_tempo_mesh_le_cubic t₀,

    eventually_tempo_physicalEps_small t₀
      (show (0:ℝ)<1/2 by norm_num),

    eventually_tempo_physicalEps_small t₀
      (show 0<1/(2*(M+1)) by positivity),

    eventually_tempo_physicalEps_small t₀
      (show 0<B/(4*(K+1)) by positivity),

    eventually_tempo_physicalEps_small t₀
      (show 0<B/(N+2) by positivity)]

    with q Hmesh Hhalf HM HK HN

  intro hq e e₀ hclose

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have he₀half : e₀ ≤ 1/2 :=
    (Hhalf hq).le

  have he₀sq : e₀^2 ≤ e₀ := by
    nlinarith only [
      mul_nonneg he₀.le
        (show 0 ≤ 1-e₀ by linarith)]

  have hMsmall : (M+1)*e₀ ≤ 1/2 := by
    have H := (lt_div_iff₀
      (show 0 < 2*(M+1) by positivity)).mp
        (HM hq)
    nlinarith only [H]

  have hMsmall₂ : (M+1)*e₀^2 ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left
      he₀sq hM1.le).trans hMsmall

  have hgap : (M+1)*e₀^3 ≤ e₀/2 := by
    have H :=
      mul_le_mul_of_nonneg_right
        hMsmall₂ he₀.le
    nlinarith only [H]

  obtain ⟨hcloseL,hcloseR⟩ :=
    abs_le.mp hclose

  have heLo : e₀/2 ≤ e := by
    linarith only [hcloseL,hgap]

  have heHi : e ≤ 2*e₀ := by
    linarith only [hcloseR,hgap,he₀.le]

  have he : 0 < e :=
    (by positivity : 0 < e₀/2).trans_le heLo

  have he1 : e ≤ 1 := by
    linarith only [heHi,he₀half]

  -- First D44 guard: small action error.
  have hKsmall : K*e ≤ B/2 := by

    have H := (lt_div_iff₀
      (show 0 < 4*(K+1) by positivity)).mp
        (HK hq)

    have J :=
      mul_le_mul_of_nonneg_left heHi hK

    nlinarith only [H,J,he₀.le]

  -- Existing cubic mesh implies the required
  -- divergence of q*epsilon^2 uniformly.
  have hmesh :
      10 ≤ (q:ℝ)*e₀^3 := by

    have H :=
      (div_le_iff₀ hqR).mp (Hmesh hq)

    nlinarith only [H]

  have hsq :
      (e₀/2)^2 ≤ e^2 :=
    pow_le_pow_left₀
      (by positivity) heLo 2

  have hsqScaled :=
    mul_le_mul_of_nonneg_right hsq
      (mul_nonneg hqR.le he₀.le)

  have hlarge :
      10 ≤ 4*(q:ℝ)*e^2*e₀ := by
    nlinarith only [hmesh,hsqScaled]

  have hNsmall :
      (N+2)*e₀ ≤ B := by

    have H :=
      (lt_div_iff₀ hN2).mp (HN hq)

    nlinarith only [H]

  have hmargin :
      B ≤ ((B/2)*(q:ℝ)*e^2)*e₀ := by

    have H :=
      mul_le_mul_of_nonneg_left hlarge
        (show 0 ≤ B/8 by positivity)

    nlinarith only [H,hB.le]

  -- Second D44 guard: logarithmic penalty
  -- is dominated at scale q*epsilon^2.
  have hLogScale :
      N+2 ≤ (B/2)*(q:ℝ)*e^2 := by

    by_contra! H

    have J :=
      mul_lt_mul_of_pos_right H he₀

    linarith only [hNsmall,hmargin,J]

  exact ⟨he,he1,hKsmall,hLogScale⟩

end
end Nuttall.DeficitII
