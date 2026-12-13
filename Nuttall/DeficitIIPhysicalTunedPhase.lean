import Nuttall.DeficitIITunedPhaseDifference
import Nuttall.DeficitIISaddlePrefactorDerivativeBounds
import Nuttall.DeficitIICentralAmplitudeZero
import Nuttall.DeficitIIFiveRankGeometry
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

private theorem d54_centralU_bound (e : ℝ) :
    |tempoA16CentralU e| ≤ 3/2 := by

  by_cases h : 0 ≤ e ∧ e*tempoA16L ≤ 1/4

  · have hv :=
      (tempoA16_central_spec h.1 h.2).1

    exact abs_le.mpr
      ⟨by linarith only [hv.1],hv.2⟩

  · unfold tempoA16CentralU

    rw [dif_neg h]

    norm_num

/-- D49 on the actual D29 rectangle.

The germ X is retained from D36.
The logarithm is chosen once, before q and
the two adjacent physical ranks. -/
theorem d54_physical_tuned_phase
    (t₀ B : ℝ)
    (hB : 0 < B)
    (α : ℂ)
    (hα : α^2 = I)
    (X : TempoParam → TempoJointSpace)
    (hX : AnalyticAt ℝ X (0,1))
    (hX0 : X (0,1) = tempoJointBase) :

    ∃ L : TempoParam → ℂ,

      AnalyticAt ℝ L (0,1) ∧

      ∃ C > 0, ∃ N > 0, ∃ r > 0,

      ∀ᶠ q : ℕ in atTop,
        ∀ hq : 0 < q,

        let e₀ := tempoPhysicalEps q hq t₀
        let l := d18Left B e₀

        3*e₀ < r ∧

        ∀ lam₁ lam₂ : ℝ,

          lam₁ < lam₂ →

          |lam₁-(1+e₀*tempoA16CentralU e₀)|
            ≤ 10/(q:ℝ) →

          |lam₂-(1+e₀*tempoA16CentralU e₀)|
            ≤ 10/(q:ℝ) →

          e₀/2 ≤ l →

          -- Common distance and exact log receipt.
          (∀ e ∈ Icc l e₀,
            ∀ lam ∈ Icc lam₁ lam₂,

              dist (e,lam) ((0,1):TempoParam)
                ≤ 3*e₀ ∧

              Complex.exp (L (e,lam)) =
                d17P B (X (e,lam)) ∧

              (L (e,lam)).re =
                Real.log ‖d17P B (X (e,lam))‖) ∧

          -- Direct D49 application to the
          -- original endpoint witnesses of D53.
          (∀ e₁ e₂ δ : ℝ,

            0 ≤ δ →
            e₁ ∈ Icc l e₀ →
            e₂ ∈ Icc l e₀ →
            e₁ < e₂ →

            (q:ℝ)*(lam₂-lam₁) = 1 →

            |(e₂-e₁)-(lam₂-lam₁)| ≤
              δ*(lam₂-lam₁) →

            ∀ A P : TempoParam → ℂ,

            A (e₁,lam₁) =
              d38Action B X (e₁,lam₁)+
                c18Period lam₁ →

            A (e₂,lam₂) =
              d38Action B X (e₂,lam₂)+
                c18Period lam₂ →

            P (e₁,lam₁) =
              d17P B (X (e₁,lam₁)) →

            P (e₂,lam₂) =
              d17P B (X (e₂,lam₂)) →

            let Θ (e lam : ℝ) :=
              tempoUnwrappedPhase (q:ℝ)
                (d38Action B X (e,lam))
                (L (e,lam))

            let Θlit (e lam : ℝ) :=
              tempoUnwrappedPhase (q:ℝ)
                (A (e,lam)) (L (e,lam))

            |Θ e₂ lam₂-Θ e₁ lam₁+2*B|
              ≤ 2*B*δ+
                ((q:ℝ)*C*3*e₀+N)*
                  ((2+δ)/(q:ℝ)) ∧

            Θlit e₂ lam₂-Θlit e₁ lam₁ =
              Θ e₂ lam₂-Θ e₁ lam₁+
                2*Real.pi ∧

            Complex.exp (L (e₁,lam₁)) =
              P (e₁,lam₁) ∧

            Complex.exp (L (e₂,lam₂)) =
              P (e₂,lam₂)) := by

  -- One exact logarithm of the D17 prefactor.
  obtain ⟨L,hL,NP,hNP,rP,hrP,H42⟩ :=
    d42_physical_prefactor_log_bounds
      B hB X hX hX0

  have hExp :
      ∀ᶠ p in 𝓝 ((0,1):TempoParam),
        Complex.exp (L p) =
          d17P B (X p) := by

    filter_upwards [
      Metric.ball_mem_nhds
        ((0,1):TempoParam) hrP]
      with p hp

    exact (H42 p hp).1

  obtain ⟨C,hC,N,hN,r,hr,H49⟩ :=
    d49_tuned_phase_difference
      B hB α hα X L hX hX0 hL hExp

  refine ⟨L,hL,C,hC,N,hN,r,hr,?_⟩

  filter_upwards [

    eventually_tempo_mesh_le_cubic t₀,

    eventually_tempo_physicalEps_small t₀
      (show (0:ℝ) < 1 by norm_num),

    eventually_tempo_physicalEps_small t₀
      (show 0 < min r rP/3 by positivity)]

    with q Hmesh Hsmall Hradius

  intro hq e₀ l

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  have he₀1 : e₀ ≤ 1 :=
    (Hsmall hq).le

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hRadius :
      3*e₀ < min r rP := by

    have J :=
      (lt_div_iff₀
        (show (0:ℝ) < 3 by norm_num)).mp
          (Hradius hq)

    linarith only [J]

  have hr' : 3*e₀ < r :=
    hRadius.trans_le (min_le_left _ _)

  have hrP' : 3*e₀ < rP :=
    hRadius.trans_le (min_le_right _ _)

  refine ⟨hr',?_⟩

  intro lam₁ lam₂ hlam hnear₁ hnear₂ hhalf

  have he₀3 : e₀^3 ≤ e₀ := by

    have hs : e₀^2 ≤ 1 := by
      simpa using
        pow_le_pow_left₀ he₀.le he₀1 2

    calc
      _ = e₀^2*e₀ := by ring
      _ ≤ 1*e₀ :=
        mul_le_mul_of_nonneg_right hs he₀.le
      _ = _ := one_mul _

  have hmesh : 10/(q:ℝ) ≤ e₀ :=
    (Hmesh hq).trans he₀3

  -- The whole rectangle, not just the two zeros.
  have hRect
      (e : ℝ) (he : e ∈ Icc l e₀)
      (lam : ℝ) (hl : lam ∈ Icc lam₁ lam₂) :

      dist (e,lam) ((0,1):TempoParam)
        ≤ 3*e₀ := by

    have hepos : 0 < e := by
      linarith only [he₀,hhalf,he.1]

    have hnear :
        |lam-(1+e₀*tempoA16CentralU e₀)|
          ≤ 10/(q:ℝ) := by

      apply abs_le.mpr

      exact ⟨
        by linarith only [
          (abs_le.mp hnear₁).1,hl.1],

        by linarith only [
          (abs_le.mp hnear₂).2,hl.2]⟩

    have hU :
        |e₀*tempoA16CentralU e₀|
          ≤ (3/2)*e₀ := by

      rw [abs_mul,abs_of_pos he₀]

      calc
        _ ≤ e₀*(3/2) :=
          mul_le_mul_of_nonneg_left
            (d54_centralU_bound e₀) he₀.le
        _ = _ := by ring

    have hLam : |lam-1| ≤ 3*e₀ := by

      rw [show lam-1 =
        (lam-(1+e₀*tempoA16CentralU e₀))+
          e₀*tempoA16CentralU e₀ by ring]

      calc
        _ ≤
            |lam-(1+e₀*tempoA16CentralU e₀)|+
              |e₀*tempoA16CentralU e₀| :=
          abs_add_le _ _

        _ ≤ 10/(q:ℝ)+(3/2)*e₀ :=
          add_le_add hnear hU

        _ ≤ 3*e₀ := by
          linarith only [hmesh,he₀.le]

    change
      max (dist e 0) (dist lam 1) ≤ 3*e₀

    apply max_le

    · rw [Real.dist_eq,sub_zero,
        abs_of_pos hepos]
      linarith only [he.2,he₀.le]

    · rw [Real.dist_eq]
      exact hLam

  refine ⟨?_,?_⟩

  · intro e he lam hl

    have hd := hRect e he lam hl

    have hp :
        (e,lam) ∈ ball ((0,1):TempoParam) rP :=
      mem_ball.mpr (hd.trans_lt hrP')

    exact ⟨hd,
      (H42 (e,lam) hp).1,
      (H42 (e,lam) hp).2.1⟩

  · intro e₁ e₂ δ hδ he₁ he₂ hmove
      hmeshStep hMotion A P
      hA₁ hA₂ hP₁ hP₂ Θ Θlit

    -- D53 provides the movement and exact
    -- endpoint identities. D49 is reused intact.
    obtain ⟨hPhase,hPeriod,hExp₁,hExp₂⟩ :=

      H49 (q:ℝ) e₀ l e₁ e₂
        lam₁ lam₂ 3 δ

        hqR (by norm_num) hδ hr'

        he₁ he₂ hmove hlam

        hmeshStep hMotion hRect

        A hA₁ hA₂

    exact ⟨hPhase,hPeriod,
      hExp₁.trans hP₁.symm,
      hExp₂.trans hP₂.symm⟩

end
end Nuttall.DeficitII
