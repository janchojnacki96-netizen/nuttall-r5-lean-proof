import Nuttall.DeficitIISzegoFactorUniform
import Nuttall.DeficitIIPrefactorUniformBudget
import Nuttall.DeficitIIPhysicalJointNeighborhood
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

/-- All three regular D17 factors satisfy the
D24 bounds on one common joint neighborhood. -/
theorem d26_joint_prefactor_budget
    (B : ℝ) (hB : 0 < B) :
    ∃ r > 0, ∀ x ∈ ball tempoJointBase r,
      d24PLower B ≤ ‖d17P B x‖ ∧
      ‖d17P B x‖ ≤ d24PUpper B ∧
      d17P B x ≠ 0 ∧
      |Real.log ‖d17P B x‖| ≤
        d24LogBudget B := by

  obtain ⟨rF,hrF,hF⟩ :=
    d21_szego_factor_uniform

  have hp :
      AnalyticAt ℂ
        (fun x : TempoJointSpace => x.1 1)
        tempoJointBase :=
    (((ContinuousLinearMap.proj (1 : Fin 7) :
        TempoJointParams →L[ℂ] ℂ)).comp
        (ContinuousLinearMap.fst ℂ
          TempoJointParams ℂ)).analyticAt _

  have hz :
      AnalyticAt ℂ
        (fun x : TempoJointSpace => x.2)
        tempoJointBase :=
    analyticAt_snd

  have hsq :
      AnalyticAt ℂ c18Square tempoJointBase :=
    analyticAt_fst.prod (hz.pow 2)

  have hsq0 :
      c18Square tempoJointBase = tempoJointBase := by
    simp [c18Square,tempoJointBase]

  have hHs :
      AnalyticAt ℂ d17Hs tempoJointBase := by
    have H :
        AnalyticAt ℂ tempoJointH
          (c18Square tempoJointBase) := by
      rw [hsq0]
      exact tempoJointH_analytic
    change AnalyticAt ℂ
      (tempoJointH ∘ c18Square) tempoJointBase
    exact H.comp hsq

  have hHt :
      AnalyticAt ℂ d17Ht tempoJointBase := by
    have H :
        AnalyticAt ℂ (jointDt tempoJointH)
          (c18Square tempoJointBase) := by
      rw [hsq0]
      exact jointDt_analytic _ _ tempoJointH_analytic
    change AnalyticAt ℂ
      ((jointDt tempoJointH) ∘ c18Square)
        tempoJointBase
    exact H.comp hsq

  have hBc : (B : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hB.ne'

  have hden :
      AnalyticAt ℂ
        (fun x : TempoJointSpace =>
          2*(B : ℂ)^2*(2*x.1 1+x.2^2))
        tempoJointBase :=
    analyticAt_const.mul
      ((analyticAt_const.mul hp).add (hz.pow 2))

  have hden0 :
      2*(B : ℂ)^2*
        (2*tempoJointBase.1 1+
          tempoJointBase.2^2) ≠ 0 := by
    norm_num [tempoJointBase,hBc]

  have hG :
      AnalyticAt ℂ (d17G B) tempoJointBase := by
    unfold d17G
    exact (hp.mul (hHs.pow 2)).div hden hden0

  have hQ :
      AnalyticAt ℂ (d17Q B) tempoJointBase := by
    unfold d17Q
    exact ((hHs.pow 2).add
      (((analyticAt_const.mul (hz.pow 2)).mul
        hHs).mul hHt)).div_const

  -- Exact central values, as in the green D17.
  have hsqrt : Real.sqrt (2*(2 : ℝ)) = 2 := by
    rw [show (2 : ℝ)*2 = 2^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

  have hH0 : tempoJointH tempoJointBase = 1 := by
    have H := tempoJointH_literal 0 2 1 1 2 0 0
    rw [tempoSaddleH_limit_value] at H
    simpa [tempoJointBase,hsqrt] using H

  have hHs0 : d17Hs tempoJointBase = 1 := by
    simp only [d17Hs,hsq0,hH0]

  have hG0 :
      d17G B tempoJointBase =
        1/(4*(B : ℂ)^2) := by
    rw [d17G,hHs0]
    norm_num [tempoJointBase] <;>
      field_simp [hBc] <;> ring

  have hQ0 :
      d17Q B tempoJointBase =
        -I/(2*(B : ℂ)) := by
    rw [d17Q,hHs0]
    norm_num [tempoJointBase] <;>
      field_simp [hBc,Complex.I_ne_zero] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

  have hg0 :
      ‖d17G B tempoJointBase‖ = 1/(4*B^2) := by
    rw [hG0]
    norm_num [norm_div,norm_mul,Complex.norm_pow,
      Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hB]

  have hq0 :
      ‖d17Q B tempoJointBase‖ = 1/(2*B) := by
    rw [hQ0]
    norm_num [norm_div,norm_mul,norm_neg,
      Complex.norm_I,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hB]

  have hg := hG.continuousAt.norm
  have hq := hQ.continuousAt.norm

  have hB2 : 0 < B^2 := pow_pos hB 2

  have hglo :
      ∀ᶠ x in 𝓝 tempoJointBase,
        1/(24*B^2) < ‖d17G B x‖ :=
    continuousAt_const.eventually_lt hg (by
      rw [hg0]
      apply (div_lt_div_iff₀
        (by positivity) (by positivity)).2
      nlinarith only [hB2])

  have hghi :
      ∀ᶠ x in 𝓝 tempoJointBase,
        ‖d17G B x‖ < 9/(8*B^2) :=
    hg.eventually_lt continuousAt_const (by
      rw [hg0]
      apply (div_lt_div_iff₀
        (by positivity) (by positivity)).2
      nlinarith only [hB2])

  have hqlo :
      ∀ᶠ x in 𝓝 tempoJointBase,
        1/(4*B) < ‖d17Q B x‖ :=
    continuousAt_const.eventually_lt hq (by
      rw [hq0]
      apply (div_lt_div_iff₀
        (by positivity) (by positivity)).2
      linarith only [hB])

  have hqhi :
      ∀ᶠ x in 𝓝 tempoJointBase,
        ‖d17Q B x‖ < 3/(4*B) :=
    hq.eventually_lt continuousAt_const (by
      rw [hq0]
      apply (div_lt_div_iff₀
        (by positivity) (by positivity)).2
      linarith only [hB])

  obtain ⟨rG,hrG,hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp
      (hglo.and (hghi.and (hqlo.and hqhi)))

  refine ⟨min rF rG,lt_min hrF hrG,?_⟩

  intro x hx

  obtain ⟨hflo,hfhi⟩ :=
    hF x (ball_subset_ball (min_le_left _ _) hx)

  obtain ⟨hglo,hghi,hqlo,hqhi⟩ :=
    hball x (ball_subset_ball (min_le_right _ _) hx)

  exact (d24_prefactor_uniform_budget B x hB
    hflo hfhi hglo.le hghi.le hqlo.le hqhi.le).2

/-- Direct physical receipt on the entire D25
real tuning box, with the original C18 chart.

No tuned center or amplitude-zero assumption. -/
theorem eventually_d26_physical_prefactor_budget
    (t₀ M B : ℝ)
    (hM : 0 ≤ M)
    (hB : 0 < B) :
    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (e lam : ℝ),

      let e₀ := tempoPhysicalEps q hq t₀

      |e-e₀| ≤ (M+1)*e₀^3 →

      |lam-(1+e₀*tempoA16CentralU e₀)| ≤
        10/(q:ℝ) →

      ∀ (S : TempoA16Saddle e lam) (z : ℂ),

        (7/16 : ℝ)*‖z‖ ≤
          ‖((B*e : ℝ) : ℂ)‖ →

        let x :=
          (c18Params S.a S.b S.u S.h S.R e,z)

        d24PLower B ≤ ‖d17P B x‖ ∧
        ‖d17P B x‖ ≤ d24PUpper B ∧
        d17P B x ≠ 0 ∧
        |Real.log ‖d17P B x‖| ≤
          d24LogBudget B := by

  obtain ⟨r,hr,hbudget⟩ :=
    d26_joint_prefactor_budget B hB

  filter_upwards [
    eventually_d25_physical_joint_ball
      t₀ M B r hM hB hr]
    with q H

  intro hq e lam e₀ hclose hlam S z hz

  obtain ⟨_,_,_,hAll⟩ :=
    H hq e lam hclose hlam

  obtain ⟨_,hx,_⟩ := hAll S z hz

  exact hbudget _ hx

end
end Nuttall.DeficitII
