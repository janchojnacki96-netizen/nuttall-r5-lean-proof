import Nuttall.DeficitIIPhysicalTime
import Nuttall.DeficitIISignedContourAdapter
import Nuttall.DeficitIIFiveRankGeometry
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set Filter Metric
open scoped Topology

noncomputable section

/-- Scalar guards only.

A bounds the signed physical a.
The geometric and saddle hypotheses
are deliberately not stored here. -/
structure C27ScalarGuards
    (A c D J m η δ K e : ℝ) : Prop where

  eps_pos : 0 < e
  eps_le_one : e ≤ 1

  a_budget : 384*A*e^2 ≤ 1

  central : e ≤ 192*m*η

  collars :
    D*e^3+(J+1)*η+e^6 < 1/16

  branch :
    K*e*Real.sqrt e < 1

  shift :
    (max (3/δ) 24)*(D+6*J+7)*e^2 ≤
      (2*Real.log 2)*c/2

  clip :
    (max (3/δ) 24)*K*D*Real.sqrt e ≤
      (2*Real.log 2)*c/2

private theorem c27_eventually_lt
    (f : ℝ → ℝ) (b : ℝ)
    (hf : ContinuousAt f 0)
    (hzero : f 0 < b) :
    ∀ᶠ e in 𝓝 (0 : ℝ), f e < b :=
  hf.eventually_lt
    (show ContinuousAt
      (fun _ : ℝ => b) 0
      from continuousAt_const)
    hzero

/-- Choose all static constants before the
physical limit, then obtain one common
positive scalar radius. -/
theorem c27_choose_constants
    (A c D J m : ℝ)
    (hA : 0 ≤ A)
    (hc : 0 < c)
    (hD : 0 ≤ D)
    (hJ : 0 ≤ J)
    (hm : 0 < m) :

    ∃ η > 0, ∃ δ > 0, ∃ K > 0,

      δ ≤ 1/2 ∧
      2*δ ≤ m*η ∧
      (D+6*J+7)*(D*(1+1/m)) ≤ K^2 ∧

      ∃ r > 0,
        ∀ e ∈ Ioo (0 : ℝ) r,
          C27ScalarGuards
            A c D J m η δ K e := by

  let η : ℝ := 1/(64*(J+1))
  let δ : ℝ := min (1/2) (m*η/2)
  let L : ℝ := D+6*J+7
  let M : ℝ := max (3/δ) 24
  let N : ℝ := L*(D*(1+1/m))
  let K : ℝ := 1+N
  let B : ℝ := (2*Real.log 2)*c/2

  have hJ1 : 0 < J+1 := by
    linarith only [hJ]

  have hη : 0 < η := by
    unfold η
    positivity

  have hδ : 0 < δ := by
    unfold δ
    exact lt_min (by norm_num)
      (by positivity)

  have hδu : δ ≤ 1/2 :=
    min_le_left _ _

  have hδdepth : 2*δ ≤ m*η := by
    have H : δ ≤ m*η/2 :=
      min_le_right _ _
    linarith only [H]

  have hN : 0 ≤ N := by
    unfold N L
    positivity

  have hK : 0 < K := by
    unfold K
    linarith only [hN]

  have hroot :
      (D+6*J+7)*(D*(1+1/m)) ≤ K^2 := by
    change N ≤ (1+N)^2
    nlinarith only [hN,sq_nonneg N]

  have hηval :
      (J+1)*η = 1/64 := by
    unfold η
    field_simp [hJ1.ne'] <;> ring

  have hB : 0 < B := by
    unfold B
    have H := Real.log_pos
      (by norm_num : (1:ℝ) < 2)
    positivity

  -- All seven strict bounds hold
  -- simultaneously in a neighborhood of 0.

  have E₁ :
      ∀ᶠ e : ℝ in 𝓝 0, e < 1 :=
    c27_eventually_lt
      (fun e : ℝ => e) 1
      continuousAt_id (by norm_num)

  have E₂ :
      ∀ᶠ e : ℝ in 𝓝 0,
        384*A*e^2 < 1 :=
    c27_eventually_lt
      (fun e : ℝ => 384*A*e^2) 1
      (by fun_prop) (by norm_num)

  have E₃ :
      ∀ᶠ e : ℝ in 𝓝 0,
        e < 192*m*η :=
    c27_eventually_lt
      (fun e : ℝ => e) (192*m*η)
      continuousAt_id (by positivity)

  have E₄ :
      ∀ᶠ e : ℝ in 𝓝 0,
        D*e^3+(J+1)*η+e^6 < 1/16 :=
    c27_eventually_lt
      (fun e : ℝ =>
        D*e^3+(J+1)*η+e^6)
      (1/16)
      (by fun_prop)
      (by
        simpa [hηval] using
          (show (1/64:ℝ) < 1/16 by norm_num))

  have E₅ :
      ∀ᶠ e : ℝ in 𝓝 0,
        K*e*Real.sqrt e < 1 :=
    c27_eventually_lt
      (fun e : ℝ => K*e*Real.sqrt e) 1
      (((continuous_const.mul continuous_id).mul
        Real.continuous_sqrt).continuousAt)
      (by simp)

  have E₆ :
      ∀ᶠ e : ℝ in 𝓝 0,
        M*L*e^2 < B :=
    c27_eventually_lt
      (fun e : ℝ => M*L*e^2) B
      (by fun_prop)
      (by simpa using hB)

  have E₇ :
      ∀ᶠ e : ℝ in 𝓝 0,
        M*K*D*Real.sqrt e < B :=
    c27_eventually_lt
      (fun e : ℝ => M*K*D*Real.sqrt e) B
      ((continuous_const.mul
        Real.continuous_sqrt).continuousAt)
      (by simpa using hB)

  have hAll :
      ∀ᶠ e : ℝ in 𝓝 0,
        0 < e →
          C27ScalarGuards
            A c D J m η δ K e := by

    filter_upwards [E₁,E₂,E₃,E₄,E₅,E₆,E₇]
      with e H₁ H₂ H₃ H₄ H₅ H₆ H₇

    intro he

    exact ⟨he,H₁.le,H₂.le,H₃.le,
      H₄,H₅,H₆.le,H₇.le⟩

  obtain ⟨r,hr,hBall⟩ :=
    Metric.eventually_nhds_iff_ball.mp hAll

  refine ⟨η,hη,δ,hδ,K,hK,
    hδu,hδdepth,hroot,r,hr,?_⟩

  intro e he

  have hmem : e ∈ ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,
      sub_zero,abs_of_pos he.1]
    exact he.2

  exact hBall e hmem he.1

/-- Actual physical tuning windows converge
uniformly to zero.

Uses the existing physical Lambert scale
and the already audited cubic mesh bound.
No abstract tail hypothesis. -/
theorem eventually_c27_window_small
    (t₀ U r : ℝ)
    (ht₀ : 0 < t₀)
    (hU : 0 ≤ U)
    (hr : 0 < r) :

    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (ec e : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |ec-e₀| ≤ U*e₀^3 →
        e ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        e ∈ Ioo (0:ℝ) r := by

  have hU2 : 0 < U+2 := by
    linarith only [hU]

  let ρ : ℝ := min 1 (r/(U+2))

  have hρ : 0 < ρ :=
    lt_min zero_lt_one
      (div_pos hr hU2)

  filter_upwards [
    eventually_tempo_tuning_window_physical
      t₀ U ht₀ hU,
    eventually_tempo_mesh_le_cubic t₀,
    eventually_tempo_physicalEps_small t₀ hρ]
    with q Hphys Hmesh Hsmall

  intro hq ec e e₀ hcenter hwin

  obtain ⟨he,_,_,_⟩ :=
    Hphys hq ec e hcenter hwin

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  have he₀ρ : e₀ < ρ :=
    Hsmall hq

  have he₀1 : e₀ ≤ 1 :=
    he₀ρ.le.trans (min_le_left _ _)

  have he₀r : e₀ < r/(U+2) :=
    he₀ρ.trans_le (min_le_right _ _)

  have he₀2 : e₀^2 ≤ 1 := by
    simpa using
      pow_le_pow_left₀ he₀.le he₀1 2

  have he₀3 : e₀^3 ≤ e₀ := by
    calc
      _ = e₀*e₀^2 := by ring
      _ ≤ e₀*1 :=
        mul_le_mul_of_nonneg_left
          he₀2 he₀.le
      _ = _ := by ring

  have hmesh : 10/(q:ℝ) ≤ e₀^3 :=
    Hmesh hq

  have hclose :
      e ≤ e₀+(U+1)*e₀^3 := by
    linarith only [
      hwin.2,
      (abs_le.mp hcenter).2,
      hmesh]

  have hbound :
      e ≤ (U+2)*e₀ := by
    have H :=
      mul_le_mul_of_nonneg_left
        he₀3
        (show 0 ≤ U+1 by linarith)
    linarith only [hclose,H]

  have hlt : (U+2)*e₀ < r := by
    have H :=
      (lt_div_iff₀ hU2).mp he₀r
    simpa only [mul_comm] using H

  exact ⟨he,hbound.trans_lt hlt⟩

/-- Terminal eventual receipt: one choice of
constants, one common tail, every physical
tuning center and every point of its window. -/
theorem eventually_c27_caps_guards
    (t₀ U A c D J m : ℝ)
    (ht₀ : 0 < t₀)
    (hU : 0 ≤ U)
    (hA : 0 ≤ A)
    (hc : 0 < c)
    (hD : 0 ≤ D)
    (hJ : 0 ≤ J)
    (hm : 0 < m) :

    ∃ η > 0, ∃ δ > 0, ∃ K > 0,

      δ ≤ 1/2 ∧
      2*δ ≤ m*η ∧
      (D+6*J+7)*(D*(1+1/m)) ≤ K^2 ∧

      ∀ᶠ q : ℕ in atTop,
        ∀ (hq : 0 < q) (ec e : ℝ),

          let e₀ := tempoPhysicalEps q hq t₀

          |ec-e₀| ≤ U*e₀^3 →
          e ∈ Icc
            (ec-10/(q:ℝ))
            (ec+10/(q:ℝ)) →

          C27ScalarGuards
            A c D J m η δ K e := by

  obtain ⟨η,hη,δ,hδ,K,hK,
    hδu,hδdepth,hroot,r,hr,hguards⟩ :=
    c27_choose_constants
      A c D J m hA hc hD hJ hm

  refine ⟨η,hη,δ,hδ,K,hK,
    hδu,hδdepth,hroot,?_⟩

  filter_upwards [
    eventually_c27_window_small
      t₀ U r ht₀ hU hr]
    with q H

  intro hq ec e e₀ hcenter hwin

  exact hguards e
    (H hq ec e hcenter hwin)

/-- Translate the scalar guards to the actual
A16 saddle. This is where the physical
cubic bound for signed a enters. -/
theorem c27_actual_saddle_guards
    {e lam A c D J m η δ K : ℝ}
    (S : TempoA16Saddle e lam)
    (G : C27ScalarGuards
      A c D J m η δ K e)
    (ha : |S.a| ≤ A*e^3) :

    384*|S.a| ≤ e ∧
    K*e*Real.sqrt e < 2*S.u := by

  have hbudget :
      384*|S.a| ≤ e :=
    a17_vertical_budget
      G.eps_pos ha G.a_budget

  have hu : 1 ≤ 2*S.u := by
    linarith only [S.u_lower]

  exact ⟨hbudget,G.branch.trans_le hu⟩

end
end Nuttall.DeficitII
