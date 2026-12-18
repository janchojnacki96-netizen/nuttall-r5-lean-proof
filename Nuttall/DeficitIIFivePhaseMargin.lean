import Nuttall.DeficitIIFivePhaseCover
import Nuttall.DeficitIICentralAmplitudeScale
import Nuttall.DeficitIICentralAmplitudeZero
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set Filter
open scoped Topology

noncomputable section

local notation "B" => (2*Real.log 2)

/-- Fixed strict radius for the physical cover. -/
def d57PhaseRadius : ℝ :=
  (B+fivePhaseRadius)/2

theorem d57_phase_radius_bounds :
    fivePhaseRadius < d57PhaseRadius ∧
    d57PhaseRadius < B := by

  have h : fivePhaseRadius < B :=
    fivePhase_gap_and_order.2.1

  unfold d57PhaseRadius

  constructor <;> linarith only [h]

/-- Uniform smallness of the EXACT D56 budgets.

No new zero selection, phase estimates or
Lambert asymptotics. -/
theorem eventually_d57_phase_margin
    (t₀ K N C Nθ : ℝ)
    (hK : 0 ≤ K)
    (hN : 0 ≤ N)
    (hC : 0 ≤ C)
    (hNθ : 0 ≤ Nθ) :

    ∃ D > 0, ∃ T > 0,

    ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,

      let e₀ := tempoPhysicalEps q hq t₀
      let l := d18Left B e₀

      let δ :=
        (2*K*(q:ℝ)*e₀^2+
          2*(N+2)/e₀+N+
          2*B*(q:ℝ)*(e₀-l))/
            (B*(q:ℝ)*e₀/2)

      let τ :=
        2*B*δ+
          ((q:ℝ)*C*3*e₀+Nθ)*
            ((2+δ)/(q:ℝ))

      0 ≤ δ ∧ δ ≤ D*e₀ ∧

      0 ≤ τ ∧ τ ≤ T*e₀ ∧

      fivePhaseRadius+4*τ
        ≤ d57PhaseRadius ∧

      d57PhaseRadius < B := by

  have hB : 0 < B :=
    mul_pos (by norm_num)
      (Real.log_pos (by norm_num))

  have hdB : fivePhaseRadius < B :=
    fivePhase_gap_and_order.2.1

  let U :=
    2*K+2*(N+2)+N+4*B^3

  let D := 2*U/B

  let T :=
    2*B*D+(3*C+Nθ)*(2+D)

  have hU : 0 < U := by
    dsimp [U]
    positivity

  have hD : 0 < D := by
    dsimp [D]
    positivity

  have hT : 0 < T := by
    dsimp [T]
    positivity

  refine ⟨D,hD,T,hT,?_⟩

  filter_upwards [

    eventually_tempo_mesh_le_cubic t₀,

    eventually_tempo_physicalEps_small t₀
      (show (0:ℝ)<1 by norm_num),

    eventually_tempo_physicalEps_small t₀
      (div_pos (sub_pos.mpr hdB)
        (show 0 < 8*(T+1) by positivity))]

    with q Hmesh Hsmall Hmargin

  intro hq e₀ l δ τ

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have he₀1 : e₀ ≤ 1 :=
    (Hsmall hq).le

  have he₂ : e₀^2 ≤ e₀ := by

    nlinarith only [
      mul_nonneg he₀.le
        (sub_nonneg.mpr he₀1)]

  have he₃ : e₀^3 ≤ e₀^2 := by

    have J :=
      mul_le_mul_of_nonneg_left
        he₀1 (sq_nonneg e₀)

    nlinarith only [J]

  -- Existing Lambert mesh: 10/q ≤ e₀³.
  have hq₃ : 1 ≤ (q:ℝ)*e₀^3 := by

    have J :=
      (div_le_iff₀ hqR).mp (Hmesh hq)

    nlinarith only [J]

  have hq₂ : 1 ≤ (q:ℝ)*e₀^2 :=
    hq₃.trans
      (mul_le_mul_of_nonneg_left
        he₃ hqR.le)

  have hInvE : 1/e₀ ≤ (q:ℝ)*e₀^2 := by

    apply (div_le_iff₀ he₀).mpr

    nlinarith only [hq₃]

  have hInvQ : 1/(q:ℝ) ≤ e₀ := by

    calc
      _ ≤ 10/(q:ℝ) :=
        div_le_div_of_nonneg_right
          (by norm_num) hqR.le

      _ ≤ e₀^3 := Hmesh hq

      _ ≤ e₀ := he₃.trans he₂

  -- Exact D29 interval length.
  have hgap : e₀-l = 2*B^2*e₀^3 := by
    dsimp [l,d18Left]
    ring

  have hgap₀ : 0 ≤ e₀-l := by
    rw [hgap]
    positivity

  have hDen : 0 < B*(q:ℝ)*e₀/2 := by
    positivity

  have hδ₀ : 0 ≤ δ := by
    dsimp only [δ]
    positivity

  have hPenalty :
      2*(N+2)/e₀ ≤
        2*(N+2)*((q:ℝ)*e₀^2) := by

    calc
      _ = 2*(N+2)*(1/e₀) := by ring

      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          hInvE (by positivity)

  have hNscale :
      N ≤ N*((q:ℝ)*e₀^2) := by

    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hq₂ hN

  have hShift :
      2*B*(q:ℝ)*(e₀-l) ≤
        4*B^3*((q:ℝ)*e₀^2) := by

    rw [hgap]

    have J :=
      mul_le_mul_of_nonneg_left he₃
        (show 0 ≤ 4*B^3*(q:ℝ) by positivity)

    nlinarith only [J]

  -- Exact D48/D56 motion budget.
  have hδ : δ ≤ D*e₀ := by

    dsimp only [δ]

    apply (div_le_iff₀ hDen).mpr

    calc
      _ ≤ U*(q:ℝ)*e₀^2 := by

        dsimp only [U]

        nlinarith only [
          hPenalty,hNscale,hShift]

      _ = D*e₀*(B*(q:ℝ)*e₀/2) := by

        dsimp only [D]

        field_simp [hB.ne'] <;> ring

  have hδD : δ ≤ D := by
    have H : D * e₀ ≤ D * (1 : ℝ) := mul_le_mul_of_nonneg_left he₀1 hD.le
    exact hδ.trans (H.trans_eq (mul_one D))

  -- D54 phase error divided by q.
  have hPhaseBudget :

      ((q:ℝ)*C*3*e₀+Nθ)/(q:ℝ)
        ≤ (3*C+Nθ)*e₀ := by

    calc
      _ = 3*C*e₀+Nθ*(1/(q:ℝ)) := by
        field_simp [hqR.ne'] <;> ring

      _ ≤ 3*C*e₀+Nθ*e₀ :=
        add_le_add_right
          (mul_le_mul_of_nonneg_left
            hInvQ hNθ) _

      _ = _ := by ring

  have hτ₀ : 0 ≤ τ := by
    dsimp only [τ]
    positivity

  -- Exact D56 phase budget.
  have hτ : τ ≤ T*e₀ := by

    calc
      τ =
          2*B*δ+
          (((q:ℝ)*C*3*e₀+Nθ)/(q:ℝ))*
            (2+δ) := by

        dsimp only [τ]
        ring

      _ ≤
          2*B*(D*e₀)+
          ((3*C+Nθ)*e₀)*(2+D) :=

        add_le_add

          (mul_le_mul_of_nonneg_left
            hδ (by positivity))

          (mul_le_mul
            hPhaseBudget
            (add_le_add_right hδD 2)
            (by positivity)
            (by positivity))

      _ = T*e₀ := by

        dsimp only [T]
        ring

  -- Leave HALF of the ideal strict margin.
  have hMargin :
      fivePhaseRadius+4*τ
        ≤ d57PhaseRadius := by

    have J :=
      (lt_div_iff₀
        (show 0 < 8*(T+1) by positivity)).mp
          (Hmargin hq)

    have Jτ :=
      mul_le_mul_of_nonneg_left
        hτ (show (0:ℝ) ≤ 4 by norm_num)

    unfold d57PhaseRadius

    nlinarith only [J,Jτ,he₀.le]

  exact ⟨hδ₀,hδ,hτ₀,hτ,hMargin,
    d57_phase_radius_bounds.2⟩

/-- Keep exactly the physical index selected by
the existing five-phase cover. -/
theorem d57_retain_cover_witness
    (a : Fin 5 → ℝ)
    (x τ : ℝ)
    (j : Fin 5)
    (wrap : Bool)

    (hcover :
      |x-fivePhaseLift a j wrap|
        ≤ fivePhaseRadius+4*τ)

    (hmargin :
      fivePhaseRadius+4*τ
        ≤ d57PhaseRadius) :

    |x-fivePhaseLift a j wrap|
      ≤ d57PhaseRadius ∧

    |x-fivePhaseLift a j wrap| < B := by

  have H := hcover.trans hmargin

  exact ⟨H,
    H.trans_lt d57_phase_radius_bounds.2⟩

end
end Nuttall.DeficitII
