import Nuttall.DeficitIISignedEndpointWindowStability
import Nuttall.DeficitIITuningParameterGuards
import Nuttall.DeficitIIAdjacentSaddle
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set Metric Filter
open Nuttall.DeficitI
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- The A47 cubic margin survives the whole
    physical tuning window.

    er is ANY supplied reference point.
    No amplitude zero or center is assumed.

    The predecessor inherits the same slab
    by the actual A16 endpoint ordering. -/
theorem eventually_a48_same_window_safe_slab
    (t₀ M A B : ℝ)
    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hA : 0 ≤ A)
    (hB : 0 < B) :

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (ec er e : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |ec-e₀| ≤ M*e₀^3 →

        er ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        e ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        ∀ {lam : ℝ}
          (Sr : TempoA16Saddle er lam)
          (S : TempoA16Saddle e lam),

          |Sr.a| ≤ A*er^3 →
          |S.a| ≤ A*e^3 →

          |S.a-Sr.a| ≤ 3*|e-er| ∧

          |S.a-Sr.a| ≤ 60/(q:ℝ) ∧

          (-(17/24)*B^2*er^3 ≤ Sr.a →

            -(3/4)*B^2*e^3 ≤ S.a ∧

            ∀ {lamPrev : ℝ}
              (T : TempoA16Saddle e lamPrev),

              S.a ≤ T.a →

              -(3/4)*B^2*e^3 ≤ T.a) := by

  obtain ⟨r,hr,hStable⟩ :=
    a48_local_endpoint_stability

  let P := 3*tempoA16L+A+3

  have hP : 0 < P := by
    dsimp [P,tempoA16L]
    positivity

  let σ := min (1/2:ℝ) (r/(2*P))

  have hσ : 0 < σ :=
    lt_min (by norm_num)
      (div_pos hr (by positivity))

  -- Reserve the whole A47 margin.
  -- K = 1020 + 1440/B^2.

  let K :=
    24*(60+(17/24)*B^2*60)/B^2

  have hK : 0 < K := by
    dsimp [K]
    positivity

  filter_upwards [
    eventually_tempo_tuning_parameter_guards
      t₀ M 128 1 (1/2)
      ht₀ hM (by norm_num)
      (by norm_num) (by norm_num),

    eventually_tempo_physicalEps_small
      t₀ hσ,

    eventually_mellin_cubic_buffer K hK
    ] with q Hwin Hsmall HCubic

  intro hq ec er e e₀ hcenter hrwin hwin
    lam Sr S har ha

  obtain ⟨her,_,_,_,_,_,hrRatio,_⟩ :=
    Hwin hq ec er hcenter hrwin

  obtain ⟨he,ht,_,_,_,_,hRatio,hE,_⟩ :=
    Hwin hq ec e hcenter hwin

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hSmall := Hsmall hq

  have hHalf : e₀ < 1/2 :=
    hSmall.trans_le (min_le_left _ _)

  have hrUp : er ≤ 2*e₀ := by

    have H :=
      (div_le_iff₀ he₀).mp hrRatio

    linarith only [H,he₀]

  have heUp : e ≤ 2*e₀ := by

    have H :=
      (div_le_iff₀ he₀).mp hRatio

    linarith only [H,he₀]

  have her1 : er ≤ 1 := by
    linarith only [hrUp,hHalf]

  have he1 : e ≤ 1 := by
    linarith only [heUp,hHalf]

  -- A18 places BOTH actual endpoints
  -- inside the D19 neighborhood.

  have hPsmall : P*(2*e₀) < r := by

    have H :=
      (lt_div_iff₀
        (show 0 < 2*P by positivity)).mp
        (hSmall.trans_le (min_le_right _ _))

    nlinarith only [H]

  have hNearR :
      dist (a18Parameters Sr) a18P0 < r :=

    (a18_saddle_dist_le
      Sr her.le her1 hA har).trans_lt
      ((mul_le_mul_of_nonneg_left
        hrUp hP.le).trans_lt hPsmall)

  have hNear :
      dist (a18Parameters S) a18P0 < r :=

    (a18_saddle_dist_le
      S he.le he1 hA ha).trans_lt
      ((mul_le_mul_of_nonneg_left
        heUp hP.le).trans_lt hPsmall)

  have hLip :=
    hStable Sr S her.le he.le
      hNearR hNear

  -- Two arbitrary points in the SAME
  -- window are at distance at most 20/q.

  have hMesh : |e-er| ≤ 20/(q:ℝ) := by

    apply abs_le.mpr

    constructor
    · calc
        -(20/(q:ℝ)) = (ec - 10/(q:ℝ)) - (ec + 10/(q:ℝ)) := by ring
        _ ≤ e - er := sub_le_sub hwin.1 hrwin.2
    · calc
        e - er ≤ (ec + 10/(q:ℝ)) - (ec - 10/(q:ℝ)) := sub_le_sub hwin.2 hrwin.1
        _ = 20/(q:ℝ) := by ring

  have hMove : |S.a-Sr.a| ≤ 60/(q:ℝ) := by

    calc
      _ ≤ 3*|e-er| := hLip
      _ ≤ 3*(20/(q:ℝ)) :=
        mul_le_mul_of_nonneg_left
          hMesh (by norm_num)
      _ = _ := by ring

  -- The cubic scale also moves.

  have hFac₀ :
      0 ≤ er^2+er*e+e^2 := by positivity

  have hFac : er^2+er*e+e^2 ≤ 3 := by

    have H₁ : er^2 ≤ 1 := by
      simpa using
        pow_le_pow_left₀ her.le her1 2

    have H₂ : e^2 ≤ 1 := by
      simpa using
        pow_le_pow_left₀ he.le he1 2

    have H₃ : er*e ≤ 1 := by
      calc
        er*e ≤ 1*1 :=
          mul_le_mul her1 he1 he.le
            (by norm_num)
        _ = 1 := by norm_num

    linarith only [H₁,H₂,H₃]

  have hCube :
      |er^3-e^3| ≤ 60/(q:ℝ) := by

    rw [show er^3-e^3 =
      (er-e)*(er^2+er*e+e^2) by ring,
      abs_mul,abs_of_nonneg hFac₀,
      abs_sub_comm er e]

    calc
      _ ≤ |e-er| *3 :=
        mul_le_mul_of_nonneg_left
          hFac (abs_nonneg _)
      _ ≤ (20/(q:ℝ))*3 :=
        mul_le_mul_of_nonneg_right
          hMesh (by norm_num)
      _ = _ := by ring

  -- Existing Lambert cubic buffer,
  -- evaluated at the actual physical time.

  let t := tempoPhysicalTime q e

  have ht₀' : 0 < t := ht

  have hX :
      0 < Real.pi*Real.exp (4*t) :=
    mul_pos Real.pi_pos (Real.exp_pos _)

  have hπ :
      Real.pi ≤ Real.pi*Real.exp (4*t) := by

    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left
        (Real.one_le_exp
          (show 0 ≤ 4*t by
            linarith only [ht₀']))
        Real.pi_pos.le

  have hBuf : K ≤ (q:ℝ)*e^3 := by

    have H := HCubic hq hX hπ

    change
      K ≤ (q:ℝ)*
        (tempoCommonEps q hq t)^3 at H

    rwa [show tempoCommonEps q hq t = e
      from hE] at H

  -- The entire transport cost fits
  -- into the strict A47 cubic slack.

  have hCost :
      (60+(17/24)*B^2*60)/(q:ℝ) ≤
        (B^2/24)*e^3 := by

    have H :=
      (div_le_iff₀ (pow_pos hB 2)).mp
        (show
          24*(60+(17/24)*B^2*60)/B^2 ≤
            (q:ℝ)*e^3 from hBuf)

    apply (div_le_iff₀ hqR).mpr

    nlinarith only [H]

  have hErr :
      60/(q:ℝ)+
        (17/24)*B^2*(60/(q:ℝ)) ≤
          (B^2/24)*e^3 := by

    calc
      _ = (60+(17/24)*B^2*60)/(q:ℝ) :=
        by ring
      _ ≤ _ := hCost

  refine ⟨hLip,hMove,?_⟩

  intro hMargin

  have hCubeTerm :=
    mul_le_mul_of_nonneg_left
      (abs_le.mp hCube).2
      (show 0 ≤ (17/24)*B^2 by positivity)

  have hSafe :
      -(3/4)*B^2*e^3 ≤ S.a := by

    nlinarith only [
      hMargin,(abs_le.mp hMove).1,
      hCubeTerm,hErr]

  refine ⟨hSafe,?_⟩

  intro lamPrev T hOrder

  exact hSafe.trans hOrder

end
end Nuttall.DeficitII
