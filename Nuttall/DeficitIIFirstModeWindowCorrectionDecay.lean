import Nuttall.DeficitIIPhysicalBetaMargin
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Filter Set Asymptotics
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000

/-- Arbitrary fixed polynomial growth on the
    exact reference physical Lambert scale.

    Generalizes the existing cubic mesh proof. -/
theorem eventually_c77_reference_growth
    (t₀ : ℝ) (n : ℕ)
    (K : ℝ) (hK : 0 < K) :

    ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,

        K ≤ (q:ℝ)*
          (tempoPhysicalEps q hq t₀)^n := by

  let D := K*(2:ℝ)^n

  have hD : 0 < D := by
    unfold D
    positivity

  have hLog :
      Tendsto (fun q : ℕ => Real.log (q:ℝ))
        atTop atTop :=

    Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop

  have hPow :
      Tendsto
        (fun q : ℕ => Real.log (q:ℝ)^n/(q:ℝ))
        atTop (𝓝 0) :=

    (Real.isLittleO_pow_log_id_atTop
      (n := n)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop

  filter_upwards [

    hLog.eventually
      (eventually_ge_atTop
        (max 1 (tempoLambertOffset t₀))),

    (tendsto_order.1 hPow).2
      (1/D) (by positivity)

    ] with q H hsmall

  intro hq

  let W := tempoPhysicalW q hq t₀

  have hW : 0 < W :=
    tempo_physicalW_pos q hq t₀

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hEq :=
    tempo_physicalW_log_eq q hq t₀

  change W+Real.log W =
    Real.log (q:ℝ)+tempoLambertOffset t₀ at hEq

  have hL : 1 ≤ Real.log (q:ℝ) :=
    (le_max_left _ _).trans H

  have hC :
      tempoLambertOffset t₀ ≤ Real.log (q:ℝ) :=
    (le_max_right _ _).trans H

  -- Original Lambert upper bound.
  have hWup : W ≤ 2*Real.log (q:ℝ) := by

    by_cases h : 1 ≤ W

    · linarith only [hEq,hC,Real.log_nonneg h]

    · linarith only [hL,lt_of_not_ge h]

  have hWn :=
    pow_le_pow_left₀ hW.le hWup n

  have hSmall :=
    (div_lt_iff₀ hqR).mp hsmall

  have hKW : K*W^n ≤ (q:ℝ) := by

    calc
      _ ≤ K*(2*Real.log (q:ℝ))^n :=
        mul_le_mul_of_nonneg_left hWn hK.le

      _ = D*Real.log (q:ℝ)^n := by
        unfold D
        rw [mul_pow]
        ring

      _ ≤ D*((1/D)*(q:ℝ)) :=
        mul_le_mul_of_nonneg_left
          hSmall.le hD.le

      _ = _ := by
        field_simp [hD.ne'] <;> ring

  change K ≤ (q:ℝ)*(1/W)^n

  calc
    K ≤ (q:ℝ)/W^n :=
      (le_div_iff₀ (pow_pos hW n)).2 hKW

    _ = _ := by
      rw [div_pow,one_pow]
      ring

/-- Uniform physical epsilon comparison on
    the ORIGINAL D60 window filter. -/
theorem c77_window_eps_comparison
    (t₀ : ℝ) (ht₀ : 0 < t₀)
    (center : ℕ → Fin 5 → ℝ) :

    ∀ᶠ i in d60WindowFilter t₀ center,

      0 < i.e ∧ i.e ≤ 1 ∧
        d60Eps0 i/2 ≤ i.e := by

  have Hguard :=
    eventually_tempo_tuning_parameter_guards

      t₀ (2*(2*Real.log 2)^2) 128 1 (1/2)

      ht₀ (by positivity)
      (by norm_num) zero_lt_one (by norm_num)

  unfold d60WindowFilter

  apply Filter.eventually_comap.mpr

  filter_upwards [
    Hguard,
    eventually_tempo_physicalEps_small t₀
      (by norm_num : (0:ℝ) < 1/2)

    ] with q Hq Hsmall

  intro i hi
  subst q

  obtain ⟨he,_,_,_,_,hlo,hhi,_⟩ :=
    Hq i.hq (center i.q i.j) i.e
      i.close i.window

  have he₀ : 0 < d60Eps0 i :=
    tempo_physicalEps_pos i.q i.hq t₀

  have hLower :=
    (le_div_iff₀ he₀).mp hlo

  have hUpper :=
    (div_le_iff₀ he₀).mp hhi

  have hs : d60Eps0 i < 1/2 :=
    Hsmall i.hq

  exact ⟨he,
    by linarith only [hUpper,hs],
    by linarith only [hLower]⟩

/-- All fixed natural powers diverge,
    uniformly throughout the exact windows. -/
theorem c77_window_pow_growth
    (t₀ : ℝ) (ht₀ : 0 < t₀)
    (center : ℕ → Fin 5 → ℝ)
    (n : ℕ) :

    Tendsto
      (fun i : D60WindowPoint t₀ center =>
        (i.q:ℝ)*i.e^n)
      (d60WindowFilter t₀ center) atTop := by

  apply tendsto_atTop.2

  intro b

  let K := max 1 b*(2:ℝ)^n

  have hK : 0 < K := by
    unfold K
    positivity

  have hRef :
      ∀ᶠ i in d60WindowFilter t₀ center,

        K ≤ (i.q:ℝ)*(d60Eps0 i)^n := by

    unfold d60WindowFilter

    apply Filter.eventually_comap.mpr

    filter_upwards [
      eventually_c77_reference_growth t₀ n K hK
      ] with q Hq

    intro i hi
    subst q

    exact Hq i.hq

  filter_upwards [
    hRef,
    c77_window_eps_comparison t₀ ht₀ center

    ] with i href hi

  have he₀ : 0 < d60Eps0 i :=
    tempo_physicalEps_pos i.q i.hq t₀

  have hDouble : d60Eps0 i ≤ 2*i.e := by
    linarith only [hi.2.2]

  have hPn :=
    pow_le_pow_left₀ he₀.le hDouble n

  have hTwo : 0 < (2:ℝ)^n := by positivity

  have H :
      (2:ℝ)^n*max 1 b ≤
        (2:ℝ)^n*((i.q:ℝ)*i.e^n) := by

    calc
      _ = K := by unfold K; ring

      _ ≤ (i.q:ℝ)*(d60Eps0 i)^n := href

      _ ≤ (i.q:ℝ)*(2*i.e)^n :=
        mul_le_mul_of_nonneg_left
          hPn (Nat.cast_nonneg _)

      _ = _ := by rw [mul_pow]; ring

  exact (le_max_right 1 b).trans
    (by
      by_contra! h
      exact (not_lt_of_ge H) (mul_lt_mul_of_pos_left h hTwo))

/-- Includes the exact fractional exponent
    required by C76, and every fixed real N. -/
theorem c77_window_rpow_growth
    (t₀ : ℝ) (ht₀ : 0 < t₀)
    (center : ℕ → Fin 5 → ℝ)
    (s : ℝ) :

    Tendsto
      (fun i : D60WindowPoint t₀ center =>
        (i.q:ℝ)*i.e^s)
      (d60WindowFilter t₀ center) atTop := by

  obtain ⟨n,hn⟩ := exists_nat_ge s

  apply tendsto_atTop.2

  intro b

  filter_upwards [

    (tendsto_atTop.1
      (c77_window_pow_growth
        t₀ ht₀ center n)) b,

    c77_window_eps_comparison
      t₀ ht₀ center

    ] with i hb hi

  refine hb.trans ?_

  apply mul_le_mul_of_nonneg_left _
    (Nat.cast_nonneg _)

  rw [← Real.rpow_natCast i.e n]

  exact Real.rpow_le_rpow_of_exponent_ge
    hi.1 hi.2.1 hn

/-- Both explicit exponential absorption guards
    used in C76, with one common window threshold. -/
theorem c77_window_c76_guards
    (t₀ aL : ℝ)
    (ht₀ : 0 < t₀) (haL : 0 < aL)
    (center : ℕ → Fin 5 → ℝ) :

    ∀ᶠ i in d60WindowFilter t₀ center,

      0 < i.e ∧ i.e ≤ 1 ∧

      2 ≤ (i.q:ℝ)*(1/960:ℝ)^2*i.e^18 ∧

      2 ≤ (i.q:ℝ)*aL^2*i.e^18 := by

  let K := max
    (2/(1/960:ℝ)^2) (2/aL^2)

  filter_upwards [

    (tendsto_atTop.1
      (c77_window_pow_growth
        t₀ ht₀ center 18)) K,

    c77_window_eps_comparison
      t₀ ht₀ center

    ] with i hlarge hi

  have hV :
      2/(1/960:ℝ)^2 ≤ (i.q:ℝ)*i.e^18 :=
    (le_max_left _ _).trans hlarge

  have hL :
      2/aL^2 ≤ (i.q:ℝ)*i.e^18 :=
    (le_max_right _ _).trans hlarge

  refine ⟨hi.1,hi.2.1,?_,?_⟩

  · have H :=
      (div_le_iff₀
        (by norm_num : 0 < (1/960:ℝ)^2)).mp hV

    nlinarith only [H]

  · have H :=
      (div_le_iff₀ (pow_pos haL 2)).mp hL

    nlinarith only [H]

/-- Superpolynomial decay of the precise
    scalar correction scale.

    No represented-row asymptotic is used. -/
theorem c77_window_correction_littleO
    (t₀ : ℝ) (ht₀ : 0 < t₀)
    (center : ℕ → Fin 5 → ℝ)
    (N : ℝ) :

    (fun i : D60WindowPoint t₀ center =>
      1/((i.q:ℝ)*i.e^(27/2:ℝ)))

    =o[d60WindowFilter t₀ center]

    (fun i => i.e^N) := by

  rw [Asymptotics.isLittleO_iff]

  intro η hη

  have hLarge :=
    (tendsto_atTop.1
      (c77_window_rpow_growth
        t₀ ht₀ center (27/2+N))) (1/η)

  filter_upwards [
    hLarge,
    c77_window_eps_comparison t₀ ht₀ center

    ] with i hi hE

  have hq : 0 < (i.q:ℝ) := by
    exact_mod_cast i.hq

  have hDen :
      0 < (i.q:ℝ)*i.e^(27/2:ℝ) :=
    mul_pos hq
      (Real.rpow_pos_of_pos hE.1 _)

  rw [Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (one_div_nonneg.mpr hDen.le),
    abs_of_pos (Real.rpow_pos_of_pos hE.1 N)]

  apply (div_le_iff₀ hDen).2

  calc
    1 = η*(1/η) := by
      field_simp [hη.ne']

    _ ≤ η*((i.q:ℝ)*i.e^(27/2+N)) :=
      mul_le_mul_of_nonneg_left hi hη.le

    _ = _ := by
      rw [Real.rpow_add hE.1]
      ring

/-- Exact conversion of C76's denominator,
    without rounding its fractional exponent. -/
theorem c77_c76_scale_identity
    {e : ℝ} (he : 0 < e) :

    e^12*Real.sqrt (e^3) =
      e^(27/2:ℝ) := by

  have H :
      Real.sqrt (e^3) = e^(3/2:ℝ) := by

    rw [Real.sqrt_eq_rpow,
      ← Real.rpow_natCast_mul he.le 3 (1/2)]

    norm_num

  calc
    _ = e^(12:ℝ)*e^(3/2:ℝ) := by
      rw [H, show (12:ℝ) = ((12:ℕ):ℝ) by norm_num, Real.rpow_natCast]

    _ = _ := by
      rw [← Real.rpow_add he]
      norm_num

/-- The literal C76 denominator enjoys the
    same little-o estimate on D60. -/
theorem c77_window_c76_literal_littleO
    (t₀ : ℝ) (ht₀ : 0 < t₀)
    (center : ℕ → Fin 5 → ℝ)
    (N : ℝ) :

    (fun i : D60WindowPoint t₀ center =>
      1/((i.q:ℝ)*i.e^12*Real.sqrt (i.e^3)))

    =o[d60WindowFilter t₀ center]

    (fun i => i.e^N) := by

  rw [Asymptotics.isLittleO_iff]

  intro η hη

  have H :=
    (c77_window_correction_littleO
      t₀ ht₀ center N).bound hη

  filter_upwards [
    H,
    c77_window_eps_comparison
      t₀ ht₀ center

    ] with i hi hE

  rw [mul_assoc,c77_c76_scale_identity hE.1]

  exact hi

end
end Nuttall.DeficitII
