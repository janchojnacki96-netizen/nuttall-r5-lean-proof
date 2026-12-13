import Nuttall.DeficitIIPhysicalActionStability
import Nuttall.DeficitIIPhysicalLogAmplitudeBudget
import Nuttall.DeficitIITuningParameterGuards
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- One-sided amplitude transport.

    No zero of the reference amplitude
    is required. -/
theorem a52_log_amplitude_transport
    {q e er L Cp Href : ℝ}
    {S Sr P Pr : ℂ}

    (hq : 0 < q)
    (he : 0 < e)
    (her : 0 < er)

    (hRatio : e ≤ 3*er)

    (hAction :
      |S.re-Sr.re| ≤ L*(20/q))

    (hP : |Real.log ‖P‖| ≤ Cp)
    (hPr : |Real.log ‖Pr‖| ≤ Cp)

    (hRef :
      -Href ≤ tempoLogAmplitude
        q er Sr (Complex.log Pr)) :

    -(Href+20*L+
        (3/2)*Real.log 3+2*Cp) ≤

      tempoLogAmplitude
        q e S (Complex.log P) := by

  have hLog :
      Real.log e ≤
        Real.log 3+Real.log er := by

    have E :=
      Real.log_le_log he hRatio

    rwa [Real.log_mul
      (by norm_num : (3:ℝ) ≠ 0)
      her.ne'] at E

  have hScaled :
      q*|S.re-Sr.re| ≤ 20*L := by

    calc
      _ ≤ q*(L*(20/q)) :=
        mul_le_mul_of_nonneg_left
          hAction hq.le

      _ = _ := by
        field_simp [hq.ne'] <;> ring

  have hActionLo :=
    mul_le_mul_of_nonneg_left
      (neg_abs_le (S.re-Sr.re))
      hq.le

  unfold tempoLogAmplitude at hRef ⊢

  rw [Complex.log_re] at hRef ⊢

  nlinarith only [
    hRef,hLog,hScaled,hActionLo,
    (abs_le.mp hP).1,
    (abs_le.mp hPr).2]

/-- Uniform lower normalization bound
    for the SAME supplied physical pair.

    Both members are compared with the
    SAME reference saddle at rank p. -/
theorem eventually_a52_same_pair_normalization
    (t₀ M A B Href : ℝ)
    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hA : 0 ≤ A)
    (hB : 0 < B) :

    ∃ L > 0,

    let H₀ :=
      Href+20*L+
        (3/2)*Real.log 3+
        2*d24LogBudget B

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (ec er e : ℝ),

        let e₀ :=
          tempoPhysicalEps q hq t₀

        |ec-e₀| ≤ M*e₀^3 →

        er ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        e ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        ∀ {lam lamPrev : ℝ}

          (Sr : TempoA16Saddle er lam)
          (S : TempoA16Saddle e lam)
          (T : TempoA16Saddle e lamPrev)

          (fr fS fT : ℝ → ℝ)
          (zr zS zT : ℂ),

          |Sr.a| ≤ A*er^3 →

          |S.a| ≤ A*e^3 →
          |T.a| ≤ A*e^3 →

          |lamPrev-lam| ≤ 1/(q:ℝ) →

          A52StationaryData Sr fr zr B →
          A52StationaryData S fS zS B →
          A52StationaryData T fT zT B →

          -Href ≤ tempoLogAmplitude
            (q:ℝ) er
            (d34Action B Sr fr zr)
            (Complex.log
              (d34Prefactor B Sr zr)) →

          -H₀ ≤ tempoLogAmplitude
            (q:ℝ) e
            (d34Action B S fS zS)
            (Complex.log
              (d34Prefactor B S zS)) ∧

          -H₀ ≤ tempoLogAmplitude
            (q:ℝ) e
            (d34Action B T fT zT)
            (Complex.log
              (d34Prefactor B T zT)) := by

  obtain ⟨F,r,hr,s,hs,L,hL,_,hLip,hIdent⟩ :=
    a52_physical_real_action_germ B

  let P := 3*tempoA16L+A+3
  let K := 16*B/7

  have hP : 0 < P := by
    dsimp [P,tempoA16L]
    positivity

  have hK : 0 < K := by
    unfold K
    positivity

  let σ := min (1/2:ℝ)
    (min (r/(2*P)) (s/(2*K)))

  have hσ : 0 < σ :=
    lt_min (by norm_num)
      (lt_min (by positivity) (by positivity))

  refine ⟨L,hL,?_⟩

  intro H₀

  filter_upwards [

    eventually_tempo_tuning_parameter_guards
      t₀ M 128 1 (1/2)
      ht₀ hM (by norm_num)
      (by norm_num) (by norm_num),

    eventually_tempo_physicalEps_small
      t₀ hσ,

    eventually_a47_physical_log_cost
      t₀ M A B 0
      ht₀ hM hA hB

    ] with q HWin HSmall HPref

  intro hq ec er e e₀ hcenter hrwin hwin
    lam lamPrev Sr S T
    fr fS fT zr zS zT
    har haS haT hPrev
    hDataR hDataS hDataT hRef

  obtain ⟨her,_,_,_,_,hrLo,hrHi,_⟩ :=
    HWin hq ec er hcenter hrwin

  obtain ⟨he,_,_,_,_,_,heHi,_⟩ :=
    HWin hq ec e hcenter hwin

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hErLo : e₀/2 ≤ er := by

    have E :=
      (le_div_iff₀ he₀).mp hrLo

    linarith only [E]

  have hErUp : er ≤ 2*e₀ := by

    have E :=
      (div_le_iff₀ he₀).mp hrHi

    linarith only [E,he₀]

  have hEup : e ≤ 2*e₀ := by

    have E :=
      (div_le_iff₀ he₀).mp heHi

    linarith only [E,he₀]

  have hRatio : e ≤ 3*er := by

    have E :=
      (div_le_iff₀ he₀).mp heHi

    linarith only [E,hErLo]

  have hSmall := HSmall hq

  have hHalf : e₀ < 1/2 :=
    hSmall.trans_le (min_le_left _ _)

  have her1 : er ≤ 1 := by
    linarith only [hErUp,hHalf]

  have he1 : e ≤ 1 := by
    linarith only [hEup,hHalf]

  have hParamSmall : P*(2*e₀) < r := by

    have E :=
      (lt_div_iff₀
        (show 0 < 2*P by positivity)).mp
        (hSmall.trans_le
          ((min_le_right _ _).trans
            (min_le_left _ _)))

    calc
      P*(2*e₀) = e₀*(2*P) := by ring
      _ < r := E

  have hRootSmall : K*(2*e₀) < s := by

    have E :=
      (lt_div_iff₀
        (show 0 < 2*K by positivity)).mp
        (hSmall.trans_le
          ((min_le_right _ _).trans
            (min_le_right _ _)))

    calc
      K*(2*e₀) = e₀*(2*K) := by ring
      _ < s := E

  -- Identify any supplied actual saddle
  -- with the SAME analytic action germ.

  have hOne {v l : ℝ}
      (R : TempoA16Saddle v l)
      (f : ℝ → ℝ)
      (z : ℂ)

      (hv : 0 < v)
      (hv1 : v ≤ 1)
      (hvUp : v ≤ 2*e₀)
      (ha : |R.a| ≤ A*v^3)

      (hData :
        A52StationaryData R f z B) :

      (v,l) ∈ ball ((0,1):TempoParam) r ∧

      (d34Action B R f z).re =
        F (v,l) := by

    have hNear :
        dist (a18Parameters R) a18P0 < r :=

      (a18_saddle_dist_le
        R hv.le hv1 hA ha).trans_lt
        ((mul_le_mul_of_nonneg_left
          hvUp hP.le).trans_lt hParamSmall)

    have hPoint :
        (v,l) ∈ ball ((0,1):TempoParam) r := by

      rw [mem_ball,Prod.dist_eq]

      exact max_lt
        (by simpa [a18Parameters,a18P0]
          using
            (dist_pi_lt_iff hr).mp hNear
              (6:Fin 7))
        (by simpa [a18Parameters,a18P0]
          using
            (dist_pi_lt_iff hr).mp hNear
              (5:Fin 7))

    have hzK : ‖z‖ ≤ K*v := by

      have E := hData.size

      rw [Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (mul_pos hB hv)] at E

      unfold K

      linarith only [E]

    have hzNear : z ∈ ball (0:ℂ) s := by

      rw [mem_ball,dist_zero_right]

      exact hzK.trans_lt
        ((mul_le_mul_of_nonneg_left
          hvUp hK.le).trans_lt hRootSmall)

    exact ⟨hPoint,
      hIdent R f z hv.le
        hPoint hzNear hData⟩

  obtain ⟨hNearR,hActR⟩ :=
    hOne Sr fr zr her her1 hErUp har hDataR

  obtain ⟨hNearS,hActS⟩ :=
    hOne S fS zS he he1 hEup haS hDataS

  obtain ⟨hNearT,hActT⟩ :=
    hOne T fT zT he he1 hEup haT hDataT

  -- Window distance, without assuming
  -- er is the amplitude-zero center.

  have hForward : e-er ≤ 20/(q:ℝ) := by

    calc
      _ ≤ (ec+10/(q:ℝ))-
          (ec-10/(q:ℝ)) :=
        sub_le_sub hwin.2 hrwin.1

      _ = _ := by ring

  have hBackward : er-e ≤ 20/(q:ℝ) := by

    calc
      _ ≤ (ec+10/(q:ℝ))-
          (ec-10/(q:ℝ)) :=
        sub_le_sub hrwin.2 hwin.1

      _ = _ := by ring

  have hMesh : |e-er| ≤ 20/(q:ℝ) :=

    abs_le.mpr
      ⟨by linarith only [hBackward],
       hForward⟩

  have hDistS :
      dist (e,lam) (er,lam) ≤
        20/(q:ℝ) := by

    rw [Prod.dist_eq,Real.dist_eq,dist_self]

    exact max_le hMesh (by positivity)

  have hDistT :
      dist (e,lamPrev) (er,lam) ≤
        20/(q:ℝ) := by

    rw [Prod.dist_eq]

    apply max_le

    · simpa only [Real.dist_eq] using hMesh

    · rw [Real.dist_eq]

      exact hPrev.trans
        (div_le_div_of_nonneg_right
          (by norm_num) hqR.le)

  have hMoveS :
      |(d34Action B S fS zS).re-
        (d34Action B Sr fr zr).re| ≤
          L*(20/(q:ℝ)) := by

    rw [hActS,hActR]

    exact
      (hLip (e,lam) hNearS
        (er,lam) hNearR).trans
          (mul_le_mul_of_nonneg_left
            hDistS hL.le)

  have hMoveT :
      |(d34Action B T fT zT).re-
        (d34Action B Sr fr zr).re| ≤
          L*(20/(q:ℝ)) := by

    rw [hActT,hActR]

    exact
      (hLip (e,lamPrev) hNearT
        (er,lam) hNearR).trans
          (mul_le_mul_of_nonneg_left
            hDistT hL.le)

  -- D26, through the actual A47a producer.
  -- All three prefactors are evaluated
  -- at their original stationary roots.

  have hPrefR :
      |Real.log ‖d34Prefactor B Sr zr‖| ≤
        d24LogBudget B :=

    (HPref hq ec er hcenter hrwin
      her1 Sr zr har hDataR.size).2.1

  have hPrefS :
      |Real.log ‖d34Prefactor B S zS‖| ≤
        d24LogBudget B :=

    (HPref hq ec e hcenter hwin
      he1 S zS haS hDataS.size).2.1

  have hPrefT :
      |Real.log ‖d34Prefactor B T zT‖| ≤
        d24LogBudget B :=

    (HPref hq ec e hcenter hwin
      he1 T zT haT hDataT.size).2.1

  exact ⟨

    a52_log_amplitude_transport
      hqR he her hRatio
      hMoveS hPrefS hPrefR hRef,

    a52_log_amplitude_transport
      hqR he her hRatio
      hMoveT hPrefT hPrefR hRef⟩

end
end Nuttall.DeficitII



