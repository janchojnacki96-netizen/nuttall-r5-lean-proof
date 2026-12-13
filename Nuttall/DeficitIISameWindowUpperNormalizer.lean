import Nuttall.DeficitIIPhysicalNormalizationLower
import Nuttall.DeficitIISameWindowNormalizedMass
import Nuttall.DeficitIIReferenceZeroReceipt
import Nuttall.DeficitIISaddleExpNormalization
import Nuttall.DeficitIICentralEventualGuards
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI
open scoped Topology

noncomputable section

/-- Reverse A52 transport at the SAME reference
zero, then use the exact exponential identity. -/
theorem c49_upper_from_reference_zero
    {e er lam lamr : ℝ}
    (Sr : TempoA16Saddle er lamr)
    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (fr f : ℝ → ℝ)
    (zr z : ℂ)
    (L Cp m : ℝ)

    (hq : 0 < q)
    (he : 0 < e)
    (her : 0 < er)
    (hm : 0 < m)
    (hRatio : er ≤ 3*e) :

    let B := 2*Real.log 2
    let Ar := d34Action B Sr fr zr
    let Ac := d34Action B S f z
    let Pr := d34Prefactor B Sr zr
    let P := d34Prefactor B S z

    |Ac.re-Ar.re| ≤ L*(20/(q:ℝ)) →

    |Real.log ‖Pr‖| ≤ Cp →
    |Real.log ‖P‖| ≤ Cp →
    m ≤ ‖P‖ →

    tempoLogAmplitude
      (q:ℝ) er Ar (Complex.log Pr) = 0 →

    a54CentralNormalizer S q f
      (c18W S.a S.b z) /
        Real.sqrt (q:ℝ) ≤

      (Real.exp
        (20*L+(3/2)*Real.log 3+2*Cp)/m) *
          e^(3/2:ℝ) := by

  intro B Ar Ac Pr P
    hMove hPr hPlog hPlo hZero

  let H :=
    tempoLogAmplitude
      (q:ℝ) e Ac (Complex.log P)

  let H₀ := 20*L+(3/2)*Real.log 3+2*Cp

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  -- Reverse transport. Href := -H.
  -- Its input lower bound is an equality.
  have hBack :=
    a52_log_amplitude_transport
      (Href := -H)
      (S := Ar) (Sr := Ac)
      (P := Pr) (Pr := P)
      hqR her he hRatio
      (by rwa [abs_sub_comm])
      hPr hPlog
      (by simp [H])

  rw [hZero] at hBack

  have hH : H ≤ H₀ := by
    unfold H₀
    linarith only [hBack]

  have hP : P ≠ 0 :=
    norm_pos_iff.mp (hm.trans_le hPlo)

  have hExact :=
    tempoSaddle_exp_abs_normalized
      (q := (q:ℝ)) (e := e)
      (S := Ac) (P := P)
      (Aamp := H)
      hqR he hP
      (by unfold H tempoLogAmplitude; ring)

  have hN :
      a54CentralNormalizer S q f
        (c18W S.a S.b z) =
      Real.exp H * Real.sqrt (q:ℝ) *
        e^(3/2:ℝ) / ‖P‖ := by

    rw [a54_c44_normalizer_eq]

    change Real.exp ((q:ℝ)*Ac.re) = _

    simpa only [
      Complex.norm_exp,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,
      ← Real.sqrt_eq_rpow]
      using hExact

  have hsqrt : 0 < Real.sqrt (q:ℝ) :=
    Real.sqrt_pos.2 hqR

  have hepow : 0 ≤ e^(3/2:ℝ) :=
    Real.rpow_nonneg he.le _

  calc
    _ = Real.exp H*e^(3/2:ℝ)/‖P‖ := by
      rw [hN]
      field_simp [hsqrt.ne',
        (norm_pos_iff.mpr hP).ne'] <;> ring

    _ ≤ Real.exp H₀*e^(3/2:ℝ)/m :=
      div_le_div₀
        (mul_nonneg (Real.exp_pos _).le hepow)
        (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr hH) hepow)
        hm hPlo

    _ = _ := by unfold H₀; ring

/-- Uniform upper normalization in the actual
A55-centered tuning window.

The target can be either member of the
adjacent pair. No new stationary root
or reference zero is selected. -/
theorem eventually_c49_same_window_upper
    (t₀ M A : ℝ)
    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hA : 0 ≤ A) :

    let B := 2*Real.log 2

    ∃ C > 0,

    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (er e : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |er-e₀| ≤ M*e₀^3 →

        e ∈ Icc
          (er-10/(q:ℝ))
          (er+10/(q:ℝ)) →

        ∀ {lamr lam : ℝ}
          (Sr : TempoA16Saddle er lamr)
          (S : TempoA16Saddle e lam)
          (fr f : ℝ → ℝ)
          (zr z : ℂ),

          |Sr.a| ≤ A*er^3 →
          |S.a| ≤ A*e^3 →

          |lam-lamr| ≤ 1/(q:ℝ) →

          A52StationaryData Sr fr zr B →
          A52StationaryData S f z B →

          tempoLogAmplitude
            (q:ℝ) er
            (d34Action B Sr fr zr)
            (Complex.log
              (d34Prefactor B Sr zr)) = 0 →

          a54CentralNormalizer S q f
            (c18W S.a S.b z) /
              Real.sqrt (q:ℝ) ≤
                C*e^(3/2:ℝ) := by

  intro B

  have hB : 0 < B := by
    unfold B
    exact mul_pos (by norm_num)
      (Real.log_pos (by norm_num))

  obtain ⟨F,r,hr,s,hs,L,hL,_,hLip,hIdent⟩ :=
    a52_physical_real_action_germ B

  obtain ⟨rP,hrP,hPref⟩ :=
    d26_joint_prefactor_budget B hB

  let D := d25JointSize B A
  let ρ := min (min r s) (min rP 1)
  let σ := min 1 (ρ/D)

  have hD : 0 < D := by
    unfold D d25JointSize
    exact (show 0 < 16*B/7 by positivity
      ).trans_le (le_max_right _ _)

  have hρ : 0 < ρ :=
    lt_min (lt_min hr hs)
      (lt_min hrP zero_lt_one)

  have hσ : 0 < σ :=
    lt_min zero_lt_one (div_pos hρ hD)

  have hρr : ρ ≤ r :=
    (min_le_left _ _).trans (min_le_left _ _)

  have hρs : ρ ≤ s :=
    (min_le_left _ _).trans (min_le_right _ _)

  have hρP : ρ ≤ min rP 1 :=
    min_le_right _ _

  let m := d24PLower B

  have hm : 0 < m := by
    unfold m d24PLower
    positivity

  refine ⟨
    Real.exp
      (20*L+(3/2)*Real.log 3+
        2*d24LogBudget B)/m,
    by positivity,?_⟩

  filter_upwards [
    eventually_c27_window_small
      t₀ M σ ht₀ hM hσ,
    eventually_tempo_tuning_parameter_guards
      t₀ M 128 1 (1/2)
      ht₀ hM (by norm_num)
      (by norm_num) (by norm_num)
    ] with q HSmall HWin

  intro hq er e e₀ hcenter hwin
    lamr lam Sr S fr f zr z
    har ha hLam hDataR hData hZero

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have h10 : 0 ≤ 10/(q:ℝ) := by
    positivity

  have hrwin :
      er ∈ Icc
        (er-10/(q:ℝ))
        (er+10/(q:ℝ)) :=
    ⟨by linarith,by linarith⟩

  obtain ⟨her,_,_,_,_,_,hrHi,_⟩ :=
    HWin hq er er hcenter hrwin

  obtain ⟨he,_,_,_,_,heLo,_,_⟩ :=
    HWin hq er e hcenter hwin

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  have hRatio : er ≤ 3*e := by
    have H₁ := (div_le_iff₀ he₀).mp hrHi
    have H₂ := (le_div_iff₀ he₀).mp heLo
    linarith only [H₁,H₂]

  -- One common A52/D26 neighborhood.
  -- Reuse the original supplied stationary data.
  have hOne {v l : ℝ}
      (R : TempoA16Saddle v l)
      (χ : ℝ → ℝ) (ζ : ℂ)

      (hvwin :
        v ∈ Icc
          (er-10/(q:ℝ))
          (er+10/(q:ℝ)))

      (hRa : |R.a| ≤ A*v^3)
      (hDataV : A52StationaryData R χ ζ B) :

      (v,l) ∈ ball ((0,1):TempoParam) r ∧

      (d34Action B R χ ζ).re = F (v,l) ∧

      m ≤ ‖d34Prefactor B R ζ‖ ∧

      |Real.log ‖d34Prefactor B R ζ‖| ≤
        d24LogBudget B := by

    have hv := HSmall hq er v hcenter hvwin

    have hv1 : v ≤ 1 :=
      hv.2.le.trans (min_le_left _ _)

    have hSize : D*v < ρ := by
      have H :=
        (lt_div_iff₀ hD).mp
          (hv.2.trans_le (min_le_right _ _))
      simpa only [mul_comm] using H

    have hNear :
        dist (a18Parameters R) a18P0 < r := by
      calc
        _ ≤ (3*tempoA16L+A+3)*v :=
          a18_saddle_dist_le
            R hv.1.le hv1 hA hRa
        _ ≤ D*v :=
          mul_le_mul_of_nonneg_right
            (le_max_left _ _) hv.1.le
        _ < _ := hSize.trans_le hρr

    have hPoint :
        (v,l) ∈ ball ((0,1):TempoParam) r := by
      rw [mem_ball,Prod.dist_eq]
      exact max_lt
        (by simpa [a18Parameters,a18P0] using
          (dist_pi_lt_iff hr).mp hNear (6:Fin 7))
        (by simpa [a18Parameters,a18P0] using
          (dist_pi_lt_iff hr).mp hNear (5:Fin 7))

    have hzNear : ζ ∈ ball (0:ℂ) s := by
      have H := hDataV.size
      rw [Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (mul_pos hB hv.1)] at H
      rw [mem_ball,dist_zero_right]
      calc
        ‖ζ‖ ≤ (16*B/7)*v := by linarith only [H]
        _ ≤ D*v :=
          mul_le_mul_of_nonneg_right
            (le_max_right _ _) hv.1.le
        _ < _ := hSize.trans_le hρs

    have hJoint :=
      (d25_physical_joint_ball
        (B := B) (C := A)
        (r := rP) (z := ζ)
        R hB.le hv.1.le hv1 hA hRa
        hDataV.size
        (hSize.trans_le hρP)).1

    have HP := hPref _ hJoint

    exact ⟨hPoint,
      hIdent R χ ζ hv.1.le hPoint hzNear hDataV,
      HP.1,HP.2.2.2⟩

  obtain ⟨hNearR,hActR,_,hLogR⟩ :=
    hOne Sr fr zr hrwin har hDataR

  obtain ⟨hNearS,hActS,hLowerP,hLogS⟩ :=
    hOne S f z hwin ha hData

  have hMesh : |e-er| ≤ 10/(q:ℝ) := by
    apply abs_le.mpr
    exact ⟨by linarith only [hwin.1],
      by linarith only [hwin.2]⟩

  have hDist :
      dist (e,lam) (er,lamr) ≤ 20/(q:ℝ) := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact max_le
      (hMesh.trans
        (div_le_div_of_nonneg_right
          (by norm_num) hqR.le))
      (hLam.trans
        (div_le_div_of_nonneg_right
          (by norm_num) hqR.le))

  have hMove :
      |(d34Action B S f z).re-
        (d34Action B Sr fr zr).re| ≤
          L*(20/(q:ℝ)) := by
    rw [hActS,hActR]
    exact
      (hLip (e,lam) hNearS
        (er,lamr) hNearR).trans
        (mul_le_mul_of_nonneg_left hDist hL.le)

  exact c49_upper_from_reference_zero
    Sr S q fr f zr z
    L (d24LogBudget B) m
    hq he her hm hRatio
    hMove hLogR hLogS hLowerP hZero

end
end Nuttall.DeficitII
