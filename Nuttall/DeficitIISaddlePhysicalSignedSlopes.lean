import Nuttall.DeficitIISaddleRealEpsDerivative
import Nuttall.DeficitIISaddleRealCoefficientBounds
import Nuttall.DeficitIISaddleRealLambdaDerivative
import Nuttall.DeficitIISaddleSignedAmplitudeSlopes
import Nuttall.DeficitIIAmplitudeDominanceScale
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

/-- Uniform physical amplitude slopes from
the exact neighboring receipt of D46.

No new choice of X, A or P is made. -/
theorem d47_physical_signed_slopes
    (t₀ M B : ℝ)
    (hM : 0 ≤ M)
    (hB : 0 < B)
    (X : TempoParam → TempoJointSpace)
    (hX : AnalyticAt ℝ X (0,1))
    (hX0 : X (0,1) = tempoJointBase)
    (α : ℂ)
    (hα : α^2 = I) :

    ∃ K > 0, ∃ N > 0,

    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (e lam : ℝ),

      let e₀ := tempoPhysicalEps q hq t₀

      |e-e₀| ≤ (M+1)*e₀^3 →
      |lam-(1+e₀*tempoA16CentralU e₀)| ≤
        10/(q:ℝ) →

      ∀ (r : ℝ) (A P : TempoParam → ℂ),

      -- Exactly the two conclusions of D46.
      (∀ᶠ v in 𝓝 (e,lam),

        (A v =
          c18JointPhi (X v)+c18Period v.2-
            ((B*v.1:ℝ):ℂ)*c18JointW (X v) ∧

         P v = d17P B (X v)) ∧

        (0 < v.1 ∧

          ∃ (S : TempoA16Saddle v.1 v.2)
            (z : ℂ),

            X v =
              (c18Params
                S.a S.b S.u S.h S.R v.1,z) ∧

            C18Disk S.a S.b S.u S.h S.R
              v.2 v.1 r α ∧

            z ∈ ball (0:ℂ) r ∧

            z*tempoSaddleH S.a S.b S.u S.h S.R
              v.1 (z^2) = ((B*v.1:ℝ):ℂ))) →

      let H (p : TempoParam) :=
        tempoLogAmplitude (q:ℝ) p.1
          (A p) (Complex.log (P p))

      ∃ de dl : ℝ,

        HasDerivAt (fun t => H (t,lam)) de e ∧
        HasDerivAt (fun t => H (e,t)) dl lam ∧

        |de+2*B*(q:ℝ)*e| ≤
          K*(q:ℝ)*e^2+(N+2)/e ∧

        |dl-2*B*(q:ℝ)*e| ≤
          K*(q:ℝ)*e^2+N ∧

        de ≤ -B*(q:ℝ)*e ∧
        B*(q:ℝ)*e ≤ dl ∧
        de < 0 ∧ 0 < dl := by

  let G := 3*tempoA16L+tempoA16Band M+3

  have hBand : 0 ≤ tempoA16Band M := by
    unfold tempoA16Band
    positivity

  have hG : 0 < G := by
    dsimp [G,tempoA16L,tempoA16Band]
    positivity

  obtain ⟨D,hD,N₀,hN₀,H41⟩ :=
    d41_physical_coefficient_bounds
      t₀ M B hM hB X hX hX0

  obtain ⟨Klam,hKlam,ρlam,hρlam,H43⟩ :=
    d43_real_lambda_derivative
      B G hB hG X hX hX0 α hα

  obtain ⟨L,_,N,hN,rH,hrH,H44⟩ :=
    d44_exact_signed_H_slopes
      B hB X hX hX0

  let Keps := B*tempoA16Band M+B*D+4*N₀
  let K := max Keps Klam

  have hK : 0 < K :=
    hKlam.trans_le (le_max_right _ _)

  let ρ := min ρlam (rH/(G+1))

  have hρ : 0 < ρ :=
    lt_min hρlam (by positivity)

  refine ⟨K,hK,N,hN,?_⟩

  filter_upwards [
    H41,

    eventually_d25_physical_joint_ball
      t₀ M B ρ hM hB hρ,

    eventually_d45_amplitude_dominance
      t₀ M B K N hM hB hK.le hN.le]

    with q H41' H25 H45

  intro hq e lam e₀ hclose hlam r A P hNear H

  obtain ⟨he,he1,hsmall,hlarge⟩ :=
    H45 hq e hclose

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  -- Read the actual center from the same
  -- neighboring receipt, without new choice.
  have hHere := hNear.self_of_nhds

  obtain ⟨_,S,z,hXid,_,_,_⟩ :=
    hHere.2

  obtain ⟨_,_,_,hAll⟩ :=
    H25 hq e lam hclose hlam

  have hz0 :
      (7/16:ℝ)*‖(0:ℂ)‖ ≤
        ‖((B*e:ℝ):ℂ)‖ := by

    rw [norm_zero,mul_zero]
    exact norm_nonneg _

  obtain ⟨hband,hx,_⟩ :=
    hAll S 0 hz0

  -- A18: physical distance to the joint base.
  have hd :=
    a18_saddle_dist_le S he.le he1 hBand hband

  change dist (a18Parameters S) a18P0 ≤
    G*e at hd

  have hc :=
    (dist_pi_le_iff
      (mul_nonneg hG.le he.le)).mp hd

  have hpDist :
      dist (e,lam) ((0,1):TempoParam) ≤ G*e := by

    change max (dist e 0) (dist lam 1) ≤ G*e

    exact max_le
      (by simpa [a18Parameters,a18P0] using hc 6)
      (by simpa [a18Parameters,a18P0] using hc 5)

  -- D25: enter both fixed derivative charts.
  rw [mem_ball,Prod.dist_eq] at hx

  have hpar :
      dist (c18Params S.a S.b S.u S.h S.R e)
        tempoJointBase.1 < ρ :=
    (le_max_left _ _).trans_lt hx

  have heρ : e < ρ := by

    have J :=
      (dist_pi_lt_iff hρ).mp hpar (5:Fin 7)

    change dist (e:ℂ) (0:ℂ) < ρ at J

    rwa [dist_zero_right,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos he] at J

  have helam : e < ρlam :=
    heρ.trans_le (min_le_left _ _)

  have hGe : G*e < rH := by

    have J :=
      (lt_div_iff₀
        (show 0 < G+1 by positivity)).mp
          (heρ.trans_le (min_le_right _ _))

    nlinarith only [J,he.le]

  have hpH :
      (e,lam) ∈ ball ((0,1):TempoParam) rH :=
    mem_ball.mpr (hpDist.trans_lt hGe)

  -- Pull D46 back along both real slices.
  have hpathE :
      ContinuousAt (fun t : ℝ => (t,lam)) e :=
    (continuous_id.prodMk
      continuous_const).continuousAt

  have hpathL :
      ContinuousAt (fun t : ℝ => (e,t)) lam :=
    (continuous_const.prodMk
      continuous_id).continuousAt

  have hLocalE :=
    hpathE.tendsto.eventually
      (hNear.mono (fun _ hv => hv.2))

  have hLocalL :=
    hpathL.tendsto.eventually
      (hNear.mono (fun _ hv => hv.2.2))

  -- D41 + D40r: epsilon action derivative.
  obtain ⟨ha,hc',_,hAband,hAeps,hJv,hJder⟩ :=
    H41' hq e lam hclose hlam S z hXid

  have h40 :=
    d40_real_eps_derivative
      B X hB he he1 hα
      hBand hD.le hN₀.le hLocalE
      ha hc' hAband hAeps hJv hJder

  -- D43: lambda action derivative.
  have h43 :=
    H43 e lam r he he1 helam hpDist hLocalL

  -- Enlarge the two action budgets to one K.
  have hErrE :=
    h40.2.1.trans
      (mul_le_mul_of_nonneg_right
        (show Keps ≤ K from min_le_max_left _ _)
        (sq_nonneg e))

  have hErrL :=
    h43.2.1.trans
      (mul_le_mul_of_nonneg_right
        (show Klam ≤ K from le_max_right _ _)
        (sq_nonneg e))

  -- D44 applies to the ORIGINAL literal A/P.
  obtain ⟨hHe,hHl,hE,hL,hSigns⟩ :=
    H44 (q:ℝ) e lam K _ _
      hqR he he1 hpH
      h40.1 h43.1 hErrE hErrL
      A P (hNear.mono (fun _ hv => hv.1))

  exact ⟨_,_,hHe,hHl,hE,hL,
    hSigns hsmall hlarge⟩

end
end Nuttall.DeficitII
