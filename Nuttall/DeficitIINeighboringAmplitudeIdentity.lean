import Nuttall.DeficitIICentralPhysicalSigns
import Nuttall.DeficitIIPhysicalAnalyticBranch
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section

theorem d46_neighboring_amplitude_identity
    (B : ℝ)
    (X : TempoParam → TempoJointSpace)
    (χ : TempoParam → ℝ → ℝ)
    (A P : TempoParam → ℂ)
    (U : Set TempoParam)
    (hU : IsOpen U)
    {r s : ℝ} {α : ℂ}
    (hr : 0 < r)
    (hr1 : r ≤ 1)
    (hα : α^2 = I)

    -- Existing D35 uniqueness on U.
    (h35 : ∀ v ∈ U,
      0 ≤ v.1 →
      0 < v.2 →
      v.2 ≤ 4/3 →

      ∀ (S : TempoA16Saddle v.1 v.2)
        (z : ℂ),

        z ∈ ball (0:ℂ) s →

        z*tempoSaddleH S.a S.b S.u S.h S.R
          v.1 (z^2) = ((B*v.1:ℝ):ℂ) →

        X v =
          (c18Params
            S.a S.b S.u S.h S.R v.1,z))

    -- Actual D33/D34 data, not a phase identity.
    (hActual : ∀ v ∈ U,

      0 < v.1 ∧
      0 < v.2 ∧
      v.2 ≤ 4/3 ∧

      ∃ (S : TempoA16Saddle v.1 v.2)
        (z : ℂ),

        z ∈ ball (0:ℂ) s ∧

        z*tempoSaddleH S.a S.b S.u S.h S.R
          v.1 (z^2) = ((B*v.1:ℝ):ℂ) ∧

        C18Disk S.a S.b S.u S.h S.R
          v.2 v.1 r α ∧

        let w := c18W S.a S.b z

        S.a < w.re ∧
        S.b ≤ w.im ∧

        ‖w-cartPoint S.a S.b‖ < r^2 ∧

        c18ActualLift S.a S.b (χ v) w = z ∧

        A v = d34Action B S (χ v) z ∧
        P v = d34Prefactor B S z) :

    ∀ p ∈ U,

      ∀ᶠ v in 𝓝 p,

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
              v.1 (z^2) = ((B*v.1:ℝ):ℂ)) := by

  intro p hp

  -- Genuine neighborhood, not just the value at p.
  filter_upwards [hU.mem_nhds hp] with v hv

  obtain ⟨he,hl,hlU,S,z,hzs,hstat,disk,
    hwR,hwI,hwMove,hLift,hA,hP⟩ :=
    hActual v hv

  -- Identify the existing physical root with X.
  have hX :=
    h35 v hv he.le hl hlU S z hzs hstat

  have hsolve :
      2/S.R = 1+v.1*(Real.log S.u+1-
        (9/4-2*Real.log 2)) := by

    simpa only [tempoSaddleC] using S.solve

  -- Exact literal phase on the selected sheet.
  obtain ⟨hzr,_,_,_,_,hLiteral,_⟩ :=
    c18_literal_point
      S.a S.b S.u S.h S.R v.2 v.1 r
      α (χ v) (c18W S.a S.b z)
      hr hr1 hα
      (by linarith only [S.u_lower])
      S.h_pos S.b_pos
      S.a_eq S.b_eq hsolve disk
      hwR hwI hwMove

  rw [hLift] at hzr hLiteral

  have hJoint :=
    c18_joint_phi_literal
      S.a S.b S.u S.h S.R v.2 v.1 α z
      S.b_pos hα (a18_lambda_eq S he.le)

  have hAeq :
      A v =
        c18JointPhi (X v)+c18Period v.2-
          ((B*v.1:ℝ):ℂ)*c18JointW (X v) := by

    rw [hA]

    unfold d34Action

    dsimp only

    rw [hLiteral,← hJoint,hX,
      c18_joint_w_literal]

  have hPeq :
      P v = d17P B (X v) := by

    rw [hP]

    unfold d34Prefactor

    rw [hX]

  exact ⟨⟨hAeq,hPeq⟩,
    he,S,z,hX,disk,hzr,hstat⟩

end
end Nuttall.DeficitII
