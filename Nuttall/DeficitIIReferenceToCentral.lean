import Nuttall.DeficitIIFiveRankIndexReceipt
import Nuttall.DeficitIIReferenceZeroReceipt
import Nuttall.DeficitIISameWindowNormalizedMass
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter Metric
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope
open scoped Topology

noncomputable section

set_option autoImplicit false


/-- Preserve the actual D33 disk and root
    receipts from the original A56 choice.

    r, s and N are common physical constants,
    selected before the rank and window. -/
structure A59D33WindowData
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (f : ℝ → ℝ)
    (z : ℂ)
    (B r s N : ℝ)
    (α : ℂ) : Prop where

  eps_pos : 0 < e

  eps_le_one : e ≤ 1

  disk :
    C18Disk S.a S.b S.u S.h S.R
      lam e r α

  derivative_bound :
    ∀ t ∈ ball (0:ℂ) r,
      ‖deriv
        (tempoSaddleH
          S.a S.b S.u S.h S.R e) t‖ ≤ N

  root_ball :
    z ∈ closedBall (0:ℂ) s

  right :
    S.a < (c18W S.a S.b z).re

  above :
    S.b < (c18W S.a S.b z).im

  tip_distance :
    ‖c18W S.a S.b z-
      cartPoint S.a S.b‖ < r^2

  lift :
    c18ActualLift S.a S.b f
      (c18W S.a S.b z) = z

  root_eq :
    curvedRoot S.a S.b f
      (c18W S.a S.b z) =
        c18T S.b z

  stationary :
    curvedRoot S.a S.b f
      (c18W S.a S.b z) *
    phaseM S.u S.h S.R e
      (c18W S.a S.b z) =
        ((B*e:ℝ):ℂ)

theorem eventually_a56_reference_to_central_with_reference_core (regular : Bool)
    (t₀ C κ U : ℝ)
    (ht₀ : 0 < t₀)
    (hC : 128 ≤ C)
    (hκ : 0 < κ)
    (hU : 0 < U)
    (α : ℂ)
    (hα : α^2 = I)
    (W : ℕ → ℝ)
    (hW : ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,
        W q = tempoPhysicalW q hq t₀)
    (χ : ℝ → ℝ → ℝ) :

    let B := 2*Real.log 2
    let M := 2*B^2
    let c := B^2/2
    let D := 3*B^2

    ∃ δ > 0, ∃ m > 0, ∃ X > 0,
    ∃ J : NNReal, 0 < (J:ℝ) ∧
    ∃ H₀ : ℝ,

    ∃ r > 0, r ≤ 1 ∧
    ∃ s > 0, s < r ∧
    ∃ N > 0,

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (j : Fin 5),

        let e₀ := tempoPhysicalEps q hq t₀
        let p := tempoCandidateRank W
          (tempoA16U W) q j.val

        ∃ er ∈ Icc (d18Left B e₀) e₀,

          |er-e₀| ≤ M*e₀^3 ∧
          ∃ (Sr : TempoA16Saddle er
              ((p:ℝ)/(q:ℝ)))
            (fr : ℝ → ℝ)
            (zr : ℂ),

            |Sr.a| ≤
              (tempoA16Band M+1)*er^3 ∧

            A52StationaryData Sr fr zr B ∧

            tempoLogAmplitude
              (q:ℝ) er
              (d34Action B Sr fr zr)
              (Complex.log
                (d34Prefactor B Sr zr)) = 0 ∧


          ∀ e ∈ Icc
            (er-10/(q:ℝ))
            (er+10/(q:ℝ)),

            ∃ (S : TempoA16Saddle e
                ((p:ℝ)/(q:ℝ)))
              (T : TempoA16Saddle e
                (((p-1:ℕ):ℝ)/(q:ℝ))),

            ∃ (fS fT : ℝ → ℝ)
              (zS zT : ℂ),

              let wS := c18W S.a S.b zS
              let wT := c18W T.a T.b zT

              D68CutTail regular S.b fS
                (A44PhysicalCutData S fS δ m X (J:ℝ) (4*(q:ℝ)*e) U) ∧

              D68CutTail regular T.b fT
                (A44PhysicalCutData T fT δ m X (J:ℝ) (4*(q:ℝ)*e) U) ∧

              A52StationaryData S fS zS B ∧
              A52StationaryData T fT zT B ∧

              C28SaddleRoom S wS.re c D ∧
              C28SaddleRoom T wT.re c D ∧

              A51CentralMassData S q fS wS
                (a51PhysicalPrefactor S zS)
                c D (J:ℝ) (d24LogBudget B) ∧

              A51CentralMassData T q fT wT
                (a51PhysicalPrefactor T zT)
                c D (J:ℝ) (d24LogBudget B) ∧

              a51CentralMass S q fS wS /
                a54CentralNormalizer S q fS wS
                ≤
                (a51CentralConstant D (J:ℝ) *
                  Real.exp (H₀+d24LogBudget B)) *
                Real.exp
                  (-(c*Real.log 2)/c13Scale (q:ℝ)) ∧

              a51CentralMass T q fT wT /
                a54CentralNormalizer T q fT wT
                ≤
                (a51CentralConstant D (J:ℝ) *
                  Real.exp (H₀+d24LogBudget B)) *
                Real.exp
                  (-(c*Real.log 2)/c13Scale (q:ℝ)) ∧

              A59D33WindowData
                S fS zS B r s N α ∧

              A59D33WindowData
                T fT zT B r s N α ∧

              |S.a| ≤
                (tempoA16Band M+1)*e^3 ∧

              |T.a| ≤
                (tempoA16Band M+1)*e^3 := by

  intro B M c D

  have hB : 0 < B := by
    unfold B
    exact mul_pos (by norm_num)
      (Real.log_pos (by norm_num))

  have hM : 0 ≤ M := by
    unfold M
    positivity

  let A := max (tempoA16Band M)
    (tempoA16Band M+1)

  have hA : 0 ≤ A := by
    unfold A tempoA16Band tempoA16L
    positivity

  -- A44 geometry constants are chosen ONCE.

  obtain ⟨δ,hδ,m,hm,X,hX,Jr,hJ,HA44⟩ :=
    eventually_a44_actual_five_rank_domain_regular
      t₀ M C κ U ht₀ hM hC hκ hU W hW

  let J : NNReal := ⟨Jr,hJ.le⟩

  obtain ⟨E,hE,H55⟩ :=
    eventually_a55_reference_zero_receipt
      t₀ B hB α hα

  obtain ⟨r,hr,hr1,s,hs,hsr,N,hN,E',hE',H33⟩ :=
    d33_physical_saddle_composition
      t₀ M B hM hB α hα

  obtain ⟨H₀,H54⟩ :=
    eventually_a54_same_window_normalized_mass
      t₀ M A E m J
      ht₀ hM hA hE hm
      (show 2*(2*Real.log 2)^2 ≤ M from le_rfl)

  refine ⟨δ,hδ,m,hm,X,hX,J,hJ,H₀,
    r,hr,hr1,s,hs,hsr,N,hN,?_⟩

  filter_upwards [
    eventually_a56_five_rank_indices t₀ W hW,
    eventually_tempo_mesh_le_cubic t₀,
    HA44,H55,H33,H54
    ] with q HRanks HMesh HG HRef HD HM

  intro hq j e₀ p

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  obtain ⟨hp,hNearS,hNearT⟩ := HRanks hq j

  let lam₀ := 1+e₀*tempoA16CentralU e₀

  have hNS :
      |(p:ℝ)/(q:ℝ)-lam₀| ≤ 10/(q:ℝ) :=
    hNearS.trans (div_le_div_of_nonneg_right
      (by norm_num) hqR.le)

  have hNT :
      |((p-1:ℕ):ℝ)/(q:ℝ)-lam₀|
        ≤ 10/(q:ℝ) :=
    hNearT.trans (div_le_div_of_nonneg_right
      (by norm_num) hqR.le)

  -- ONE reference point, for rank p ONLY.

  obtain ⟨er,her,hDist,hZeroReceipt⟩ :=
    HRef hq ((p:ℝ)/(q:ℝ)) hNS χ

  have hrwin :
      er ∈ Icc
        (er-10/(q:ℝ)) (er+10/(q:ℝ)) :=
    ⟨by linarith [show 0 ≤ 10/(q:ℝ) by positivity],
     by linarith [show 0 ≤ 10/(q:ℝ) by positivity]⟩

  have hClose (v : ℝ)
      (hv : v ∈ Icc
        (er-10/(q:ℝ)) (er+10/(q:ℝ))) :
      |v-e₀| ≤ (M+1)*e₀^3 := by

    have hv' : |v-er| ≤ 10/(q:ℝ) := by
      apply abs_le.mpr
      exact ⟨by linarith only [hv.1],
        by linarith only [hv.2]⟩

    calc
      _ = |(v-er)+(er-e₀)| := by congr 1 <;> ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ e₀^3+M*e₀^3 :=
        add_le_add (hv'.trans (HMesh hq)) hDist
      _ = _ := by ring

  -- Preserve the SAME D33 choice.
  have hStation {v lam : ℝ}
      (R : TempoA16Saddle v lam)
      (f : ℝ → ℝ)
      (hv : |v-e₀| ≤ (M+1)*e₀^3)
      (hl : |lam-lam₀| ≤ 10/(q:ℝ)) :

      ∃ z : ℂ,

        A52StationaryData R f z B ∧

        A59D33WindowData
          R f z B r s N α := by

    obtain ⟨he,he1,_,hAll⟩ :=
      HD hq v lam hv hl

    obtain ⟨disk,hDer,hBranch⟩ :=
      hAll R

    obtain ⟨z,⟨hz,hstat,hsize,hwR,hwI,
      hwMove,hLift,hRoot,hLiteralStat,_⟩,_⟩ :=
      hBranch f

    have hData :
        A52StationaryData R f z B :=
      a52_stationary_data_of_d33
        R f z he.le hr hr1 hα disk
        hsize hstat hwR hwI.le
        hwMove hLift

    exact ⟨z,hData,
      ⟨he,he1,disk,hDer,hz,
        hwR,hwI,hwMove,hLift,
        hRoot,hLiteralStat⟩⟩

  -- Reference saddle from the SAME A44 producer.

  obtain ⟨_,herPos,_,_,_,_,_,_,_,_,_,_,_,
    Sr,Tr,_,_,_,_,_,fr,frPrev,hCutR,_⟩ :=
    HG hq j er er hDist hrwin

  obtain ⟨zr,hDataR,_⟩ :=
    hStation Sr fr (hClose er hrwin) hNS

  obtain ⟨har,hError,hZero⟩ :=
    hZeroReceipt Sr fr zr hDataR

  have harA : |Sr.a| ≤ A*er^3 :=
    har.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (pow_nonneg herPos.le 3))

  have harRef :
      |Sr.a| ≤ (tempoA16Band M+1)*er^3 :=
    har.trans
      (mul_le_mul_of_nonneg_right
        (by linarith)
        (pow_nonneg herPos.le 3))

  refine ⟨er,her,hDist,
    Sr,fr,zr,harRef,hDataR,hZero,?_⟩

  intro e hwin

  -- SAME family, now evaluated at arbitrary e.

  obtain ⟨_,he,_,_,_,_,_,_,_,_,_,_,hCubic,
    S,T,_,hOrder,_,haS,haT,
    fS,fT,hCutS,hCutT⟩ :=
      HG hq j er e hDist hwin

  obtain ⟨zS,hDataS,hDiskS⟩ :=
    hStation S fS (hClose e hwin) hNS

  obtain ⟨zT,hDataT,hDiskT⟩ :=
    hStation T fT (hClose e hwin) hNT

  have haSA : |S.a| ≤ A*e^3 :=
    haS.trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (pow_nonneg he.le 3))

  have haTA : |T.a| ≤ A*e^3 :=
    haT.trans (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (pow_nonneg he.le 3))

  -- A54 consumes the exact D36 zero.
  -- No second reference point for p-1.

  obtain ⟨hRoomS,hRoomT,hMassS,hMassT,
    hNormS,hNormT⟩ :=
    HM hq p er e hp her hwin
      ((by norm_num : (1:ℝ) ≤ 9).trans hCubic)
      Sr S T fr fS fT zr zS zT
      harA haSA haTA (sub_nonneg.mp hOrder)
      hCutS.1 hCutT.1
      hDataR hDataS hDataT
      hError hZero

  have hKeep {P : Prop} {b : ℝ} {f : ℝ → ℝ}
      (h : D68CutTail true b f P) : D68CutTail regular b f P := by
    cases regular
    · exact h.1
    · exact h
  exact ⟨S,T,fS,fT,zS,zT,
    hKeep hCutS,hKeep hCutT,hDataS,hDataT,
    hRoomS,hRoomT,hMassS,hMassT,
    hNormS,hNormT,
    hDiskS,hDiskT,haS,haT⟩

theorem eventually_a56_reference_to_central_with_reference
    (t₀ C κ U : ℝ)
    (ht₀ : 0 < t₀)
    (hC : 128 ≤ C)
    (hκ : 0 < κ)
    (hU : 0 < U)
    (α : ℂ)
    (hα : α^2 = I)
    (W : ℕ → ℝ)
    (hW : ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,
        W q = tempoPhysicalW q hq t₀)
    (χ : ℝ → ℝ → ℝ) :

    let B := 2*Real.log 2
    let M := 2*B^2
    let c := B^2/2
    let D := 3*B^2

    ∃ δ > 0, ∃ m > 0, ∃ X > 0,
    ∃ J : NNReal, 0 < (J:ℝ) ∧
    ∃ H₀ : ℝ,

    ∃ r > 0, r ≤ 1 ∧
    ∃ s > 0, s < r ∧
    ∃ N > 0,

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (j : Fin 5),

        let e₀ := tempoPhysicalEps q hq t₀
        let p := tempoCandidateRank W
          (tempoA16U W) q j.val

        ∃ er ∈ Icc (d18Left B e₀) e₀,

          |er-e₀| ≤ M*e₀^3 ∧
          ∃ (Sr : TempoA16Saddle er
              ((p:ℝ)/(q:ℝ)))
            (fr : ℝ → ℝ)
            (zr : ℂ),

            |Sr.a| ≤
              (tempoA16Band M+1)*er^3 ∧

            A52StationaryData Sr fr zr B ∧

            tempoLogAmplitude
              (q:ℝ) er
              (d34Action B Sr fr zr)
              (Complex.log
                (d34Prefactor B Sr zr)) = 0 ∧


          ∀ e ∈ Icc
            (er-10/(q:ℝ))
            (er+10/(q:ℝ)),

            ∃ (S : TempoA16Saddle e
                ((p:ℝ)/(q:ℝ)))
              (T : TempoA16Saddle e
                (((p-1:ℕ):ℝ)/(q:ℝ))),

            ∃ (fS fT : ℝ → ℝ)
              (zS zT : ℂ),

              let wS := c18W S.a S.b zS
              let wT := c18W T.a T.b zT

              A44PhysicalCutData S fS
                δ m X (J:ℝ) (4*(q:ℝ)*e) U ∧

              A44PhysicalCutData T fT
                δ m X (J:ℝ) (4*(q:ℝ)*e) U ∧

              A52StationaryData S fS zS B ∧
              A52StationaryData T fT zT B ∧

              C28SaddleRoom S wS.re c D ∧
              C28SaddleRoom T wT.re c D ∧

              A51CentralMassData S q fS wS
                (a51PhysicalPrefactor S zS)
                c D (J:ℝ) (d24LogBudget B) ∧

              A51CentralMassData T q fT wT
                (a51PhysicalPrefactor T zT)
                c D (J:ℝ) (d24LogBudget B) ∧

              a51CentralMass S q fS wS /
                a54CentralNormalizer S q fS wS
                ≤
                (a51CentralConstant D (J:ℝ) *
                  Real.exp (H₀+d24LogBudget B)) *
                Real.exp
                  (-(c*Real.log 2)/c13Scale (q:ℝ)) ∧

              a51CentralMass T q fT wT /
                a54CentralNormalizer T q fT wT
                ≤
                (a51CentralConstant D (J:ℝ) *
                  Real.exp (H₀+d24LogBudget B)) *
                Real.exp
                  (-(c*Real.log 2)/c13Scale (q:ℝ)) ∧

              A59D33WindowData
                S fS zS B r s N α ∧

              A59D33WindowData
                T fT zT B r s N α ∧

              |S.a| ≤
                (tempoA16Band M+1)*e^3 ∧

              |T.a| ≤
                (tempoA16Band M+1)*e^3 :=
  eventually_a56_reference_to_central_with_reference_core false t₀ C κ U ht₀ hC hκ hU α hα W hW χ

theorem eventually_a56_reference_to_central_with_disk_core (regular : Bool)
    (t₀ C κ U : ℝ)
    (ht₀ : 0 < t₀)
    (hC : 128 ≤ C)
    (hκ : 0 < κ)
    (hU : 0 < U)
    (α : ℂ)
    (hα : α^2 = I)
    (W : ℕ → ℝ)
    (hW : ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,
        W q = tempoPhysicalW q hq t₀)
    (χ : ℝ → ℝ → ℝ) :

    let B := 2*Real.log 2
    let M := 2*B^2
    let c := B^2/2
    let D := 3*B^2

    ∃ δ > 0, ∃ m > 0, ∃ X > 0,
    ∃ J : NNReal, 0 < (J:ℝ) ∧
    ∃ H₀ : ℝ,

    ∃ r > 0, r ≤ 1 ∧
    ∃ s > 0, s < r ∧
    ∃ N > 0,

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (j : Fin 5),

        let e₀ := tempoPhysicalEps q hq t₀
        let p := tempoCandidateRank W
          (tempoA16U W) q j.val

        ∃ er ∈ Icc (d18Left B e₀) e₀,

          |er-e₀| ≤ M*e₀^3 ∧

          ∀ e ∈ Icc
            (er-10/(q:ℝ))
            (er+10/(q:ℝ)),

            ∃ (S : TempoA16Saddle e
                ((p:ℝ)/(q:ℝ)))
              (T : TempoA16Saddle e
                (((p-1:ℕ):ℝ)/(q:ℝ))),

            ∃ (fS fT : ℝ → ℝ)
              (zS zT : ℂ),

              let wS := c18W S.a S.b zS
              let wT := c18W T.a T.b zT

              D68CutTail regular S.b fS
                (A44PhysicalCutData S fS δ m X (J:ℝ) (4*(q:ℝ)*e) U) ∧

              D68CutTail regular T.b fT
                (A44PhysicalCutData T fT δ m X (J:ℝ) (4*(q:ℝ)*e) U) ∧

              A52StationaryData S fS zS B ∧
              A52StationaryData T fT zT B ∧

              C28SaddleRoom S wS.re c D ∧
              C28SaddleRoom T wT.re c D ∧

              A51CentralMassData S q fS wS
                (a51PhysicalPrefactor S zS)
                c D (J:ℝ) (d24LogBudget B) ∧

              A51CentralMassData T q fT wT
                (a51PhysicalPrefactor T zT)
                c D (J:ℝ) (d24LogBudget B) ∧

              a51CentralMass S q fS wS /
                a54CentralNormalizer S q fS wS
                ≤
                (a51CentralConstant D (J:ℝ) *
                  Real.exp (H₀+d24LogBudget B)) *
                Real.exp
                  (-(c*Real.log 2)/c13Scale (q:ℝ)) ∧

              a51CentralMass T q fT wT /
                a54CentralNormalizer T q fT wT
                ≤
                (a51CentralConstant D (J:ℝ) *
                  Real.exp (H₀+d24LogBudget B)) *
                Real.exp
                  (-(c*Real.log 2)/c13Scale (q:ℝ)) ∧

              A59D33WindowData
                S fS zS B r s N α ∧

              A59D33WindowData
                T fT zT B r s N α ∧

              |S.a| ≤
                (tempoA16Band M+1)*e^3 ∧

              |T.a| ≤
                (tempoA16Band M+1)*e^3 := by
  intro B M c D

  obtain ⟨δ,hδ,m,hm,X,hX,J,hJ,H₀,
    r,hr,hr1,s,hs,hsr,N,hN,H⟩ :=
    eventually_a56_reference_to_central_with_reference_core regular
      t₀ C κ U
      ht₀ hC hκ hU
      α hα W hW χ

  refine ⟨δ,hδ,m,hm,X,hX,J,hJ,H₀,
    r,hr,hr1,s,hs,hsr,N,hN,?_⟩

  filter_upwards [H] with q HQ

  intro hq j e₀ p

  obtain ⟨er,her,hDist,
    Sr,fr,zr,_,_,_,hAll⟩ :=
    HQ hq j

  exact ⟨er,her,hDist,hAll⟩

theorem eventually_a56_reference_to_central_with_disk
    (t₀ C κ U : ℝ)
    (ht₀ : 0 < t₀)
    (hC : 128 ≤ C)
    (hκ : 0 < κ)
    (hU : 0 < U)
    (α : ℂ)
    (hα : α^2 = I)
    (W : ℕ → ℝ)
    (hW : ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,
        W q = tempoPhysicalW q hq t₀)
    (χ : ℝ → ℝ → ℝ) :

    let B := 2*Real.log 2
    let M := 2*B^2
    let c := B^2/2
    let D := 3*B^2

    ∃ δ > 0, ∃ m > 0, ∃ X > 0,
    ∃ J : NNReal, 0 < (J:ℝ) ∧
    ∃ H₀ : ℝ,

    ∃ r > 0, r ≤ 1 ∧
    ∃ s > 0, s < r ∧
    ∃ N > 0,

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (j : Fin 5),

        let e₀ := tempoPhysicalEps q hq t₀
        let p := tempoCandidateRank W
          (tempoA16U W) q j.val

        ∃ er ∈ Icc (d18Left B e₀) e₀,

          |er-e₀| ≤ M*e₀^3 ∧

          ∀ e ∈ Icc
            (er-10/(q:ℝ))
            (er+10/(q:ℝ)),

            ∃ (S : TempoA16Saddle e
                ((p:ℝ)/(q:ℝ)))
              (T : TempoA16Saddle e
                (((p-1:ℕ):ℝ)/(q:ℝ))),

            ∃ (fS fT : ℝ → ℝ)
              (zS zT : ℂ),

              let wS := c18W S.a S.b zS
              let wT := c18W T.a T.b zT

              A44PhysicalCutData S fS
                δ m X (J:ℝ) (4*(q:ℝ)*e) U ∧

              A44PhysicalCutData T fT
                δ m X (J:ℝ) (4*(q:ℝ)*e) U ∧

              A52StationaryData S fS zS B ∧
              A52StationaryData T fT zT B ∧

              C28SaddleRoom S wS.re c D ∧
              C28SaddleRoom T wT.re c D ∧

              A51CentralMassData S q fS wS
                (a51PhysicalPrefactor S zS)
                c D (J:ℝ) (d24LogBudget B) ∧

              A51CentralMassData T q fT wT
                (a51PhysicalPrefactor T zT)
                c D (J:ℝ) (d24LogBudget B) ∧

              a51CentralMass S q fS wS /
                a54CentralNormalizer S q fS wS
                ≤
                (a51CentralConstant D (J:ℝ) *
                  Real.exp (H₀+d24LogBudget B)) *
                Real.exp
                  (-(c*Real.log 2)/c13Scale (q:ℝ)) ∧

              a51CentralMass T q fT wT /
                a54CentralNormalizer T q fT wT
                ≤
                (a51CentralConstant D (J:ℝ) *
                  Real.exp (H₀+d24LogBudget B)) *
                Real.exp
                  (-(c*Real.log 2)/c13Scale (q:ℝ)) ∧

              A59D33WindowData
                S fS zS B r s N α ∧

              A59D33WindowData
                T fT zT B r s N α ∧

              |S.a| ≤
                (tempoA16Band M+1)*e^3 ∧

              |T.a| ≤
                (tempoA16Band M+1)*e^3 :=
  eventually_a56_reference_to_central_with_disk_core false t₀ C κ U ht₀ hC hκ hU α hα W hW χ

theorem eventually_a56_reference_to_central_with_disk_regular
    (t₀ C κ U : ℝ)
    (ht₀ : 0 < t₀)
    (hC : 128 ≤ C)
    (hκ : 0 < κ)
    (hU : 0 < U)
    (α : ℂ)
    (hα : α^2 = I)
    (W : ℕ → ℝ)
    (hW : ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,
        W q = tempoPhysicalW q hq t₀)
    (χ : ℝ → ℝ → ℝ) :

    let B := 2*Real.log 2
    let M := 2*B^2
    let c := B^2/2
    let D := 3*B^2

    ∃ δ > 0, ∃ m > 0, ∃ X > 0,
    ∃ J : NNReal, 0 < (J:ℝ) ∧
    ∃ H₀ : ℝ,

    ∃ r > 0, r ≤ 1 ∧
    ∃ s > 0, s < r ∧
    ∃ N > 0,

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (j : Fin 5),

        let e₀ := tempoPhysicalEps q hq t₀
        let p := tempoCandidateRank W
          (tempoA16U W) q j.val

        ∃ er ∈ Icc (d18Left B e₀) e₀,

          |er-e₀| ≤ M*e₀^3 ∧

          ∀ e ∈ Icc
            (er-10/(q:ℝ))
            (er+10/(q:ℝ)),

            ∃ (S : TempoA16Saddle e
                ((p:ℝ)/(q:ℝ)))
              (T : TempoA16Saddle e
                (((p-1:ℕ):ℝ)/(q:ℝ))),

            ∃ (fS fT : ℝ → ℝ)
              (zS zT : ℂ),

              let wS := c18W S.a S.b zS
              let wT := c18W T.a T.b zT

              D68CutTail true S.b fS
                (A44PhysicalCutData S fS δ m X (J:ℝ) (4*(q:ℝ)*e) U) ∧

              D68CutTail true T.b fT
                (A44PhysicalCutData T fT δ m X (J:ℝ) (4*(q:ℝ)*e) U) ∧

              A52StationaryData S fS zS B ∧
              A52StationaryData T fT zT B ∧

              C28SaddleRoom S wS.re c D ∧
              C28SaddleRoom T wT.re c D ∧

              A51CentralMassData S q fS wS
                (a51PhysicalPrefactor S zS)
                c D (J:ℝ) (d24LogBudget B) ∧

              A51CentralMassData T q fT wT
                (a51PhysicalPrefactor T zT)
                c D (J:ℝ) (d24LogBudget B) ∧

              a51CentralMass S q fS wS /
                a54CentralNormalizer S q fS wS
                ≤
                (a51CentralConstant D (J:ℝ) *
                  Real.exp (H₀+d24LogBudget B)) *
                Real.exp
                  (-(c*Real.log 2)/c13Scale (q:ℝ)) ∧

              a51CentralMass T q fT wT /
                a54CentralNormalizer T q fT wT
                ≤
                (a51CentralConstant D (J:ℝ) *
                  Real.exp (H₀+d24LogBudget B)) *
                Real.exp
                  (-(c*Real.log 2)/c13Scale (q:ℝ)) ∧

              A59D33WindowData
                S fS zS B r s N α ∧

              A59D33WindowData
                T fT zT B r s N α ∧

              |S.a| ≤
                (tempoA16Band M+1)*e^3 ∧

              |T.a| ≤
                (tempoA16Band M+1)*e^3 :=
  eventually_a56_reference_to_central_with_disk_core true t₀ C κ U ht₀ hC hκ hU α hα W hW χ

theorem eventually_a56_reference_to_central
    (t₀ C κ U : ℝ)
    (ht₀ : 0 < t₀)
    (hC : 128 ≤ C)
    (hκ : 0 < κ)
    (hU : 0 < U)
    (α : ℂ)
    (hα : α^2 = I)
    (W : ℕ → ℝ)
    (hW : ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,
        W q = tempoPhysicalW q hq t₀)
    (χ : ℝ → ℝ → ℝ) :

    let B := 2*Real.log 2
    let M := 2*B^2
    let c := B^2/2
    let D := 3*B^2

    ∃ δ > 0, ∃ m > 0, ∃ X > 0,
    ∃ J : NNReal, 0 < (J:ℝ) ∧
    ∃ H₀ : ℝ,

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (j : Fin 5),

        let e₀ := tempoPhysicalEps q hq t₀
        let p := tempoCandidateRank W
          (tempoA16U W) q j.val

        ∃ er ∈ Icc (d18Left B e₀) e₀,

          |er-e₀| ≤ M*e₀^3 ∧

          ∀ e ∈ Icc
            (er-10/(q:ℝ))
            (er+10/(q:ℝ)),

            ∃ (S : TempoA16Saddle e
                ((p:ℝ)/(q:ℝ)))
              (T : TempoA16Saddle e
                (((p-1:ℕ):ℝ)/(q:ℝ))),

            ∃ (fS fT : ℝ → ℝ)
              (zS zT : ℂ),

              let wS := c18W S.a S.b zS
              let wT := c18W T.a T.b zT

              A44PhysicalCutData S fS
                δ m X (J:ℝ) (4*(q:ℝ)*e) U ∧

              A44PhysicalCutData T fT
                δ m X (J:ℝ) (4*(q:ℝ)*e) U ∧

              A52StationaryData S fS zS B ∧
              A52StationaryData T fT zT B ∧

              C28SaddleRoom S wS.re c D ∧
              C28SaddleRoom T wT.re c D ∧

              A51CentralMassData S q fS wS
                (a51PhysicalPrefactor S zS)
                c D (J:ℝ) (d24LogBudget B) ∧

              A51CentralMassData T q fT wT
                (a51PhysicalPrefactor T zT)
                c D (J:ℝ) (d24LogBudget B) ∧

              a51CentralMass S q fS wS /
                a54CentralNormalizer S q fS wS
                ≤
                (a51CentralConstant D (J:ℝ) *
                  Real.exp (H₀+d24LogBudget B)) *
                Real.exp
                  (-(c*Real.log 2)/c13Scale (q:ℝ)) ∧

              a51CentralMass T q fT wT /
                a54CentralNormalizer T q fT wT
                ≤
                (a51CentralConstant D (J:ℝ) *
                  Real.exp (H₀+d24LogBudget B)) *
                Real.exp
                  (-(c*Real.log 2)/c13Scale (q:ℝ)) := by

  intro B M c D

  obtain ⟨δ,hδ,m,hm,X,hX,J,hJ,H₀,
    r,hr,hr1,s,hs,hsr,N,hN,H⟩ :=
    eventually_a56_reference_to_central_with_disk
      t₀ C κ U
      ht₀ hC hκ hU
      α hα W hW χ

  refine ⟨δ,hδ,m,hm,X,hX,J,hJ,H₀,?_⟩

  filter_upwards [H] with q HQ

  intro hq j e₀ p

  obtain ⟨er,her,hDist,hAll⟩ :=
    HQ hq j

  refine ⟨er,her,hDist,?_⟩

  intro e hwin

  obtain ⟨S,T,fS,fT,zS,zT,
    hCutS,hCutT,hDataS,hDataT,
    hRoomS,hRoomT,hMassS,hMassT,
    hNormS,hNormT,_,_,_,_⟩ :=
    hAll e hwin

  exact ⟨S,T,fS,fT,zS,zT,
    hCutS,hCutT,hDataS,hDataT,
    hRoomS,hRoomT,hMassS,hMassT,
    hNormS,hNormT⟩

end
end Nuttall.DeficitII
