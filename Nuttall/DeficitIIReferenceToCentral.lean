import Nuttall.DeficitIIFiveRankIndexReceipt
import Nuttall.DeficitIIReferenceZeroReceipt
import Nuttall.DeficitIISameWindowNormalizedMass
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter
open scoped Topology

noncomputable section

set_option autoImplicit false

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
    eventually_a44_actual_five_rank_domain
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

  refine ⟨δ,hδ,m,hm,X,hX,J,hJ,H₀,?_⟩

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

  -- D33 applied only to supplied A44 saddles.

  have hStation {v lam : ℝ}
      (R : TempoA16Saddle v lam)
      (f : ℝ → ℝ)
      (hv : |v-e₀| ≤ (M+1)*e₀^3)
      (hl : |lam-lam₀| ≤ 10/(q:ℝ)) :
      ∃ z : ℂ, A52StationaryData R f z B := by

    obtain ⟨he,_,_,hAll⟩ :=
      HD hq v lam hv hl

    obtain ⟨disk,_,hBranch⟩ := hAll R

    obtain ⟨z,⟨_,hstat,hsize,hwR,hwI,
      hwMove,hLift,_,_,_⟩,_⟩ := hBranch f

    exact ⟨z,a52_stationary_data_of_d33
      R f z he.le hr hr1 hα disk
      hsize hstat hwR hwI.le hwMove hLift⟩

  -- Reference saddle from the SAME A44 producer.

  obtain ⟨_,herPos,_,_,_,_,_,_,_,_,_,_,_,
    Sr,Tr,_,_,_,_,_,fr,frPrev,hCutR,_⟩ :=
    HG hq j er er hDist hrwin

  obtain ⟨zr,hDataR⟩ :=
    hStation Sr fr (hClose er hrwin) hNS

  obtain ⟨har,hError,hZero⟩ :=
    hZeroReceipt Sr fr zr hDataR

  have harA : |Sr.a| ≤ A*er^3 :=
    har.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (pow_nonneg herPos.le 3))

  refine ⟨er,her,hDist,?_⟩

  intro e hwin

  -- SAME family, now evaluated at arbitrary e.

  obtain ⟨_,he,_,_,_,_,_,_,_,_,_,_,hCubic,
    S,T,_,hOrder,_,haS,haT,
    fS,fT,hCutS,hCutT⟩ :=
      HG hq j er e hDist hwin

  obtain ⟨zS,hDataS⟩ :=
    hStation S fS (hClose e hwin) hNS

  obtain ⟨zT,hDataT⟩ :=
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
      hCutS hCutT
      hDataR hDataS hDataT
      hError hZero

  exact ⟨S,T,fS,fT,zS,zT,
    hCutS,hCutT,hDataS,hDataT,
    hRoomS,hRoomT,hMassS,hMassT,
    hNormS,hNormT⟩

end
end Nuttall.DeficitII
