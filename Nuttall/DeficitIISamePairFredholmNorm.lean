import Nuttall.DeficitIISamePairActualExterior
import Nuttall.DeficitIILiteralFullNormBudget
import Nuttall.DeficitIILiteralDeterminantBudget
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Literal norm receipts needed by C52.
    No kernel identity is asserted. -/
def A66NormData
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (f : ℝ → ℝ)
    (z : ℂ)
    (Cw : ℝ) : Prop :=

  let w := c18W S.a S.b z
  let ν := a51CentralDensity S q f w
  let s := c13Scale (q:ℝ)

  let W := ∫ y : ℝ, ‖ν y‖

  let R :=
    c8AbsMass volume ν
      (c43Remainder q w.im)

  Integrable ν volume ∧

  AEStronglyMeasurable ν volume ∧

  0 ≤ R ∧

  R ≤ s^2*W ∧

  W ≤ Cw*e^(3/2:ℝ) ∧

  W ≤ Cw ∧

  R ≤ Cw*s^2*e^(3/2:ℝ) ∧

  ‖c8Mass volume ν
    (c14Window q w.im)‖ ≤ W ∧

  ‖c8Mass volume ν
    (c14Window q (-w.im))‖ ≤ W

/-- The weaker C45a lower constant
    is genuinely positive. -/
theorem a66_lower_constant_pos (D : ℝ) :
    0 < c46LowerConstant D := by

  have hn : c12Normalizer ≠ 0 := by
    unfold c12Normalizer

    exact inv_ne_zero
      (Complex.ofReal_ne_zero.mpr
        (ne_of_gt (by positivity :
          0 < 2*Real.pi*Real.sqrt 2)))

  unfold c46LowerConstant

  exact mul_pos
    (div_pos (norm_pos_iff.mpr hn)
      (by norm_num))
    (Real.exp_pos _)

/-- Common C51 norm producer for the
    supplied actual neighboring pair.

    Both normalization bounds come from
    the SAME A59 reference.

    All local and exterior masses are
    consumed from A51 and A65. -/
theorem eventually_a66_same_pair_norm
    (t₀ J : ℝ)
    (ht₀ : 0 < t₀)
    (hJ : 0 ≤ J) :

    let B := 2*Real.log 2
    let M := 2*B^2
    let A := tempoA16Band M+1
    let c := B^2/2
    let D := 3*B^2

    ∃ Cw > 0,

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q)
        (p : ℕ) (er e : ℝ),

        let e₀ :=
          tempoPhysicalEps q hq t₀

        2 ≤ p →

        |er-e₀| ≤ M*e₀^3 →

        e ∈ Icc
          (er-10/(q:ℝ))
          (er+10/(q:ℝ)) →

        ∀ {δ m X d U : ℝ}

          (Sr : TempoA16Saddle er
            ((p:ℝ)/(q:ℝ)))

          (S : TempoA16Saddle e
            ((p:ℝ)/(q:ℝ)))

          (T : TempoA16Saddle e
            (((p-1:ℕ):ℝ)/(q:ℝ)))

          (fr fS fT : ℝ → ℝ)
          (zr zS zT : ℂ),

          |Sr.a| ≤ A*er^3 →
          |S.a| ≤ A*e^3 →
          |T.a| ≤ A*e^3 →

          A52StationaryData Sr fr zr B →
          A52StationaryData S fS zS B →
          A52StationaryData T fT zT B →

          tempoLogAmplitude
            (q:ℝ) er
            (d34Action B Sr fr zr)
            (Complex.log
              (d34Prefactor B Sr zr)) = 0 →

          A44PhysicalCutData
            S fS δ m X J d U →

          A44PhysicalCutData
            T fT δ m X J d U →

          let wS := c18W S.a S.b zS
          let wT := c18W T.a T.b zT

          C28SaddleRoom S wS.re c D →
          C28SaddleRoom T wT.re c D →

          A51CentralMassData S q fS wS
            (a51PhysicalPrefactor S zS)
            c D J (d24LogBudget B) →

          A51CentralMassData T q fT wT
            (a51PhysicalPrefactor T zT)
            c D J (d24LogBudget B) →

          A65ExteriorData S q fS zS →
          A65ExteriorData T q fT zT →

          A66NormData S q fS zS Cw ∧
          A66NormData T q fT zT Cw := by

  intro B M A c D

  have hB : 0 < B := by
    unfold B
    exact mul_pos (by norm_num)
      (Real.log_pos (by norm_num))

  have hM : 0 ≤ M := by
    unfold M
    positivity

  have hA : 0 ≤ A := by
    unfold A tempoA16Band tempoA16L
    positivity

  have hc : 0 < c := by
    unfold c
    positivity

  have hD : 0 ≤ D := by
    unfold D
    positivity

  -- Keep precisely the A65 constants.

  let V := a65TransitionV D
  let K := a65TransitionK D
  let Amp := a65TransitionAmp D
  let Cp := d24LogBudget B

  have hV26 : 26 ≤ V :=
    le_max_left _ _

  have hVD : 38400*D ≤ V :=
    le_max_right _ _

  have hV : 0 < V := by
    linarith only [hV26]

  have hVDpos : 0 < V+D := by
    linarith only [hV,hD]

  have hK : 0 < K := by
    change 0 < Real.sqrt (V+D)
    exact Real.sqrt_pos.2 hVDpos

  have hB1 : 1 ≤ B := by
    unfold B
    linarith only [Real.log_two_gt_d9]

  have hBsq : (1:ℝ) ≤ B^2 := by
    simpa using
      pow_le_pow_left₀
        (by norm_num : (0:ℝ) ≤ 1)
        hB1 2

  have hD3 : 3 ≤ D := by
    unfold D
    linarith only [hBsq]

  -- C45 used K=7 locally.
  -- C51 uses the larger A65 K.

  have hK7 : 7 ≤ K := by

    apply (sq_le_sq₀
      (by norm_num : (0:ℝ) ≤ 7)
      hK.le).mp

    change (7:ℝ)^2 ≤
      (Real.sqrt (V+D))^2

    rw [Real.sq_sqrt hVDpos.le]

    linarith only [hVD,hD3]

  have hAmp : 0 ≤ Amp := by
    unfold Amp a65TransitionAmp
    positivity

  -- A52: actual LOWER log amplitude.

  obtain ⟨L,hL,HLower⟩ :=
    eventually_a52_same_pair_normalization
      t₀ M A B 0
      ht₀ hM hA hB

  let H₀ :=
    (0:ℝ)+20*L+
      (3/2)*Real.log 3+2*Cp

  -- C49: actual UPPER normalization.

  obtain ⟨C,hC,HUpper⟩ :=
    eventually_c49_same_window_upper
      t₀ M A ht₀ hM hA

  -- One common decay rate.

  let k := min (c*Real.log 2)
    (min (1/(16*K))
      (min (c38Rate V) (1/1920)))

  have hRate : 0 < c38Rate V := by
    unfold c38Rate
    positivity

  have hk : 0 < k :=
    lt_min
      (mul_pos hc
        (Real.log_pos (by norm_num)))
      (lt_min (by positivity)
        (lt_min hRate (by norm_num)))

  have hkMid : k ≤ c*Real.log 2 :=
    min_le_left _ _

  have hkNear : k ≤ 1/(16*K) :=
    (min_le_right _ _).trans
      (min_le_left _ _)

  have hkInt : k ≤ c38Rate V :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans
        (min_le_left _ _))

  have hkFar : k ≤ 1/1920 :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans
        (min_le_right _ _))

  -- Literal C51 scalar constant.

  let Ctot :=
    a51CentralConstant D J *
      Real.exp (H₀+Cp)+
      4*(Amp*V)+
      (9*c38AmplitudeCap D+
        Real.pi*c37FarConstant D)*
          Real.exp (H₀+Cp)

  let Q := Ctot*(40320/k^8)

  let η :=
    min (1/2:ℝ)
      (c46LowerConstant D/(|Q|+1))

  have hη : 0 < η :=
    lt_min (by norm_num)
      (div_pos
        (a66_lower_constant_pos D)
        (by positivity))

  let Cw := c51FullNormConstant C Amp K

  have hCw : 0 < Cw := by

    have hn : 0 < ‖c12Normalizer‖ := by

      apply norm_pos_iff.mpr

      unfold c12Normalizer

      exact inv_ne_zero
        (Complex.ofReal_ne_zero.mpr
          (ne_of_gt (by positivity :
            0 < 2*Real.pi*Real.sqrt 2)))

    unfold Cw c51FullNormConstant
      Amp a65TransitionAmp

    positivity

  refine ⟨Cw,hCw,?_⟩

  filter_upwards [

    HLower,

    HUpper,

    eventually_a47_physical_log_cost
      t₀ M A B 0 ht₀ hM hA hB,

    eventually_c31_window_scale
      t₀ M ht₀ hM,

    eventually_c27_window_small
      t₀ M η ht₀ hM hη

    ] with q H52 H49 HP HScale HSmall

  intro hq p er e e₀ hp
    hcenter hwin
    δ m X d U
    Sr S T fr fS fT zr zS zT
    har haS haT
    hDataR hDataS hDataT hZero
    hCutS hCutT
    wS wT hRoomS hRoomT
    hMassS hMassT hExtS hExtT

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have h10 : 0 ≤ 10/(q:ℝ) := by
    positivity

  have hrwin :
      er ∈ Icc
        (er-10/(q:ℝ)) (er+10/(q:ℝ)) :=
    ⟨by linarith only [h10],
     by linarith only [h10]⟩

  obtain ⟨he,hSmall⟩ :=
    HSmall hq er e hcenter hwin

  have heHalf : e ≤ 1/2 :=
    hSmall.le.trans (min_le_left _ _)

  have he1 : e ≤ 1 := by
    linarith only [heHalf]

  have hse :=
    HScale hq er e hcenter hwin

  let s := c13Scale (q:ℝ)

  have hs : 0 < s :=
    c13_scale_pos hqR

  have hs1 : s ≤ 1 :=
    c15_scale_le_one hq

  have hs2 : s^2 ≤ 1/2 := by

    have H :=
      pow_le_pow_left₀ hs.le
        (hse.trans heHalf) 2

    norm_num at H

    linarith only [H]

  -- C51 requires q*e^3 >= 1.
  -- Recover it from the exact C15 scale.

  have hquartic :
      1/s ≤ (q:ℝ)*e^4 := by

    calc
      _ = (q:ℝ)*s^4 :=
        (c15_scale_four hq).symm

      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hs.le hse 4)
          hqR.le

  have hscale3 : 1 ≤ (q:ℝ)*e^3 := by

    have H : 1 ≤ 1/s :=
      (le_div_iff₀ hs).mpr
        (by simpa only [one_mul] using hs1)

    have he43 : e^4 ≤ e^3 := by

      calc
        e^4 = e^3*e := by ring

        _ ≤ e^3*1 :=
          mul_le_mul_of_nonneg_left
            he1 (pow_nonneg he.le 3)

        _ = e^3 := mul_one _

    exact H.trans
      (hquartic.trans
        (mul_le_mul_of_nonneg_left
          he43 hqR.le))

  -- Scalar C46b absorption gate.
  -- No new asymptotic estimate.

  have hsmall :
      Q*s ≤ c46LowerConstant D := by

    have hηe :=
      hSmall.trans_le (min_le_right _ _)

    have H :=
      (lt_div_iff₀
        (show 0 < |Q|+1
          by positivity)).mp hηe

    calc
      _ ≤ |Q| * s :=
        mul_le_mul_of_nonneg_right
          (le_abs_self Q) hs.le

      _ ≤ (|Q|+1)*e :=
        mul_le_mul
          (by linarith)
          hse hs.le (by positivity)

      _ ≤ _ := by
        linarith only [H]

  -- Actual adjacent ranks.

  have hcast :
      ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by

    rw [Nat.cast_sub
      (show 1 ≤ p by omega),
      Nat.cast_one]

  have hPrev :
      |((p-1:ℕ):ℝ)/(q:ℝ)-
        (p:ℝ)/(q:ℝ)| ≤ 1/(q:ℝ) := by

    rw [hcast,← sub_div,
      show (p:ℝ)-1-(p:ℝ) = -1 by ring,
      neg_div,abs_neg,
      abs_of_nonneg (by positivity)]

  have hSame :
      |(p:ℝ)/(q:ℝ)-(p:ℝ)/(q:ℝ)|
        ≤ 1/(q:ℝ) := by
    simp

  have hRefLower :
      -(0:ℝ) ≤ tempoLogAmplitude
        (q:ℝ) er
        (d34Action B Sr fr zr)
        (Complex.log
          (d34Prefactor B Sr zr)) := by
    rw [hZero]
    norm_num

  obtain ⟨hLowerS,hLowerT⟩ :=
    H52 hq er er e
      hcenter hrwin hwin
      Sr S T fr fS fT zr zS zT
      har haS haT hPrev
      hDataR hDataS hDataT hRefLower

  have hUpperS :=
    H49 hq er e hcenter hwin
      Sr S fr fS zr zS
      har haS hSame
      hDataR hDataS hZero

  have hUpperT :=
    H49 hq er e hcenter hwin
      Sr T fr fT zr zT
      har haT hPrev
      hDataR hDataT hZero

  -- C51's window cap with the larger K.
  -- This is only scalar monotonicity.

  have hGauss :
      Real.sqrt
        (Real.pi/((q:ℝ)/(16*7))) ≤
      Real.sqrt
        (Real.pi/((q:ℝ)/(16*K))) := by

    apply Real.sqrt_le_sqrt

    apply div_le_div_of_nonneg_left
      Real.pi_pos.le (by positivity)

    exact div_le_div_of_nonneg_left
      hqR.le (by norm_num)
      (by linarith only [hK7])

  -- ONE pointwise consumer of C51,
  -- used for both supplied ranks.

  have hOne
      (n : ℕ)

      (R : TempoA16Saddle e
        ((n:ℝ)/(q:ℝ)))

      (f : ℝ → ℝ)
      (z : ℂ)

      (ha : |R.a| ≤ A*e^3)

      (hData :
        A52StationaryData R f z B)

      (hCut :
        A44PhysicalCutData R f
          δ m X J d U)

      (hRoom :
        C28SaddleRoom R
          (c18W R.a R.b z).re c D)

      (hMass :
        A51CentralMassData R q f
          (c18W R.a R.b z)
          (a51PhysicalPrefactor R z)
          c D J Cp)

      (hLower :
        -H₀ ≤ tempoLogAmplitude
          (q:ℝ) e
          (d34Action B R f z)
          (Complex.log
            (d34Prefactor B R z)))

      (hUpper :
        a54CentralNormalizer R q f
          (c18W R.a R.b z) /
            Real.sqrt (q:ℝ) ≤
          C*e^(3/2:ℝ))

      (hExt : A65ExteriorData R q f z) :

      A66NormData R q f z Cw := by

    let w := c18W R.a R.b z

    let Nstar :=
      a54CentralNormalizer R q f w

    let ν := a51CentralDensity R q f w

    have hNstar : 0 < Nstar := by
      unfold Nstar a54CentralNormalizer
      exact Real.exp_pos _

    obtain ⟨hLocal,hGap,hWinLo,_,hTrans,
      hInt,hFar,_⟩ := hExt

    obtain ⟨_,_,_,hWinI,
      hWinLower,hWinUpper⟩ := hLocal

    have hWin :
        c44Receipt ν
          (c14Window q w.im)
          (Amp*Nstar*
            Real.sqrt
              (Real.pi/((q:ℝ)/(16*K)))) := by

      refine ⟨hWinI,?_⟩

      exact hWinUpper.trans
        (mul_le_mul_of_nonneg_left
          hGauss
          (mul_nonneg hAmp hNstar.le))

    obtain ⟨hP,hPlog,_⟩ :=
      HP hq er e hcenter hwin
        he1 R z ha hData.size

    have hn :
        (q:ℝ)*((n:ℝ)/(q:ℝ)) =
          (n:ℝ) := by
      field_simp [hqR.ne']

    obtain ⟨hI,hR0,_,hRelative,
      hWsharp,hW,hRsharp⟩ :=
      c51_literal_full_norm_budget
        R q n f z
        c D J H₀ Cp
        V (V+B^2+1) K Amp k C
        hq he he1 hc hD hJ
        hV.le hK hAmp hk hC.le
        hn hse hscale3
        hkMid hkNear hkInt hkFar
        hRoom hCut.ends hGap hWinLo
        hMass hLower hP
        (abs_le.mp hPlog).2
        hTrans hInt hFar
        hWin hWinLower hUpper
        hsmall hs2

    exact ⟨
      hI,hI.aestronglyMeasurable,
      hR0,hRelative,
      hWsharp,hW,hRsharp,

      c9_mass_norm_le volume ν hI
        (c14Window q w.im),

      c9_mass_norm_le volume ν hI
        (c14Window q (-w.im))⟩

  exact ⟨

    hOne p S fS zS
      haS hDataS hCutS
      hRoomS hMassS
      hLowerS hUpperS hExtS,

    hOne (p-1) T fT zT
      haT hDataT hCutT
      hRoomT hMassT
      hLowerT hUpperT hExtT

    ⟩

end
end Nuttall.DeficitII
