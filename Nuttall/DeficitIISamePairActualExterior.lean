import Nuttall.DeficitIISamePairUpperWindows
import Nuttall.DeficitIILargeTransitionBand
import Nuttall.DeficitIITransitionAmplitudeReceipt
import Nuttall.DeficitIIActualExteriorMass
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology

noncomputable section

set_option autoImplicit false

def a65TransitionV (D : ℝ) : ℝ :=
  max 26 (38400*D)

def a65TransitionK (D : ℝ) : ℝ :=
  Real.sqrt (a65TransitionV D+D)

def a65TransitionAmp (D : ℝ) : ℝ :=
  ‖c12Normalizer‖*
    (36*(D+5)^(7/4:ℝ))

/-- Local and exterior receipts on the
    SAME actual stationary contour.

    All normalization factors are literal. -/
def A65ExteriorData
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (f : ℝ → ℝ)
    (z : ℂ) : Prop :=

  let B := 2*Real.log 2
  let D := 3*B^2

  let V := a65TransitionV D
  let K := a65TransitionK D
  let Cplus := a65TransitionAmp D

  let w := c18W S.a S.b z
  let ν := a51CentralDensity S q f w
  let Nstar := a54CentralNormalizer S q f w

  let Bt :=
    Nstar*(Cplus*V)*
      Real.exp
        (-1/(16*K*c13Scale (q:ℝ)))

  let Bi :=
    (9*c38AmplitudeCap D)*
      Real.exp
        (-c38Rate V*(q:ℝ)*e^4)

  let Bf :=
    Real.pi*c37FarConstant D*
      Real.exp (-(q:ℝ)*e/1920)

  A62UpperWindowData S q f z ∧

  S.a+e^6 ≤ w.re ∧

  S.b+c13Width (q:ℝ) < w.im ∧

  w.im+c13Width (q:ℝ) <
    S.b+e^2*V ∧

  c44Receipt ν
    (c46UpperTransition
      q e S.b V w.im) Bt ∧

  c44Receipt ν
    (c38IntermediateSet S.b e V) Bi ∧

  c44Receipt ν
    (c37FarSet S.b) Bf ∧

  c44Receipt ν
    (c47ExteriorSet q S.b w.im)
    (2*Bt+Bi+Bf)

/-- ONE common tail for the actual
    rank p and its predecessor.

    A63 supplies the original windows.
    A64 supplies the large-band decay.
    A62b supplies the large-band amplitude.
    C50 supplies the literal exterior masses.

    No saddle or contour is selected. -/
theorem eventually_a65_same_pair_exterior
    (t₀ r : ℝ)
    (α : ℂ)

    (ht₀ : 0 < t₀)
    (hr : 0 < r)
    (hr1 : r ≤ 1)
    (hα : α^2 = I)

    (W : ℕ → ℝ)
    (hW : ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,
        W q = tempoPhysicalW q hq t₀) :

    let B := 2*Real.log 2
    let M := 2*B^2
    let A := tempoA16Band M+1
    let c := B^2/2
    let D := 3*B^2

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q)
        (j : Fin 5) (er e : ℝ),

        let e₀ :=
          tempoPhysicalEps q hq t₀

        let p :=
          tempoCandidateRank W
            (tempoA16U W) q j.val

        |er-e₀| ≤ M*e₀^3 →

        e ∈ Icc
          (er-10/(q:ℝ))
          (er+10/(q:ℝ)) →

        ∀ {δ m X J d U s ND : ℝ}

          (S : TempoA16Saddle e
            ((p:ℝ)/(q:ℝ)))

          (T : TempoA16Saddle e
            (((p-1:ℕ):ℝ)/(q:ℝ)))

          (fS fT : ℝ → ℝ)
          (zS zT : ℂ),

          0 < m →

          |S.a| ≤ A*e^3 →
          |T.a| ≤ A*e^3 →

          A44PhysicalCutData
            S fS δ m X J d U →

          A44PhysicalCutData
            T fT δ m X J d U →

          A52StationaryData S fS zS B →
          A52StationaryData T fT zT B →

          A59D33WindowData
            S fS zS B r s ND α →

          A59D33WindowData
            T fT zT B r s ND α →

          C28SaddleRoom
            S (c18W S.a S.b zS).re c D →

          C28SaddleRoom
            T (c18W T.a T.b zT).re c D →

          A65ExteriorData S q fS zS ∧
          A65ExteriorData T q fT zT := by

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

  -- Fix ALL large-transition constants
  -- before selecting the eventual tail.

  let V := a65TransitionV D
  let K := a65TransitionK D
  let Cplus := a65TransitionAmp D

  have hV26 : 26 ≤ V :=
    le_max_left _ _

  have hVD : 38400*D ≤ V :=
    le_max_right _ _

  have hV1 : 1 ≤ V := by
    linarith only [hV26]

  have hV0 : 0 ≤ V := by
    linarith only [hV26]

  have hVDpos : 0 < V+D := by
    linarith only [hV26,hD]

  have hK : 0 < K := by
    change 0 < Real.sqrt (V+D)
    exact Real.sqrt_pos.2 hVDpos

  have hcap : V+D ≤ K^2 := by
    change V+D ≤ (Real.sqrt (V+D))^2
    rw [Real.sq_sqrt hVDpos.le]

  have hCplus : 0 ≤ Cplus := by
    unfold Cplus a65TransitionAmp
    positivity

  -- Strengthen the existing A58 threshold.
  -- This supplies BOTH 32 and 7680.

  let c₀ : ℝ := min c (1/128)

  have hc₀ : 0 < c₀ :=
    lt_min hc (by norm_num)

  let η : ℝ :=
    1/(384*(A+1))

  have hη : 0 < η := by
    unfold η
    positivity

  filter_upwards [

    eventually_a56_five_rank_indices
      t₀ W hW,

    eventually_a61_literal_upper_window_with_band
      t₀ M A r α
      ht₀ hM hA hr hr1 hα,

    eventually_a64_large_transition_band
      t₀ M A r V K α
      ht₀ hM hA hr hr1 hα
      hV26 hK hcap,

    eventually_a62_transition_amplitude
      t₀ M A c D V
      ht₀ hM hA hc hD hV0,

    eventually_a58_gaussian_window_guards
      t₀ M c₀ ht₀ hM hc₀,

    eventually_c27_window_small
      t₀ M η ht₀ hM hη

    ] with q HIndex H63 H64 H62
      H58 HSmall

  intro hq j er e e₀ p
    hcenter hwin
    δ m X J d U s ND
    S T fS fT zS zT
    hm haS haT
    hCutS hCutT
    hDataS hDataT
    hDiskS hDiskT
    hRoomS hRoomT

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  obtain ⟨he,heSmall,_,hLarge₀,_⟩ :=
    H58 hq er e hcenter hwin

  have he1 : e ≤ 1 :=
    heSmall.trans (by norm_num)

  have hC₀c : c₀ ≤ c :=
    min_le_left _ _

  have hC₀cap : c₀ ≤ (1/128:ℝ) :=
    min_le_right _ _

  have hScaleNonneg :
      0 ≤ 4*(q:ℝ)*e^4 := by
    positivity

  have hLarge :
      32 ≤ 4*(q:ℝ)*c*e^4 := by

    have H :=
      mul_le_mul_of_nonneg_right
        hC₀c hScaleNonneg

    nlinarith only [H,hLarge₀]

  have he3 : e^3 ≤ 1 := by

    simpa using
      pow_le_pow_left₀ he.le he1 3

  have he4 : e^4 ≤ e := by

    calc
      e^4 = e^3*e := by ring

      _ ≤ 1*e :=
        mul_le_mul_of_nonneg_right
          he3 he.le

      _ = e := by ring

  -- C50's far-wing threshold.

  have hqe : 7680 ≤ (q:ℝ)*e := by

    have H :=
      mul_le_mul_of_nonneg_right
        hC₀cap hScaleNonneg

    have H' :=
      mul_le_mul_of_nonneg_left
        he4 hqR.le

    nlinarith only [H,H',hLarge₀]

  -- C50's signed physical geometry budget.

  have hAe : 384*A*e ≤ 1 := by

    have hSmall :=
      (HSmall hq er e hcenter hwin).2

    have H :=
      (lt_div_iff₀
        (show 0 < 384*(A+1)
          by positivity)).mp hSmall

    nlinarith only [H,he.le]

  have he2 : e^2 ≤ e := by

    nlinarith only [
      mul_nonneg he.le
        (sub_nonneg.mpr he1)]

  obtain ⟨hVsmall,hAmpAll⟩ :=
    H62 hq er e hcenter hwin

  have hVsmall' : V*e^2 ≤ 1 := by
    simpa only [mul_comm V (e^2)] using
      hVsmall

  -- The only pointwise assembly.
  -- It accepts a supplied actual rank
  -- and NEVER constructs a saddle.

  have hOne
      (n : ℕ)

      (R : TempoA16Saddle e
        ((n:ℝ)/(q:ℝ)))

      (f : ℝ → ℝ)
      (z : ℂ)

      (hnear :
        |(n:ℝ)/(q:ℝ)-
          (1+e₀*tempoA16CentralU e₀)|
            ≤ 10/(q:ℝ))

      (ha : |R.a| ≤ A*e^3)

      (hCut :
        A44PhysicalCutData
          R f δ m X J d U)

      (hData :
        A52StationaryData R f z B)

      (hDisk :
        A59D33WindowData
          R f z B r s ND α)

      (hRoom :
        C28SaddleRoom
          R (c18W R.a R.b z).re c D) :

      A65ExteriorData R q f z := by

    let w := c18W R.a R.b z

    -- Original upper-window receipt
    -- and exact strict clearances A63.

    obtain ⟨hBand,hMeas,hLocalQuad,
      hI,hLower,hUpper,_,hLo,hHi26⟩ :=
      H63 hq er e
        ((n:ℝ)/(q:ℝ))
        hcenter hwin hnear
        R f z hm ha
        hCut hData hDisk hRoom

    have hLocal :
        A62UpperWindowData R q f z :=
      ⟨hBand,hMeas,hLocalQuad,
        hI,hLower,hUpper⟩

    obtain ⟨hWinLo,hWinHi⟩ :=
      a63_transition_clearance_mono
        hV26 hLo hHi26

    -- Actual large-band C41a.
    -- No transfer of decay from V=26.

    obtain ⟨hgap,hQuad⟩ :=
      H64 hq er e
        ((n:ℝ)/(q:ℝ))
        hcenter hwin hnear
        R f z hm ha
        hCut hData hDisk hRoom

    -- Literal amplitude on the
    -- WHOLE large transition band.

    have hAmp :=
      hAmpAll R w.re ha hRoom

    have hBudget :
        384*|R.a| ≤ e := by

      calc
        _ ≤ 384*(A*e^3) :=
          mul_le_mul_of_nonneg_left
            ha (by norm_num)

        _ = (384*A*e)*e^2 := by ring

        _ ≤ 1*e^2 :=
          mul_le_mul_of_nonneg_right
            hAe (sq_nonneg e)

        _ ≤ e := by
          simpa using he2

    -- Exact integer-rank normalization.

    have hn :
        (q:ℝ)*((n:ℝ)/(q:ℝ)) =
          (n:ℝ) := by
      field_simp [hqR.ne']

    have hInterior :
        ∀ y ∈ Ioo (-R.b) R.b,
          R.a < f y := by

      intro y hy

      have H :=
        (hCut.level_depth y
          (Ioo_subset_Icc_self hy)).2.2

      have hAbs : |y| < R.b :=
        abs_lt.mpr ⟨hy.1,hy.2⟩

      linarith only [
        H,mul_pos hm (sub_pos.mpr hAbs)]

    -- All C50 inputs are now produced
    -- on exactly the original w.

    have hExterior :=
      c50_actual_exterior_mass
        R q n f z
        c D V B (V+B^2+1) K Cplus
        hq he he1 hc hD hK hCplus
        hn hBudget
        hV1 hVD hVsmall'
        hLarge hqe
        hCut.cont hCut.ends hInterior
        hRoom hgap hWinLo hWinHi
        hQuad hAmp

    exact ⟨hLocal,hgap,hWinLo,hWinHi,
      hExterior⟩

  -- Recover the two actual rank receipts
  -- from the SAME A56 arithmetic.

  obtain ⟨_,hNearS,hNearT⟩ :=
    HIndex hq j

  have hNS :
      |(p:ℝ)/(q:ℝ)-
        (1+e₀*tempoA16CentralU e₀)|
          ≤ 10/(q:ℝ) :=

    hNearS.trans
      (div_le_div_of_nonneg_right
        (by norm_num) hqR.le)

  have hNT :
      |((p-1:ℕ):ℝ)/(q:ℝ)-
        (1+e₀*tempoA16CentralU e₀)|
          ≤ 10/(q:ℝ) :=

    hNearT.trans
      (div_le_div_of_nonneg_right
        (by norm_num) hqR.le)

  exact ⟨

    hOne p S fS zS hNS haS
      hCutS hDataS hDiskS hRoomS,

    hOne (p-1) T fT zT hNT haT
      hCutT hDataT hDiskT hRoomT

    ⟩

end
end Nuttall.DeficitII
