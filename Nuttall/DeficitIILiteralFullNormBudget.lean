import Nuttall.DeficitIIExteriorRelativeBudget
import Nuttall.DeficitIISameWindowUpperNormalizer
import Nuttall.DeficitIIGaussianAbsoluteLower
import Nuttall.DeficitIIGaussianAbsoluteUpper
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open scoped Topology

noncomputable section

def c51FullNormConstant (C M K : ℝ) : ℝ :=
  4*(M*Real.sqrt (16*Real.pi*K)*C)

/-- Full norm budget for the SAME supplied
physical saddle and the SAME literal density.

Central data: A51/A54.
Exterior data: the three local C50 receipts.
Window data: C45a/b.
Upper normalization: C49.

No assumed global remainder or integrability. -/
theorem c51_literal_full_norm_budget
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q p : ℕ)
    (χ : ℝ → ℝ)
    (z : ℂ)

    (c D J H₀ Cp V r₀ K M k C : ℝ)

    (hq : 0 < q)
    (he : 0 < e)
    (he1 : e ≤ 1)
    (hc : 0 < c)
    (hD : 0 ≤ D)
    (hJ : 0 ≤ J)
    (hV : 0 ≤ V)
    (hK : 0 < K)
    (hM : 0 ≤ M)
    (hk : 0 < k)
    (hC : 0 ≤ C)

    (hp : (q:ℝ)*lam = (p:ℝ))

    (hse : c13Scale (q:ℝ) ≤ e)
    (hscale3 : 1 ≤ (q:ℝ)*e^3)

    (hkMid : k ≤ c*Real.log 2)
    (hkNear : k ≤ 1/(16*K))
    (hkInt : k ≤ c38Rate V)
    (hkFar : k ≤ 1/1920) :

    let w := c18W S.a S.b z
    let xstar := w.re
    let ystar := w.im

    let ν := a51CentralDensity S q χ w
    let Nstar := a54CentralNormalizer S q χ w
    let s := c13Scale (q:ℝ)

    let E := c43Remainder q ystar

    let Cm :=
      a51CentralConstant D J *
        Real.exp (H₀+Cp)

    let Ci := 9*c38AmplitudeCap D
    let Cf := Real.pi*c37FarConstant D

    -- Retain the audited C46b constant.
    let Ctot :=
      Cm+4*(M*V)+
        (Ci+Cf)*Real.exp (H₀+Cp)

    let Bwin :=
      M*Nstar*
        Real.sqrt
          (Real.pi/((q:ℝ)/(16*K)))

    C28SaddleRoom S xstar c D →

    (χ (-S.b) = S.a ∧ χ S.b = S.a) →
    S.a+e^6 ≤ xstar →

    S.b+c13Width (q:ℝ) < ystar →

    -- CENTRAL receipt: A51/A54.
    A51CentralMassData S q χ w
      (a51PhysicalPrefactor S z)
      c D J Cp →

    -H₀ ≤ tempoLogAmplitude
      (q:ℝ) e
      (a51CentralAction S χ w)
      (Complex.log
        (a51PhysicalPrefactor S z)) →

    a51PhysicalPrefactor S z ≠ 0 →
    Real.log ‖a51PhysicalPrefactor S z‖ ≤ Cp →

    -- EXTERIOR receipts: C50.
    c44Receipt ν
      (c46UpperTransition q e S.b V ystar)
      (Nstar*(M*V)*
        Real.exp (-1/(16*K*s))) →

    c44Receipt ν
      (c38IntermediateSet S.b e V)
      (Ci*Real.exp
        (-c38Rate V*(q:ℝ)*e^4)) →

    c44Receipt ν
      (c37FarSet S.b)
      (Cf*Real.exp (-(q:ℝ)*e/1920)) →

    -- Actual absolute window mass: C45b.
    c44Receipt ν
      (c14Window q ystar) Bwin →

    -- Actual lower window mass: C45a.
    c46LowerConstant D*(Nstar/(q:ℝ)) ≤
      c8AbsMass volume ν
        (c14Window q ystar) →

    -- Exact output of C49 at this root.
    Nstar/Real.sqrt (q:ℝ) ≤
      C*e^(3/2:ℝ) →

    -- Scalar eventual guards only.
    (Ctot*(40320/k^8))*s ≤
      c46LowerConstant D →

    s^2 ≤ 1/2 →

    let W := ∫ y : ℝ, ‖ν y‖
    let R := c8AbsMass volume ν E
    let Cw := c51FullNormConstant C M K

    Integrable ν volume ∧
    0 ≤ R ∧
    R/Nstar ≤ Ctot*Real.exp (-k/s) ∧
    R ≤ s^2*W ∧
    W ≤ Cw*e^(3/2:ℝ) ∧
    W ≤ Cw ∧
    R ≤ Cw*s^2*e^(3/2:ℝ) := by

  intro w xstar ystar ν Nstar s E
    Cm Ci Cf Ctot Bwin
    hRoom hEnds hGap hWindow
    hCentral hLowerAmp hP hPlog
    hTransition hInt hFar
    hPlus hLowerWin hUpperNorm
    hsmall hs2 W R Cw

  -- Reuse the audited C44/C46b assembly.
  -- No new contour or integral splitting.
  obtain ⟨hI,hR0,hTail,hRelative,hTotal⟩ :=
    c46_same_window_relative_budget
      S q p χ z
      c D J H₀ Cp V r₀ K M k Bwin
      hq he he1 hc hD hJ hV hK hM hk
      hp hse hscale3
      hkMid hkNear hkInt hkFar
      hRoom hEnds hGap hWindow
      hCentral hLowerAmp hP hPlog
      hTransition hInt hFar
      hPlus hLowerWin hsmall

  change R ≤ s^2*W at hRelative
  change W ≤ 2*Bwin+R at hTotal

  have hW0 : 0 ≤ W := by
    unfold W
    exact integral_nonneg
      (fun y => norm_nonneg (ν y))

  -- Absorb the actual remainder into W.
  have hAbsorb : W ≤ 4*Bwin := by

    have H :=
      mul_le_mul_of_nonneg_right hs2 hW0

    linarith only [hTotal,hRelative,H]

  -- C45b + C49, with the original Nstar.
  have hBwin :
      Bwin ≤
        (M*Real.sqrt (16*Real.pi*K)*C) *
          e^(3/2:ℝ) := by

    unfold Bwin

    rw [show
      Real.pi/((q:ℝ)/(16*K)) =
        (16*Real.pi*K)/(q:ℝ) by field_simp <;> ring]

    rw [Real.sqrt_div
      (show 0 ≤ 16*Real.pi*K by positivity)]

    calc
      _ =
        (M*Real.sqrt (16*Real.pi*K)) *
          (Nstar/Real.sqrt (q:ℝ)) :=
        by ring

      _ ≤
        (M*Real.sqrt (16*Real.pi*K)) *
          (C*e^(3/2:ℝ)) :=
        mul_le_mul_of_nonneg_left
          hUpperNorm (by positivity)

      _ = _ := by ring

  have hWsharp :
      W ≤ Cw*e^(3/2:ℝ) := by

    calc
      _ ≤ 4*Bwin := hAbsorb

      _ ≤
        4*((M*Real.sqrt (16*Real.pi*K)*C) *
          e^(3/2:ℝ)) :=
        mul_le_mul_of_nonneg_left
          hBwin (by norm_num)

      _ = _ := by
        unfold Cw c51FullNormConstant
        ring

  have hCw : 0 ≤ Cw := by
    unfold Cw c51FullNormConstant
    positivity

  have hepow : e^(3/2:ℝ) ≤ 1 :=
    Real.rpow_le_one
      he.le he1 (by norm_num)

  have hWuniform : W ≤ Cw := by

    exact hWsharp.trans
      (mul_le_of_le_one_right hCw hepow)

  have hRsharp :
      R ≤ Cw*s^2*e^(3/2:ℝ) := by

    calc
      _ ≤ s^2*W := hRelative

      _ ≤ s^2*(Cw*e^(3/2:ℝ)) :=
        mul_le_mul_of_nonneg_left
          hWsharp (sq_nonneg s)

      _ = _ := by ring

  exact ⟨hI,hR0,hTail,hRelative,
    hWsharp,hWuniform,hRsharp⟩

end
end Nuttall.DeficitII
