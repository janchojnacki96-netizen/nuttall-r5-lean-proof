import Nuttall.DeficitIINormalizedTransitionBudget
import Nuttall.DeficitIISameWindowNormalizedMass
import Nuttall.DeficitIIMiddleNormalizedBudget
import Nuttall.DeficitIIFirstModeRawTails
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped ComplexConjugate Topology

noncomputable section

/-- The actual lower constant of C45a. -/
def c46LowerConstant (D : ℝ) : ℝ :=
  (‖c12Normalizer‖/2) *
    Real.exp (-10*(D+8))

theorem c46_exp_eight
    {k s : ℝ}
    (hk : 0 < k)
    (hs : 0 < s) :

    Real.exp (-k/s) ≤
      (40320/k^8)*s^8 := by

  have H :=
    polynomial_exp_invSq
      (k := k) (y := 1/s)
      hk (one_div_pos.mpr hs) 6

  norm_num [Nat.factorial] at H

  calc
    _ =
        s^6*((s^6)⁻¹*
          Real.exp (-(k*s⁻¹))) := by

      rw [show -(k*s⁻¹) =
        -k/s by ring]

      field_simp [hs.ne'] <;> ring

    _ ≤ s^6*((40320/k^8)*s^2) :=
      mul_le_mul_of_nonneg_left
        H (pow_nonneg hs.le 6)

    _ = _ := by
      field_simp [hs.ne',hk.ne'] <;> ring

/-- Exact relative absorption required by C9.

The weaker window lower bound Nstar/q
is already sufficient. -/
theorem c46_relative_absorption
    (q : ℕ)
    (Nstar R W C k m : ℝ)

    (hq : 0 < q)
    (hN : 0 < Nstar)
    (hC : 0 ≤ C)
    (hk : 0 < k)
    (hm : 0 ≤ m)

    (hLower :
      m*(Nstar/(q:ℝ)) ≤ W)

    (hTail :
      R/Nstar ≤
        C*Real.exp
          (-k/c13Scale (q:ℝ)))

    (hsmall :
      (C*(40320/k^8))*
        c13Scale (q:ℝ) ≤ m) :

    R ≤ (c13Scale (q:ℝ))^2*W := by

  let s := c13Scale (q:ℝ)

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hs : 0 < s :=
    c13_scale_pos hqR

  have hInv : 1/(q:ℝ) = s^5 := by

    apply (div_eq_iff hqR.ne').mpr

    calc
      1 = (q:ℝ)*s^5 :=
        (c13_scale_identity hqR).symm
      _ = _ := by ring

  have hTail' : R/Nstar ≤ m*s^7 := by

    calc
      _ ≤ C*Real.exp (-k/s) :=
        hTail

      _ ≤ C*((40320/k^8)*s^8) :=
        mul_le_mul_of_nonneg_left
          (c46_exp_eight hk hs) hC

      _ = (C*(40320/k^8)*s)*s^7 :=
        by ring

      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          hsmall (pow_nonneg hs.le 7)

  calc
    R ≤ (m*s^7)*Nstar :=
      (div_le_iff₀ hN).mp hTail'

    _ = s^2*(m*(Nstar/(q:ℝ))) := by
      rw [div_eq_mul_inv,
        ← one_div, hInv]
      ring

    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        hLower (sq_nonneg s)

/-- The SAME physical saddle, density
and normalization as A54 and C44.

Local receipts retain their actual
constants. No global tail is assumed. -/
theorem c46_same_window_relative_budget
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q p : ℕ)
    (χ : ℝ → ℝ)
    (z : ℂ)

    (c D J H₀ Cp V r₀ K M k Bwin : ℝ)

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

    (hp : (q:ℝ)*lam = (p:ℝ))

    (hse : c13Scale (q:ℝ) ≤ e)
    (hscale3 : 1 ≤ (q:ℝ)*e^3)

    -- Common rate, fixed before the tail.
    (hkMid : k ≤ c*Real.log 2)
    (hkNear : k ≤ 1/(16*K))
    (hkInt : k ≤ c38Rate V)
    (hkFar : k ≤ 1/1920) :

    let B := 2*Real.log 2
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

    let Ctot :=
      Cm+4*(M*V)+
        (Ci+Cf)*Real.exp (H₀+Cp)

    -- Physical saddle room, e.g. A49/A54.
    C28SaddleRoom S xstar c D →

    (χ (-S.b) = S.a ∧ χ S.b = S.a) →
    S.a+e^6 ≤ xstar →

    S.b+c13Width (q:ℝ) < ystar →

    -- A51 data belonging to A54.
    A51CentralMassData S q χ w
      (a51PhysicalPrefactor S z)
      c D J Cp →

    -- The ACTUAL A53 lower amplitude.
    -H₀ ≤ tempoLogAmplitude
      (q:ℝ) e
      (a51CentralAction S χ w)
      (Complex.log
        (a51PhysicalPrefactor S z)) →

    a51PhysicalPrefactor S z ≠ 0 →
    Real.log ‖a51PhysicalPrefactor S z‖ ≤ Cp →

    -- C46a, produced from C41a/b.
    c44Receipt ν
      (c46UpperTransition q e S.b V ystar)
      (Nstar*(M*V)*
        Real.exp (-1/(16*K*s))) →

    -- Actual C38 receipt.
    c44Receipt ν
      (c38IntermediateSet S.b e V)
      (Ci*Real.exp
        (-c38Rate V*(q:ℝ)*e^4)) →

    -- Actual C37 receipt.
    c44Receipt ν
      (c37FarSet S.b)
      (Cf*Real.exp (-(q:ℝ)*e/1920)) →

    -- C45b: absolute upper window mass.
    c44Receipt ν (c14Window q ystar) Bwin →

    -- C45a: actual weaker lower mass.
    c46LowerConstant D*(Nstar/(q:ℝ)) ≤
      c8AbsMass volume ν
        (c14Window q ystar) →

    -- ONLY a scalar eventual guard.
    (Ctot*(40320/k^8))*s ≤
      c46LowerConstant D →

    Integrable ν volume ∧

    0 ≤ c8AbsMass volume ν E ∧

    c8AbsMass volume ν E/Nstar ≤
      Ctot*Real.exp (-k/s) ∧

    c8AbsMass volume ν E ≤
      s^2*(∫ y : ℝ, ‖ν y‖) ∧

    (∫ y : ℝ, ‖ν y‖) ≤
      2*Bwin+c8AbsMass volume ν E := by

  intro B w xstar ystar ν Nstar s E
    Cm Ci Cf Ctot
    hRoom hEnds hGap hWindow
    hCentral hLowerAmp hP hPlog
    hTransition hInt hFar
    hPlus hLowerWin hsmall

  have hs : 0 < s :=
    c13_scale_pos (by exact_mod_cast hq)

  have hN : 0 < Nstar :=
    Real.exp_pos _

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  have hx : 0 < xstar :=
    (mul_pos hc (pow_pos he 3)).trans_le
      hRoom.lower

  have hlo : χ (-S.b)+e^6 ≤ xstar := by
    rwa [hEnds.1]

  have hhi : χ S.b+e^6 ≤ xstar := by
    rwa [hEnds.2]

  -- A53 + C31, with the exact A54 normalizer.
  have hInv :
      Nstar⁻¹ ≤ Real.exp (H₀+Cp) := by

    change
      (a54CentralNormalizer S q χ w)⁻¹ ≤ _

    rw [a54_c44_normalizer_eq]

    exact c31_normalizer_inverse_cap
      q e H₀ Cp
      (a51CentralAction S χ w)
      (a51PhysicalPrefactor S z)
      hq he hP hscale3 hLowerAmp hPlog

  -- A54: same normalized middle mass.
  have hMidNorm :
      a51CentralMass S q χ w/Nstar ≤
        Cm*Real.exp
          (-(c*Real.log 2)/s) :=

    a54_normalized_from_lower
      S q χ z hCentral hLowerAmp

  let Bm :=
    Nstar*(Cm*Real.exp (-(c*Real.log 2)/s))

  let Bn :=
    M*V*Real.exp (-1/(16*K*s))

  let Br := Nstar*Bn

  let Bi :=
    Ci*Real.exp
      (-c38Rate V*(q:ℝ)*e^4)

  let Bf :=
    Cf*Real.exp (-(q:ℝ)*e/1920)

  have hMid :
      c44Receipt ν (Icc (-S.b) S.b) Bm := by

    refine ⟨hCentral.integrable,?_⟩

    exact
      ((div_le_iff₀ hN).mp
        hMidNorm).trans_eq (by ring)

  -- Restrict the full upper transition receipt
  -- to the ORIGINAL C19 and C39 sets.
  have hTransition' :
      c44Receipt ν
        (c46UpperTransition q e S.b V ystar)
        Br := by

    convert hTransition using 1 <;>
      unfold Br Bn <;> ring

  have hRemote :
      c44Receipt ν
        (c19RemoteBand
          q e S.b V B r₀ ystar) Br :=
    c44_receipt_restrict
      hTransition'
      (fun y hy => ⟨hy.1.1,hy.2⟩)

  have hNearRaw :
      c44Receipt ν
        (c39UpperNearBand
          q e S.b V B r₀ ystar) Br :=
    c44_receipt_restrict
      hTransition'
      (fun y hy => ⟨hy.1.1,hy.2⟩)

  have hNear :
      IntegrableOn ν
        (c39UpperNearBand
          q e S.b V B r₀ ystar) volume ∧

      c8AbsMass volume ν
        (c39UpperNearBand
          q e S.b V B r₀ ystar)/Nstar ≤ Bn := by

    refine ⟨hNearRaw.1,?_⟩
    apply (div_le_iff₀ hN).mpr
    exact hNearRaw.2.trans_eq (by unfold Br; ring)

  -- The audited C44 assembly, unchanged.
  obtain ⟨hIE,hRaw,hNormalized⟩ :=
    c44_assemble_exterior_mass
      q p χ V B r₀ ystar
      Bm Br Bn Bi Bf
      hq he hu S.b_pos hx
      hlo hhi hp
      hMid hRemote hNear hInt hFar

  let Rmass := c8AbsMass volume ν E
  let Exp := Real.exp (-k/s)

  have hSplit :
      Rmass/Nstar ≤
        Cm*Real.exp (-(c*Real.log 2)/s)+
          4*Bn+
          (Bi+Bf)*Nstar⁻¹ := by

    refine hNormalized.trans_eq ?_

    change (Bm + 2*Br + Bi + Bf)/Nstar + 2*Bn = _
    unfold Bm Br
    field_simp [hN.ne'] <;> ring

  -- C31 physical scale.
  have hscale4 :
      1/s ≤ (q:ℝ)*e^4 := by

    calc
      _ = (q:ℝ)*s^4 :=
        (c15_scale_four hq).symm

      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hs.le hse 4)
          (by positivity)

  have he3 : e^3 ≤ 1 := by
    simpa using
      pow_le_pow_left₀ he.le he1 3

  have he4 : e^4 ≤ e := by
    calc
      _ = e*e^3 := by ring
      _ ≤ e*1 :=
        mul_le_mul_of_nonneg_left he3 he.le
      _ = _ := mul_one _

  have hscale1 :
      1/s ≤ (q:ℝ)*e :=
    hscale4.trans
      (mul_le_mul_of_nonneg_left
        he4 (by positivity))

  have hExpRate (a : ℝ)
      (ha : k ≤ a) :
      Real.exp (-a/s) ≤ Exp := by

    apply Real.exp_le_exp.mpr

    have H :=
      div_le_div_of_nonneg_right ha hs.le

    change -a/s ≤ -k/s
    simpa only [neg_div] using neg_le_neg H

  have hExpTime (a t : ℝ)
      (ha : k ≤ a)
      (ht : 1/s ≤ t) :

      Real.exp (-a*t) ≤ Exp := by

    have H :
        k*(1/s) ≤ a*t :=

      (mul_le_mul_of_nonneg_right
        ha (one_div_nonneg.mpr hs.le)).trans

        (mul_le_mul_of_nonneg_left
          ht (hk.le.trans ha))

    apply Real.exp_le_exp.mpr

    change -a*t ≤ -k/s

    calc
      _ = -(a*t) := by ring
      _ ≤ -(k*(1/s)) := neg_le_neg H
      _ = _ := by ring

  have hCm : 0 ≤ Cm := by

    unfold Cm a51CentralConstant

    have hPow :
        0 ≤ (D+6*J+7+4)^(7/4:ℝ) :=
      Real.rpow_nonneg (by linarith) _

    positivity

  have hCi : 0 ≤ Ci := by
    unfold Ci c38AmplitudeCap
    exact mul_nonneg (by norm_num)
      (mul_nonneg (norm_nonneg _)
        (mul_nonneg (by norm_num)
          (Real.rpow_nonneg
            (by linarith only [hD]) _)))

  have hCf : 0 ≤ Cf := by
    unfold Cf c37FarConstant
    positivity

  have hMidBound :
      Cm*Real.exp (-(c*Real.log 2)/s) ≤
        Cm*Exp :=
    mul_le_mul_of_nonneg_left
      (hExpRate _ hkMid) hCm

  have hNearBound :
      Bn ≤ (M*V)*Exp := by

    unfold Bn

    apply mul_le_mul_of_nonneg_left
      _ (mul_nonneg hM hV)

    have H := hExpRate _ hkNear

    simpa only [neg_div,div_div] using H

  have hIntBound : Bi ≤ Ci*Exp := by

    unfold Bi

    apply mul_le_mul_of_nonneg_left _ hCi

    convert hExpTime
      (c38Rate V) ((q:ℝ)*e^4)
      hkInt hscale4 using 1 <;> ring

  have hFarBound : Bf ≤ Cf*Exp := by

    unfold Bf

    apply mul_le_mul_of_nonneg_left _ hCf

    convert hExpTime
      (1/1920) ((q:ℝ)*e)
      hkFar hscale1 using 1 <;> ring

  have hRest :
      (Bi+Bf)*Nstar⁻¹ ≤
        ((Ci+Cf)*Exp)*
          Real.exp (H₀+Cp) := by

    have H :
        Bi+Bf ≤ (Ci+Cf)*Exp := by
      linarith only [hIntBound,hFarBound,
        show (Ci+Cf)*Exp =
          Ci*Exp+Cf*Exp by ring]

    exact mul_le_mul H hInv
      (inv_nonneg.mpr hN.le)
      (mul_nonneg
        (add_nonneg hCi hCf)
        (Real.exp_pos _).le)

  have hTail :
      Rmass/Nstar ≤ Ctot*Exp := by

    unfold Ctot

    calc
      _ ≤
        Cm*Real.exp (-(c*Real.log 2)/s)+
          4*Bn+(Bi+Bf)*Nstar⁻¹ :=
        hSplit

      _ ≤
        Cm*Exp+4*((M*V)*Exp)+
          ((Ci+Cf)*Exp)*
            Real.exp (H₀+Cp) := by

        exact add_le_add
          (add_le_add hMidBound
            (mul_le_mul_of_nonneg_left
              hNearBound (by norm_num)))
          hRest

      _ = _ := by ring

  -- C42 reflection, applied to the TRUE window.
  have hReflect :
      ∀ y ∈ c14Window q ystar,
        ν (-y) = conj (ν y) := by

    intro y hy

    have hyB : S.b < y := by
      change
        ystar-c13Width (q:ℝ) ≤ y ∧
          y ≤ ystar+c13Width (q:ℝ)
        at hy

      linarith only [hWindow,hy.1]

    exact c42_literal_density_reflection
      q p χ hq he hu S.b_pos hx
      hlo hhi hp y hyB

  obtain ⟨hIMinus,hEqMinus⟩ :=
    c43_reflect_abs_mass
      ν (c14Window q ystar)
      measurableSet_Icc
      hReflect hPlus.1

  have hSet :
      (fun y : ℝ => -y) ⁻¹'
        c14Window q ystar =
          c14Window q (-ystar) := by

    ext y
    exact c42_window_neg_mem q ystar y

  rw [hSet] at hIMinus hEqMinus

  have hMinus :
      c44Receipt ν
        (c14Window q (-ystar)) Bwin :=
    ⟨hIMinus,hEqMinus.trans_le hPlus.2⟩

  -- Existing total-mass assembly.
  obtain ⟨hI,hWup⟩ :=
    c44_total_from_windows
      ν q ystar Bwin Bwin Rmass
      hPlus hMinus ⟨hIE,le_rfl⟩

  have hLowerW :
      c46LowerConstant D*(Nstar/(q:ℝ)) ≤
        ∫ y : ℝ, ‖ν y‖ := by

    refine hLowerWin.trans ?_

    unfold c8AbsMass

    exact setIntegral_le_integral
      hI.norm
      (Eventually.of_forall
        (fun y => norm_nonneg (ν y)))

  have hCtot : 0 ≤ Ctot := by
    unfold Ctot
    positivity

  have hm : 0 ≤ c46LowerConstant D := by
    unfold c46LowerConstant
    positivity

  -- EXACT relative inequality required by C9.
  have hRelative :=
    c46_relative_absorption
      q Nstar Rmass
      (∫ y : ℝ, ‖ν y‖)
      Ctot k (c46LowerConstant D)

      hq hN hCtot hk hm
      hLowerW hTail hsmall

  refine ⟨hI,?_,hTail,hRelative,?_⟩

  · unfold c8AbsMass
    exact integral_nonneg
      (fun y => norm_nonneg _)

  · exact hWup.trans_eq (by ring)

end
end Nuttall.DeficitII
