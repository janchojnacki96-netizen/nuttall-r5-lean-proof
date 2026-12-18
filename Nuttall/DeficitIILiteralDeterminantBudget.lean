import Nuttall.DeficitIIExteriorRelativeBudget
import Nuttall.DeficitIIRemainderAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter Asymptotics
open Nuttall.DeficitI
open scoped Topology

noncomputable section

/-- Uniform scalar gate for the actual C9
geometric-series argument.

Cw is fixed before q tends to infinity.
No kernel or integral estimate is repeated. -/
theorem eventually_c52_norm_gate
    (A₀ Cw : ℝ) (N : ℕ)
    (hA₀ : 1 ≤ A₀)
    (hCw : 0 ≤ Cw)
    (hWA : Cw ≤ A₀) :

    ∀ᶠ q : ℝ in atTop,

      1 ≤ c11Envelope A₀ N q ∧

      Cw ≤ c11Envelope A₀ N q ∧

      (2*c11Envelope A₀ N q*Cw)*
        (c13Scale q)^2 ≤ 1/2 := by

  let D := 2*A₀*Cw
  let γ := 1/(2*(D+1))

  have hD : 0 ≤ D := by
    unfold D
    positivity

  have hγ : 0 < γ := by
    unfold γ
    positivity

  have hlog :
      (fun q : ℝ => (Real.log q)^N)
        =o[atTop]
      (fun q : ℝ => q^(1/5:ℝ)) := by

    simpa only [Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop
        (N:ℝ) (by norm_num : (0:ℝ)<1/5)

  filter_upwards [
    hlog.bound hγ,
    eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop (2:ℝ)
    ] with q H hqexp hq2

  have hq : 0 < q := by linarith

  have hLog : 1 ≤ Real.log q := by
    calc
      1 = Real.log (Real.exp 1) :=
        (Real.log_exp 1).symm
      _ ≤ _ :=
        Real.log_le_log
          (Real.exp_pos _) hqexp

  have hLogPow : 1 ≤ (Real.log q)^N := by
    simpa only [one_pow] using
      pow_le_pow_left₀
        (show (0:ℝ) ≤ 1 by norm_num)
        hLog N

  have hEnv : A₀ ≤ c11Envelope A₀ N q := by

    unfold c11Envelope

    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left
        hLogPow
        (show 0 ≤ A₀ by linarith)

  refine ⟨hA₀.trans hEnv,hWA.trans hEnv,?_⟩

  let s := c13Scale q

  have hs : 0 < s :=
    c13_scale_pos hq

  have hs1 : s ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith) (by norm_num)

  have hs2 : s^2 ≤ s := by
    simpa only [pow_two,mul_one] using
      mul_le_mul_of_nonneg_left hs1 hs.le

  have hPow :
      0 < q^(1/5:ℝ) :=
    Real.rpow_pos_of_pos hq _

  have hCompare :
      (Real.log q)^N ≤
        γ*q^(1/5:ℝ) := by

    simpa only [
      Real.norm_eq_abs,
      abs_of_nonneg
        (pow_nonneg
          (show 0 ≤ Real.log q by linarith) N),
      abs_of_nonneg hPow.le]
      using H

  have hQuot :
      (Real.log q)^N /
        q^(1/5:ℝ) ≤ γ :=
    (div_le_iff₀ hPow).mpr hCompare

  have hLogMul :
      (Real.log q)^N*s ≤ γ := by

    simpa only [
      s,c13Scale,Real.rpow_neg hq.le,
      div_eq_mul_inv]
      using hQuot

  change
    (2*c11Envelope A₀ N q*Cw)*s^2
      ≤ 1/2

  calc
    _ = (D*(Real.log q)^N)*s^2 := by
      unfold D c11Envelope
      ring

    _ ≤ (D*(Real.log q)^N)*s :=
      mul_le_mul_of_nonneg_left hs2
        (mul_nonneg hD
          (pow_nonneg
            (by linarith only [hLog]) N))

    _ = D*((Real.log q)^N*s) :=
      by ring

    _ ≤ D*γ :=
      mul_le_mul_of_nonneg_left hLogMul hD

    _ = D/(2*(D+1)) := by
      unfold γ
      ring

    _ ≤ 1/2 := by
      apply (div_le_iff₀
        (show 0 < 2*(D+1) by positivity)).mpr
      linarith

/-- C51 -> actual C9 -> C11c receipts.

The density, saddle centers, windows and
absolute masses are all literal.

The reproducing-kernel and weighted-moment
identities remain explicit analytic inputs.
No signed mixed-term replacement is assumed. -/
theorem c52_literal_c9_receipt
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q p : ℕ)
    (χ : ℝ → ℝ)
    (z : ℂ)

    (A : Matrix (Fin p) (Fin p) ℂ)
    (f g : Fin p → ℝ → ℂ)
    (K : ℝ → ℝ → ℂ)

    (C L Cw A₀ : ℝ)
    (N : ℕ)

    (hq : 0 < q)
    (hp : 2 ≤ p)
    (hA : A.det ≠ 0)

    (hK :
      K = c4Kernel f
        (c4Contract A⁻¹ g))

    (hL : 0 ≤ L)
    (hCL : 2*L ≤ C)
    (hbase : ∀ x y, ‖K x y‖ ≤ C)

    (hEnv : 1 ≤ c11Envelope A₀ N (q:ℝ))
    (hCP : C ≤ c11Envelope A₀ N (q:ℝ))
    (hWP : Cw ≤ c11Envelope A₀ N (q:ℝ))

    (hGate :
      (2*c11Envelope A₀ N (q:ℝ)*Cw)*
        (c13Scale (q:ℝ))^2 ≤ 1/2) :

    let w := c18W S.a S.b z
    let ystar := w.im
    let ν := a51CentralDensity S q χ w

    let U := c14Window q ystar
    let V := c14Window q (-ystar)

    let δ := (c13Scale (q:ℝ))^2

    let W := ∫ y : ℝ, ‖ν y‖
    let R := c8AbsMass volume ν
      (c43Remainder q ystar)

    let Ap := c8Mass volume ν U
    let Am := c8Mass volume ν V

    let Kq :=
      c7Matrix K ![ystar,-ystar]

    let Q :=
      (A+c3MomentMatrix volume
        (c4Weighted ν g) f).det/A.det

    S.b+c13Width (q:ℝ) < ystar →

    (∀ i j,
      Integrable
        (fun y => (ν y*g i y)*f j y) volume) →

    c9Local K U ystar (L*δ) →
    c9Local K V (-ystar) (L*δ) →

    -- Exact outputs of C51.
    Integrable ν volume →
    R ≤ δ*W →
    W ≤ Cw →

    -- hphysical, exactly as in C11c.
    (1 ≤ c11Envelope A₀ N (q:ℝ) ∧
      0 ≤ L ∧
      C ≤ c11Envelope A₀ N (q:ℝ) ∧
      L ≤ c11Envelope A₀ N (q:ℝ) ∧
      W ≤ c11Envelope A₀ N (q:ℝ) ∧
      0 ≤ R ∧
      δ = (c11Scale (q:ℝ))^2 ∧
      R ≤ δ*W) ∧

    -- hmass, for signed window integrals.
    (‖Ap‖ ≤ W ∧ ‖Am‖ ≤ W) ∧

    -- h16, BEFORE either replacement.
    ‖Q-c11Saddle Ap Am Kq‖ ≤
      c9Error C L δ W R := by

  intro w ystar ν U V δ W R Ap Am Kq Q
    hWindow hMom hUloc hVloc
    hI hRelative hW

  have hC : 0 ≤ C := by
    linarith only [hL,hCL]

  have hW0 : 0 ≤ W :=
    integral_nonneg
      (fun y => norm_nonneg (ν y))

  have hR0 : 0 ≤ R :=
    integral_nonneg
      (fun y => norm_nonneg (ν y))

  have hδ : 0 < δ :=
    pow_pos
      (c13_scale_pos
        (by exact_mod_cast hq)) 2

  have hδ1 : δ ≤ 1 := by

    simpa only [δ,one_pow] using
      pow_le_pow_left₀
        (c13_scale_pos
          (by exact_mod_cast hq)).le
        (c15_scale_le_one hq) 2

  -- Remove C9's independent smallness
  -- premise using the actual total mass.
  have hCW :
      C*W ≤ c11Envelope A₀ N (q:ℝ)*Cw :=
    mul_le_mul hCP hW hW0
      (zero_le_one.trans hEnv)

  have hsmall : (2*C*W)*δ ≤ 1/2 := by

    calc
      _ = 2*(C*W)*δ := by ring

      _ ≤
        2*(c11Envelope A₀ N (q:ℝ)*Cw)*δ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            hCW (by norm_num))
          hδ.le

      _ ≤ _ := by
        convert hGate using 1 <;> ring

  have hDisjoint : Disjoint U V :=
    c14_windows_disjoint
      q S.b ystar S.b_pos.le hWindow

  -- Existing full signed determinant reduction.
  have H :=
    c9_two_saddle_ratio
      hp volume A hA f g ν hI hMom
      K hK U V
      measurableSet_Icc measurableSet_Icc
      hDisjoint
      ystar (-ystar)
      C L δ
      hC hL hδ hδ1 hCL
      hbase hUloc hVloc
      hRelative hsmall

  have h16 :
      ‖Q-c11Saddle Ap Am Kq‖ ≤
        c9Error C L δ W R := by

    simpa [
      Q,c11Saddle,c9MassModel,
      Kq,c7Matrix,Matrix.det_fin_two,
      c7PairDet,Ap,Am,R,c43Remainder,U,V]
      using H

  refine ⟨?_,?_,h16⟩

  · exact ⟨
      hEnv,hL,hCP,
      by linarith only [hCL,hL,hCP],
      hW.trans hWP,
      hR0,rfl,hRelative⟩

  · exact ⟨
      c9_mass_norm_le volume ν hI U,
      c9_mass_norm_le volume ν hI V⟩

end
end Nuttall.DeficitII
