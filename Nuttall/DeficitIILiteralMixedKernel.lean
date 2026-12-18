import Nuttall.DeficitIILiteralFullFredholm
import Nuttall.DeficitIILowerRingReflection
import Nuttall.DeficitIIPhysicalActionStability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter
open Nuttall.DeficitI
open scoped ComplexConjugate Topology

noncomputable section

/-- Exact mixed CD entry at the SAME physical
saddle and its conjugate.

The half-phase gauge retains the integer
parity factor. The denominator is the actual
vertical separation, not a limiting value. -/
theorem c53_literal_mixed_kernel
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q n : ℕ)
    (χ : ℝ → ℝ)
    (z : ℂ)
    (ℓ : CDFunctional)
    (U : ℂ → Fin 2 → ℂ)

    (hRank :
      (q:ℝ)*lam = ((n+1:ℕ):ℝ))

    (h0 : (cdMoment ℓ n).det ≠ 0)
    (h1 : (cdMoment ℓ (n+1)).det ≠ 0)

    (hData :
      A52StationaryData S χ z
        (2*Real.log 2)) :

    let w := c18W S.a S.b z

    let J :=
      c18JointPhi
        (c18Params S.a S.b S.u S.h S.R e,z)

    let G :=
      c18LiteralG
        S.a S.b S.u S.h S.R lam e χ

    let ell :=
      calibratedMellinLevel
        S.a S.u S.h S.R lam e

    let s := tempoPhaseScalar q G ell

    let Y :=
      cdGaugeY ℓ n
        (cdTempoLeftGauge ((q:ℂ)*ell/2)) s

    S.b < w.im →
    0 < w.re →

    U =ᶠ[𝓝 w] Y →
    U =ᶠ[𝓝 (conj w)] Y →

    cdColumnKernel U w (conj w) =

      (-1:ℂ)^(n+1) *

      ((Real.exp
        (-(q:ℝ)*
          (J.re+
            (physicalMellinPotential e w).re))
        : ℝ):ℂ) *

      (cdColumnDet
        (cdTempoY ℓ n w)
        (cdTempoY ℓ n (conj w)) /

        (-(2:ℂ)*(w.im:ℂ)*I)) := by

  intro w J G ell s Y
    hw hx hUp hLow

  let φ :=
    c18LiteralPhi
      S.a S.b S.u S.h S.R lam e χ

  let V := physicalMellinPotential e

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  -- C18 on the supplied stationary root.
  have hLiteral :
      φ w = J+c18Period lam :=
    hData.literal

  have hRe : (φ w).re = J.re := by
    rw [hLiteral,Complex.add_re,
      c18_period_real,add_zero]

  -- C42: reflection with the exact period.
  have hRef :
      φ (conj w) =
        conj (φ w)+c18Period lam :=
    c42_literal_phase_reflection
      χ hu S.b_pos hw hx

  have hV :
      V (conj w) = conj (V w) :=
    c13_potential_conj e hx

  -- Both scalar gauges use the SAME phase.
  have hScalar (v : ℂ) :
      s v =
        Complex.exp
          (-(q:ℂ)/2*(φ v+V v)) := by

    unfold s tempoPhaseScalar

    congr 1

    change
      -(q:ℂ)*(G v-ell/2) =
        -(q:ℂ)/2*
          ((2*G v-V v-ell)+V v)

    ring

  have hPair :
      (φ w+V w)+
        (φ (conj w)+V (conj w)) =

      2*((J.re+(V w).re:ℝ):ℂ)+
        c18Period lam := by

    rw [hRef,hV]

    apply Complex.ext <;>
      simp [Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,hRe] <;>
      ring

  have hpC :
      (q:ℂ)*(lam:ℂ) =
        ((n+1:ℕ):ℂ) := by
    exact_mod_cast hRank

  have hExpArg :
      -(q:ℂ)/2*
        (2*((J.re+(V w).re:ℝ):ℂ)+
          c18Period lam) =

      ((-(q:ℝ)*(J.re+(V w).re):ℝ):ℂ)+

        ((n+1:ℕ):ℂ)*
          (-((Real.pi:ℂ)*I)) := by

    unfold c18Period

    push_cast at hpC ⊢

    linear_combination
      (-((Real.pi:ℂ)*I))*hpC

  -- The FULL period disappears in the density,
  -- but the HALF period gives (-1)^p here.
  have hProduct :
      s w*s (conj w) =

        (-1:ℂ)^(n+1) *

        ((Real.exp
          (-(q:ℝ)*(J.re+(V w).re)):ℝ):ℂ) := by

    rw [hScalar w,hScalar (conj w),
      ← Complex.exp_add,← mul_add,
      hPair,hExpArg,Complex.exp_add,
      Complex.exp_nat_mul,
      Complex.exp_neg_pi_mul_I,
      ← Complex.ofReal_exp]

    ring

  -- Exact denominator of the mixed entry.
  have hDen :
      conj w-w =
        -(2:ℂ)*(w.im:ℂ)*I := by

    apply Complex.ext <;>
      simp [Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im] <;>
      ring

  have hwne : w ≠ conj w := by

    intro H

    have Him := congrArg Complex.im H

    simp only [Complex.conj_im] at Him

    linarith only [Him,hw,S.b_pos]

  -- Actual CD identity, with the original
  -- moment matrix and the original gauge.
  calc
    cdColumnKernel U w (conj w) =
        cdColumnKernel Y w (conj w) :=
      cd_columnKernel_congr hUp hLow

    _ = s w*s (conj w)*
          cdKernel ℓ (n+1) w (conj w) :=

      cd_gauge_kernel_eq
        ℓ n h0 h1
        (cdTempoLeftGauge ((q:ℂ)*ell/2))
        (cd_tempo_leftGauge_det
          ((q:ℂ)*ell/2))
        s w (conj w)
        (fun H => False.elim (hwne H))

    _ = _ := by

      rw [hProduct,
        cd_kernel_tempo_offdiag
          ℓ n h0 h1 hwne,
        hDen]

end
end Nuttall.DeficitII
