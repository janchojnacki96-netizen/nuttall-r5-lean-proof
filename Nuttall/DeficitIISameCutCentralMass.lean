import Nuttall.DeficitIICentralMassReceipt
import Nuttall.DeficitIICentralDensityMeasurable
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation

noncomputable section

set_option autoImplicit false

/-- Literal central density on the original
    A44 cut and its actual correction contour. -/
def a51CentralDensity
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (f : ℝ → ℝ)
    (w : ℂ) : ℝ → ℂ :=

  c14GlobalDensity q e S.b w.re f
    (c18LiteralG
      S.a S.b S.u S.h S.R lam e f)
    (calibratedMellinLevel
      S.a S.u S.h S.R lam e)

def a51CentralMass
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (f : ℝ → ℝ)
    (w : ℂ) : ℝ :=

  c8AbsMass volume
    (a51CentralDensity S q f w)
    (Icc (-S.b) S.b)

def a51CentralAction
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (f : ℝ → ℝ)
    (w : ℂ) : ℂ :=

  c13Action e
    (c18LiteralPhi
      S.a S.b S.u S.h S.R lam e f) w

def a51CentralConstant (D J : ℝ) : ℝ :=
  let L := D+6*J+7

  6*((J+1)*
    (‖c12Normalizer‖*
      (36*(L+4)^(7/4:ℝ))))

/-- All conclusions refer to the SAME
    literal central density.

    Only the relative mass requires the
    additional lower amplitude receipt. -/
structure A51CentralMassData
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (f : ℝ → ℝ)
    (w P : ℂ)
    (c D J Cp : ℝ) : Prop where

  integrable :
    IntegrableOn
      (a51CentralDensity S q f w)
      (Icc (-S.b) S.b) volume

  raw :
    a51CentralMass S q f w ≤

      a51CentralConstant D J *
        Real.exp
          (-(c*Real.log 2)*(q:ℝ)*e^4)

  scaled :
    a51CentralMass S q f w ≤

      a51CentralConstant D J *
        Real.exp
          (-(c*Real.log 2)/c13Scale (q:ℝ))

  normalized :

    ∀ A₀ : ℝ,

      -A₀ ≤ tempoLogAmplitude
        (q:ℝ) e
        (a51CentralAction S f w)
        (Complex.log P) →

      a51CentralMass S q f w /
        Real.exp
          ((q:ℝ)*(a51CentralAction S f w).re)
        ≤

        (a51CentralConstant D J *
          Real.exp (A₀+Cp)) *

        Real.exp
          (-(c*Real.log 2)/c13Scale (q:ℝ))

/-- Integrate the actual A50 decay.

    The stationary point w is supplied.
    The original graph f is unchanged.

    In contrast to C32, phase decay is
    consumed directly, not re-derived. -/
theorem a51_central_mass_from_decay
    {e lam A c D m η δ K Cp : ℝ}

    (S : TempoA16Saddle e lam)
    (q : ℕ)
    (f : ℝ → ℝ)
    (w P : ℂ)
    (J : NNReal)

    (G : C27ScalarGuards
      A c D (J:ℝ) m η δ K e)

    (hq : 0 < q)
    (hc : 0 < c)
    (hD : 0 ≤ D)
    (hm : 0 < m)
    (hη : 0 < η)

    (hδ : 0 < δ)
    (hδu : δ ≤ 1/2)
    (hδdepth : 2*δ ≤ m*η)

    (ha : |S.a| ≤ A*e^3)

    (hGraph :
      C28GraphData S f (J:ℝ) m)

    (hRoom :
      C28SaddleRoom S w.re c D)

    (hDecay :
      c28CentralDecay
        S f w.re (c*Real.log 2))

    (hlarge :
      32 ≤ 4*(q:ℝ)*c*e^4)

    (hscale3 : 1 ≤ (q:ℝ)*e^3)

    (hse : c13Scale (q:ℝ) ≤ e)

    (hP : P ≠ 0)
    (hPlog : Real.log ‖P‖ ≤ Cp) :

    A51CentralMassData
      S q f w P c D (J:ℝ) Cp := by

  let L := D+6*(J:ℝ)+7
  let k := c*Real.log 2

  let C₀ :=
    ((J:ℝ)+1)*
      (‖c12Normalizer‖*
        (36*(L+4)^(7/4:ℝ)))

  have hJ : 0 ≤ (J:ℝ) :=
    NNReal.coe_nonneg J

  have hL : 0 ≤ L := by
    unfold L
    positivity

  have hk : 0 < k :=
    mul_pos hc
      (Real.log_pos (by norm_num))

  have hC₀ : 0 ≤ C₀ := by
    unfold C₀
    positivity

  have hCmid :
      0 ≤ a51CentralConstant D (J:ℝ) := by

    change 0 ≤ 6*C₀

    exact mul_nonneg
      (by norm_num) hC₀

  obtain ⟨hbudget,_⟩ :=
    c27_actual_saddle_guards S G ha

  -- Reuse the literal C26 geometric cap.

  have hCaps :=
    c26_combined_caps
      S f w.re D (J:ℝ) m η δ
      G.eps_pos G.eps_le_one hbudget
      hD hJ hm hη
      hδ hδu hδdepth G.central
      hRoom.shift G.collars
      hGraph.ends hGraph.side
      hGraph.lip hGraph.depth

  have hEndCap :
      ∀ y ∈ Icc (-S.b) S.b,

        ‖correctionPoint S.b w.re e f y -
          cartPoint S.a S.b‖ ≤ L := by

    intro y hy

    obtain ⟨hright,_,_⟩ :=
      c23_middle_geometry
        S.a S.b w.re e D m y f
        G.eps_pos hm
        (hGraph.side y hy)
        hRoom.shift
        (hGraph.depth y hy) hy

    exact
      (hCaps y hy
        (correctionX S.b w.re e f y)
        ⟨hright.le,le_rfl⟩).2.1

  -- C30: measurability on the actual
  -- correction contour, from cubic room.

  have hstrip :
      1 < 4*(q:ℝ)*e*w.re := by

    have H :=
      mul_le_mul_of_nonneg_left
        hRoom.lower
        (mul_nonneg
          (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
            (Nat.cast_nonneg q)) G.eps_pos.le)

    nlinarith only [H,hlarge]

  have hMeas :=
    c30_central_density_measurable
      S q f w.re J
      hq G.eps_pos hstrip
      hGraph.side hGraph.lip

  -- C29: integrate EXACTLY the A50 decay.

  obtain ⟨hI,hRaw,_⟩ :=
    c29_central_literal_mass
      S q f w.re w.im c k L J
      hq G.eps_pos G.eps_le_one
      hc hk hL hbudget hRoom.lower
      hlarge hGraph.lip hEndCap
      hDecay hMeas

  obtain ⟨_,_,_,_,hb3,_⟩ :=
    a19_saddle_box
      S G.eps_le_one hbudget

  have hMass :
      a51CentralMass S q f w ≤

        a51CentralConstant D (J:ℝ) *
          Real.exp (-k*(q:ℝ)*e^4) := by

    refine hRaw.trans ?_

    apply mul_le_mul_of_nonneg_right
      _ (Real.exp_pos _).le

    change (2*S.b)*C₀ ≤ 6*C₀

    exact mul_le_mul_of_nonneg_right
      (by linarith only [hb3]) hC₀

  -- Transfer the absolute mass to C31's
  -- common q^(-1/5) scale.

  have hs : 0 < c13Scale (q:ℝ) :=
    c13_scale_pos
      (by exact_mod_cast hq)

  have hscale4 :
      1/c13Scale (q:ℝ) ≤ (q:ℝ)*e^4 := by

    calc
      _ = (q:ℝ)*(c13Scale (q:ℝ))^4 :=
        (c15_scale_four hq).symm

      _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hs.le hse 4)
          (by positivity)

  have hExp :
      Real.exp (-k*(q:ℝ)*e^4) ≤
        Real.exp (-k/c13Scale (q:ℝ)) := by

    apply Real.exp_le_exp.mpr

    have H :=
      mul_le_mul_of_nonneg_left
        hscale4 hk.le

    calc
      _ = -(k*((q:ℝ)*e^4)) := by ring
      _ ≤ -(k*(1/c13Scale (q:ℝ))) :=
        neg_le_neg H
      _ = _ := by ring

  have hScaled :
      a51CentralMass S q f w ≤

        a51CentralConstant D (J:ℝ) *
          Real.exp (-k/c13Scale (q:ℝ)) :=

    hMass.trans
      (mul_le_mul_of_nonneg_left
        hExp hCmid)

  refine ⟨hI,hMass,hScaled,?_⟩

  -- C31: exact saddle normalization.
  -- This is the ONLY remaining amplitude
  -- input of the relative mass estimate.

  intro A₀ hAmp

  exact
    (c31_normalized_middle_budget
      q e k
      (a51CentralConstant D (J:ℝ))
      A₀ Cp
      (a51CentralMass S q f w)
      (a51CentralAction S f w) P
      hq G.eps_pos hk hCmid hP
      hscale3 hse hAmp hPlog
      hMass).2

end
end Nuttall.DeficitII
