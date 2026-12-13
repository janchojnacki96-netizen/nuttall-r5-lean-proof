import Nuttall.DeficitIISaddleTransitionDensity

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology Filter ENNReal

noncomputable section

def c19Gap (B V : ℝ) : ℝ :=
  4*B/(3*(Real.sqrt V+B)^2)

def c19RemoteBand
    (q : ℕ)
    (e b V B r₀ ystar : ℝ) : Set ℝ :=
  (Ioc b (b+e^2*V) ∩
    {y : ℝ |
      r₀ ≤ |(y-b)/e^2-B^2|}) ∩
    (c14Window q ystar ∪
      c14Window q (-ystar))ᶜ

theorem c19_remoteBand_measurable
    (q : ℕ)
    (e b V B r₀ ystar : ℝ) :
    MeasurableSet
      (c19RemoteBand q e b V B r₀ ystar) := by

  have hc :
      Continuous
        (fun y : ℝ =>
          |(y-b)/e^2-B^2|) := by
    fun_prop

  have hm :
      MeasurableSet
        {y : ℝ |
          r₀ ≤ |(y-b)/e^2-B^2|} :=
    (isClosed_le continuous_const hc).measurableSet

  unfold c19RemoteBand

  exact
    (measurableSet_Ioc.inter hm).inter
      (measurableSet_Icc.union
        measurableSet_Icc).compl

/-- Integration of a constant majorant on
a genuine bounded part of the parameter line.

No integrability on the two infinite wings
or on the whole contour is assumed. -/
theorem c19_bounded_piece_integral
    (ν : ℝ → ℂ)
    (U : Set ℝ)
    (l r A : ℝ)
    (hlr : l ≤ r)
    (hA : 0 ≤ A)
    (hU : MeasurableSet U)
    (hsub : U ⊆ Ioc l r)
    (hMeas :
      AEStronglyMeasurable ν
        (volume.restrict U))
    (hpoint : ∀ y ∈ U, ‖ν y‖ ≤ A) :

    IntegrableOn ν U volume ∧
      c8AbsMass volume ν U ≤
        A*(r-l) := by

  have hfinT :
      (volume : Measure ℝ) (Ioc l r) ≠ ∞ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top

  have hfinU :
      (volume : Measure ℝ) U ≠ ∞ :=
    ne_top_of_le_ne_top hfinT
      (measure_mono hsub)

  have hI :
      Integrable (fun _ : ℝ => A)
        (volume.restrict U) :=
    integrableOn_const hfinU

  have hae :
      ∀ᵐ y ∂volume.restrict U,
        ‖ν y‖ ≤ A :=
    (ae_restrict_iff' hU).2
      (Filter.Eventually.of_forall hpoint)

  have hν :
      Integrable ν (volume.restrict U) :=
    hI.mono' hMeas hae

  have hsize :
      (volume : Measure ℝ).real U ≤ r-l := by

    calc
      _ ≤
        (volume : Measure ℝ).real (Ioc l r) :=
        measureReal_mono hsub hfinT
      _ = _ :=
        Real.volume_real_Ioc_of_le hlr

  refine ⟨hν,?_⟩

  unfold c8AbsMass

  calc
    _ ≤ ∫ y in U, A :=
      integral_mono_ae hν.norm hI hae

    _ = (volume : Measure ℝ).real U*A := by
      rw [setIntegral_const,smul_eq_mul]

    _ ≤ (r-l)*A :=
      mul_le_mul_of_nonneg_right hsize hA

    _ = _ := by ring

/-- First literal remote-mass estimate.

The profile hypothesis is supplied by C19a.
The amplitude hypothesis is only the C13b
prefactor cap on a bounded vertical region.

No hypotheses on the infinite wings. -/
theorem c19_transition_remote_mass
    (q : ℕ)
    (e b x V B r₀ ystar M Eprof : ℝ)
    (χ : ℝ → ℝ)
    (G : ℂ → ℂ)
    (ell : ℂ)

    (hq : 0 < q)
    (he : 0 < e)
    (hb : 0 ≤ b)
    (hV : 0 ≤ V)
    (hB : 0 < B)
    (hr₀ : 0 < r₀)
    (hM : 0 ≤ M)
    (hlo : χ (-b)+e^6 ≤ x)
    (hhi : χ b+e^6 ≤ x)

    (hsmall :
      Eprof ≤ c19Gap B V*r₀^2/2) :

    let φ := c14Phase e G ell
    let ν := c14GlobalDensity q e b x χ G ell
    let U := c19RemoteBand
      q e b V B r₀ ystar

    AEStronglyMeasurable ν
      (volume.restrict U) →

    (∀ y ∈ Ioc b (b+e^2*V),

      (c13Action e φ (cartPoint x y)).re ≤

        e^4 *
          (tempoLimitingProfile B
            ((y-b)/e^2) + Eprof)) →

    (∀ y ∈ Ioc b (b+e^2*V),
      ‖c12Normalizer‖ *
        ‖c13Amplitude q e
          (cartPoint x y) 0‖ ≤ M) →

    IntegrableOn ν U volume ∧

    c8AbsMass volume ν U ≤

      M*V*e^2 *
        Real.exp
          (-(c19Gap B V*r₀^2/2) *
            (q : ℝ)*e^4) := by

  intro φ ν U hMeas hProfile hAmp

  let k := c19Gap B V*r₀^2/2

  have hk : 0 < k := by
    unfold k c19Gap
    positivity

  have hg : 0 < c19Gap B V := by
    unfold c19Gap
    positivity

  have hqR : 0 < (q : ℝ) := by
    exact_mod_cast hq

  have hU :
      MeasurableSet U :=
    c19_remoteBand_measurable
      q e b V B r₀ ystar

  have hsub :
      U ⊆ Ioc b (b+e^2*V) :=
    fun y hy => hy.1.1

  have hpoint (y : ℝ) (hy : y ∈ U) :
      ‖ν y‖ ≤
        M*Real.exp
          (-k*(q : ℝ)*e^4) := by

    let v := (y-b)/e^2

    have hyI := hsub hy

    have hv : 0 ≤ v := by
      exact div_nonneg (sub_nonneg.mpr hyI.1.le) (sq_nonneg e)

    have hvV : v ≤ V := by
      apply (div_le_iff₀
        (pow_pos he 2)).mpr
      linarith only [hyI.2]

    have hdist : r₀ ≤ |v-B^2| :=
      hy.1.2

    have hdist2 :
        r₀^2 ≤ (v-B^2)^2 := by

      have H :=
        pow_le_pow_left₀
          hr₀.le hdist 2

      simpa only [sq_abs] using H

    have hlim :=
      tempoLimitingProfile_gap
        hB hv hvV

    have hlim' :
        tempoLimitingProfile B v ≤
          -c19Gap B V*(v-B^2)^2 := by
      exact hlim

    have hgap :
        tempoLimitingProfile B v +
          Eprof ≤ -k := by

      have H :=
        mul_le_mul_of_nonneg_left
          hdist2 hg.le

      unfold k

      linarith only [
        hlim',H,hsmall]

    have hphase :
        (c13Action e φ
          (cartPoint x y)).re ≤
            -(k*e^4) := by

      calc
        _ ≤ e^4*
          (tempoLimitingProfile B v +
            Eprof) :=
          hProfile y hyI
        _ ≤ e^4*(-k) :=
          mul_le_mul_of_nonneg_left
            hgap (by positivity)
        _ = _ := by ring

    have hexp :
        Real.exp ((q : ℝ)*
          (c13Action e φ
            (cartPoint x y)).re) ≤
          Real.exp (-k*(q : ℝ)*e^4) := by

      apply Real.exp_le_exp.mpr

      have H :=
        mul_le_mul_of_nonneg_left
          hphase hqR.le

      linarith only [H]

    rw [c19_density_vertical_norm
      q e b x y χ G ell
      hb hlo hhi hyI.1]

    exact mul_le_mul
      (hAmp y hyI) hexp
      (Real.exp_pos _).le hM

  obtain ⟨hI,hMass⟩ :=
    c19_bounded_piece_integral
      ν U b (b+e^2*V)
      (M*Real.exp (-k*(q : ℝ)*e^4))
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg e) hV))
      (mul_nonneg hM (Real.exp_pos _).le)
      hU hsub hMeas hpoint

  refine ⟨hI,hMass.trans_eq ?_⟩

  unfold k

  ring

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.c19_literal_profile_upper
#print axioms Nuttall.DeficitII.c19_action_period_exp
#print axioms Nuttall.DeficitII.c19_density_vertical_norm
#print axioms Nuttall.DeficitII.c19_remoteBand_measurable
#print axioms Nuttall.DeficitII.c19_bounded_piece_integral
#print axioms Nuttall.DeficitII.c19_transition_remote_mass
