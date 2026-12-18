import Nuttall.DeficitIINearRingGeometry
import Nuttall.DeficitIILiteralDensityReflection
import Nuttall.DeficitIPhysicalExteriorGReflection
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.OuterWeight
open scoped ComplexConjugate Topology

noncomputable section

/-- Exact calibrated phase reflection.

The literal phase itself has a period.
It is not simply conjugate symmetric. -/
theorem c42_literal_phase_reflection
    {a b u h R lam e : ℝ}
    (χ : ℝ → ℝ)
    {w : ℂ}
    (hu : 0 < u)
    (hb : 0 < b)
    (hw : b < w.im)
    (hx : 0 < w.re) :

    let φ :=
      c18LiteralPhi a b u h R lam e χ

    φ (conj w) =
      conj (φ w)+c18Period lam := by

  intro φ

  let G :=
    c18LiteralG a b u h R lam e χ

  let ell :=
    calibratedMellinLevel a u h R lam e

  -- Existing actual-sheet reflection.
  have hG :
      G (conj w) = conj (G w) :=
    physicalExteriorG_height_reflection
      hu hb hw

  have hV :=
    c13_potential_conj e hx

  have hEll :
      conj ell-ell = c18Period lam := by

    unfold ell calibratedMellinLevel c18Period

    simp only [
      map_sub,map_mul,
      Complex.conj_ofReal,
      Complex.conj_I]

    ring

  change
    2*G (conj w)-
      physicalMellinPotential e (conj w)-ell =
    conj (2*G w-
      physicalMellinPotential e w-ell)+
      c18Period lam

  simp only [
    hG,hV,map_sub,map_mul,
    Complex.conj_ofNat]

  linear_combination hEll

/-- The full literal Fredholm weight is
conjugate symmetric after the INTEGER period
has been removed from its exponential. -/
theorem c42_literal_weight_reflection
    {a b u h R lam e d : ℝ}
    (q p : ℕ)
    (χ : ℝ → ℝ)
    {w : ℂ}

    (hu : 0 < u)
    (hb : 0 < b)
    (hd : 0 < d)
    (hw : b < w.im)
    (hx : 0 < w.re)
    (hp : (q:ℝ)*lam = (p:ℝ)) :

    let G :=
      c18LiteralG a b u h R lam e χ

    let ell :=
      calibratedMellinLevel a u h R lam e

    tempoFredholmWeight q d e G ell (conj w) =
      conj (tempoFredholmWeight q d e G ell w) := by

  intro G ell

  let φ :=
    c18LiteralPhi a b u h R lam e χ

  have hφ :
      φ (conj w) =
        conj (φ w)+c18Period lam :=
    c42_literal_phase_reflection
      χ hu hb hw hx

  have hExp :
      Complex.exp ((q:ℂ)*φ (conj w)) =
        conj (Complex.exp ((q:ℂ)*φ w)) := by

    rw [hφ,c18_period_exp q p lam _ hp,
      ← Complex.exp_conj]

    simp

  change
    firstModePrefactor d (conj w) *
      dirichletTail d (conj w) *
      Complex.exp ((q:ℂ)*φ (conj w)) =
    conj
      (firstModePrefactor d w *
        dirichletTail d w *
        Complex.exp ((q:ℂ)*φ w))

  simp only [
    c13_prefactor_conj hd hx,
    c13_tail_conj,hExp,map_mul]

/-- Reflection of the actual C14 density.

Both vertical tangents are +I.
The denominator 2*pi*I is retained exactly
once. No reflection of the interior cut
is assumed. -/
theorem c42_literal_density_reflection
    {a b u h R lam e xstar : ℝ}
    (q p : ℕ)
    (χ : ℝ → ℝ)

    (hq : 0 < q)
    (he : 0 < e)
    (hu : 0 < u)
    (hb : 0 < b)
    (hx : 0 < xstar)

    (hlo : χ (-b)+e^6 ≤ xstar)
    (hhi : χ b+e^6 ≤ xstar)
    (hp : (q:ℝ)*lam = (p:ℝ)) :

    let ν :=
      c14GlobalDensity q e b xstar χ
        (c18LiteralG a b u h R lam e χ)
        (calibratedMellinLevel a u h R lam e)

    ∀ y : ℝ, b < y →
      ν (-y) = conj (ν y) := by

  intro ν y hy

  let d : ℝ := 4*(q:ℝ)*e

  let G :=
    c18LiteralG a b u h R lam e χ

  let ell :=
    calibratedMellinLevel a u h R lam e

  let F :=
    tempoFredholmWeight q d e G ell

  have hd : 0 < d := by
    unfold d
    positivity

  -- Evaluate the actual density on either
  -- vertical, including its normalization.
  have hVertical
      (v : ℝ) (hv : b < |v|) :

      ν v =
        F (cartPoint xstar v) /
          (2*(Real.pi:ℂ)) := by

    have hpt :=
      correctionPoint_eq_vertical_outside
        hb.le hlo hhi hv

    have hτ :=
      c14_exterior_deriv_zero
        hb.le hlo hhi hv

    change
      (((deriv (correctionX
        b xstar e χ) v:ℝ):ℂ)+I) *
        F (correctionPoint b xstar e χ v) /
          tempoContourDen = _

    rw [hpt,hτ]

    simp only [
      Complex.ofReal_zero,zero_add,
      tempoContourDen]

    have hπ : (Real.pi:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr
        Real.pi_pos.ne'

    field_simp [hπ,Complex.I_ne_zero] <;> ring

  have hyAbs : b < |y| :=
    hy.trans_le (le_abs_self y)

  have hnegAbs : b < |-y| := by
    rwa [abs_neg]

  have hpoint :
      cartPoint xstar (-y) =
        conj (cartPoint xstar y) := by
    apply Complex.ext <;> simp

  have hF :
      F (conj (cartPoint xstar y)) =
        conj (F (cartPoint xstar y)) :=
    c42_literal_weight_reflection
      q p χ hu hb hd
      (by simpa using hy)
      (by simpa using hx)
      hp

  rw [hVertical (-y) hnegAbs,
      hVertical y hyAbs,
      hpoint,hF]

  simp [map_div₀,map_mul,map_ofNat]

/-- The exact reflected near ring.

Negation reverses Ioc into Ico and exchanges
the two closed saddle windows. -/
def c42LowerNearBand
    (q : ℕ)
    (e b V B r₀ ystar : ℝ) : Set ℝ :=
  (fun y : ℝ => -y) ⁻¹'
    c39UpperNearBand q e b V B r₀ ystar

theorem c42_window_neg_mem
    (q : ℕ) (s y : ℝ) :

    -y ∈ c14Window q s ↔
      y ∈ c14Window q (-s) := by

  change
    (s-c13Width (q:ℝ) ≤ -y ∧
      -y ≤ s+c13Width (q:ℝ)) ↔
    (-s-c13Width (q:ℝ) ≤ y ∧
      y ≤ -s+c13Width (q:ℝ))

  constructor <;> rintro ⟨H₁,H₂⟩ <;>
    constructor <;> linarith

/-- Explicit lower-domain description.
In particular, the endpoint conventions
are not silently changed. -/
theorem c42_lower_band_eq
    (q : ℕ)
    (e b V B r₀ ystar : ℝ) :

    c42LowerNearBand q e b V B r₀ ystar =

      (Ico (-(b+e^2*V)) (-b) ∩
        {y : ℝ |
          |(-y-b)/e^2-B^2| < r₀}) ∩

      (c14Window q ystar ∪
        c14Window q (-ystar))ᶜ := by

  ext y

  have h :
      -y ∈ Ioc b (b+e^2*V) ↔
        y ∈ Ico (-(b+e^2*V)) (-b) := by

    constructor

    · intro H
      exact ⟨by linarith [H.2],
        by linarith [H.1]⟩

    · intro H
      exact ⟨by linarith [H.2],
        by linarith [H.1]⟩

  simp only [
    c42LowerNearBand,c39UpperNearBand,
    mem_preimage,mem_inter_iff,
    mem_setOf_eq,mem_compl_iff,
    mem_union,h,c42_window_neg_mem,
    neg_neg,or_comm]

/-- Exact reflection of the literal upper
ring mass into the literal lower ring.

Lower integrability is a conclusion,
not an additional measurability premise. -/
theorem c42_lower_ring_mass_reflection
    {a b u h R lam e xstar : ℝ}
    (q p : ℕ)
    (χ : ℝ → ℝ)
    (V B r₀ ystar : ℝ)

    (hq : 0 < q)
    (he : 0 < e)
    (hu : 0 < u)
    (hb : 0 < b)
    (hx : 0 < xstar)

    (hlo : χ (-b)+e^6 ≤ xstar)
    (hhi : χ b+e^6 ≤ xstar)
    (hp : (q:ℝ)*lam = (p:ℝ)) :

    let ν :=
      c14GlobalDensity q e b xstar χ
        (c18LiteralG a b u h R lam e χ)
        (calibratedMellinLevel a u h R lam e)

    let U :=
      c39UpperNearBand q e b V B r₀ ystar

    let L :=
      c42LowerNearBand q e b V B r₀ ystar

    IntegrableOn ν U volume →

    IntegrableOn ν L volume ∧

    c8AbsMass volume ν L =
      c8AbsMass volume ν U := by

  intro ν U L hI

  have hU : MeasurableSet U := by

    unfold U c39UpperNearBand c14Window

    have hc :
        Continuous
          (fun y : ℝ =>
            |(y-b)/e^2-B^2|) := by
      fun_prop

    exact
      (measurableSet_Ioc.inter
        (isOpen_lt hc continuous_const
          ).measurableSet).inter
      (measurableSet_Icc.union
        measurableSet_Icc).compl

  have hL : MeasurableSet L :=
    hU.preimage measurable_neg

  have hneg :
      MeasurePreserving
        (fun y : ℝ => -y)
        volume volume :=
    Measure.measurePreserving_neg
      (volume : Measure ℝ)

  have hPres :
      MeasurePreserving
        (fun y : ℝ => -y)
        (volume.restrict L)
        (volume.restrict U) :=
    hneg.restrict_preimage hU

  have hRef :
      ∀ y ∈ U, ν (-y) = conj (ν y) := by

    intro y hy

    exact c42_literal_density_reflection
      q p χ hq he hu hb hx
      hlo hhi hp y hy.1.1.1

  have hRefL :
      ∀ y ∈ L, ν y = conj (ν (-y)) := by

    intro y hy

    have H := hRef (-y) hy

    simpa only [neg_neg] using H

  have hMap :
      Integrable (fun y : ℝ => ν (-y))
        (volume.restrict L) :=
    hPres.integrable_comp_of_integrable hI

  have hConjI :
      Integrable
        (fun y : ℝ => conj (ν (-y)))
        (volume.restrict L) :=
    (Complex.conjLIE.integrable_comp_iff).2 hMap

  have hEq :
      (fun y : ℝ => conj (ν (-y))) =ᵐ[volume.restrict L] ν := by

    apply (ae_restrict_iff' hL).2

    exact Eventually.of_forall
      (fun y hy => (hRefL y hy).symm)

  refine ⟨hConjI.congr hEq,?_⟩

  unfold c8AbsMass

  calc
    _ = ∫ y in L, ‖ν (-y)‖ := by

      apply setIntegral_congr_fun hL

      intro y hy

      change ‖ν y‖ = ‖ν (-y)‖
      rw [hRefL y hy,Complex.norm_conj]

    _ = ∫ y in U, ‖ν y‖ :=
      hneg.setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun y => ‖ν y‖) U

end
end Nuttall.DeficitII
