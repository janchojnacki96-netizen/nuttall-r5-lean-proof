import Nuttall.DeficitIILiteralGaussianApplication
import Nuttall.DeficitIILiteralFullFredholm
import Nuttall.DeficitIISaddleMassReplacement
import Nuttall.DeficitIITwoSaddleReduction
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic

namespace Nuttall.DeficitII

open MeasureTheory Set Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped Topology Filter

noncomputable section

/-! C14: exact transport from the global Fredholm
density to the two literal C13 saddle masses. -/

def c14Phase (ε : ℝ) (G : ℂ → ℂ)
    (ell : ℂ) (w : ℂ) : ℂ :=
  2 * G w - physicalMellinPotential ε w - ell

def c14GlobalDensity
    (q : ℕ) (ε b xstar : ℝ)
    (χ : ℝ → ℝ)
    (G : ℂ → ℂ) (ell : ℂ) : ℝ → ℂ :=
  tempoContourDensity
    (correctionPoint b xstar ε χ)
    (fun y =>
      ((deriv (correctionX b xstar ε χ) y
        : ℝ) : ℂ) + Complex.I)
    (tempoFredholmWeight q
      (4 * (q : ℝ) * ε) ε G ell)

def c14Window (q : ℕ) (s : ℝ) : Set ℝ :=
  Icc
    (s - c13Width (q : ℝ))
    (s + c13Width (q : ℝ))

/-- The global Fredholm weight and the literal
C13 weight differ only by factor ordering. -/
theorem c14_weight_eq
    (q : ℕ) (ε : ℝ)
    (G : ℂ → ℂ) (ell w : ℂ) :
    tempoFredholmWeight q
        (4 * (q : ℝ) * ε) ε G ell w =
      c13RHWeight q ε (c14Phase ε G ell) w := by
  unfold tempoFredholmWeight c13RHWeight c14Phase
  ring

/-- On either strict exterior part, the real
coordinate is locally constant. -/
theorem c14_exterior_deriv_zero
    {b xstar ε y : ℝ}
    {χ : ℝ → ℝ}
    (hb : 0 ≤ b)
    (hlo : χ (-b) + ε^6 ≤ xstar)
    (hhi : χ b + ε^6 ≤ xstar)
    (hy : b < |y|) :
    deriv (correctionX b xstar ε χ) y = 0 := by

  have hN :
      {v : ℝ | b < |v|} ∈ 𝓝 y :=
    (isOpen_lt continuous_const
      continuous_abs).mem_nhds hy

  have he :
      Filter.EventuallyEq (𝓝 y) (correctionX b xstar ε χ) (fun _ : ℝ => xstar) := by
    filter_upwards [hN] with v hv
    change b < |v| at hv
    rw [correctionX_eq_tempo hb hlo hhi,
      if_neg (not_le_of_gt hv)]

  exact he.deriv_eq.trans
    (deriv_const y xstar)

/-- Both windows are disjoint under the same
strict vertical clearance. -/
theorem c14_windows_disjoint
    (q : ℕ) (b ystar : ℝ)
    (hb : 0 ≤ b)
    (hgap : b + c13Width (q : ℝ) < ystar) :
    Disjoint
      (c14Window q ystar)
      (c14Window q (-ystar)) := by

  apply Set.disjoint_left.mpr
  intro y hy hn

  change
    ystar - c13Width (q : ℝ) ≤ y ∧
      y ≤ ystar + c13Width (q : ℝ) at hy

  change
    -ystar - c13Width (q : ℝ) ≤ y ∧
      y ≤ -ystar + c13Width (q : ℝ) at hn

  linarith only [hy.1, hn.2, hb, hgap]

/-- Translation of the actual normalized density.
The lower window also has upward tangent I. -/
theorem c14_density_translate
    (q : ℕ) (ε b xstar s : ℝ)
    (χ : ℝ → ℝ)
    (G : ℂ → ℂ) (ell : ℂ)
    (hb : 0 ≤ b)
    (hlo : χ (-b) + ε^6 ≤ xstar)
    (hhi : χ b + ε^6 ≤ xstar)
    (hgap : b + c13Width (q : ℝ) < |s|)
    (u : ℝ)
    (hu : u ∈ c12Window (c13Width (q : ℝ))) :
    c14GlobalDensity q ε b xstar χ G ell
        (s + u) =
      c13Density q ε (c14Phase ε G ell)
        (cartPoint xstar s) u := by

  have hu' : |u| ≤ c13Width (q : ℝ) :=
    abs_le.mpr hu

  have htri := abs_add_le (s + u) (-u)

  rw [show (s + u) + -u = s by ring,
    abs_neg] at htri

  have hy : b < |s + u| := by
    linarith only [hgap, hu', htri]

  have hpoint :
      correctionPoint b xstar ε χ (s + u) =
        c13Vertical (cartPoint xstar s) u := by
    rw [correctionPoint_eq_vertical_outside
      hb hlo hhi hy]
    unfold cartPoint c13Vertical
    push_cast
    ring

  have ht :=
    c14_exterior_deriv_zero hb hlo hhi hy

  simp only [c14GlobalDensity, c13Density,
    tempoContourDensity, ht,
    Complex.ofReal_zero, zero_add,
    hpoint, c14_weight_eq]

/-- Translation y = s + u preserves the
restricted Lebesgue measures exactly. -/
theorem c14_translate_measure
    (q : ℕ) (s : ℝ) :
    MeasurePreserving
      (fun u : ℝ => s + u)
      (volume.restrict
        (c12Window (c13Width (q : ℝ))))
      (volume.restrict (c14Window q s)) := by

  have hp :=
    (measurePreserving_add_left
      (volume : Measure ℝ) s).restrict_preimage
        (s := c14Window q s)
        measurableSet_Icc

  have hpre :
      (fun u : ℝ => s + u) ⁻¹'
        c14Window q s =
      c12Window (c13Width (q : ℝ)) := by

    ext u

    change
      (s - c13Width (q : ℝ) ≤ s + u ∧
        s + u ≤ s + c13Width (q : ℝ)) ↔
      (-c13Width (q : ℝ) ≤ u ∧
        u ≤ c13Width (q : ℝ))

    constructor
    · intro h
      exact ⟨by linarith only [h.1],
        by linarith only [h.2]⟩
    · intro h
      exact ⟨by linarith only [h.1],
        by linarith only [h.2]⟩

  rw [hpre] at hp
  exact hp

/-- Exact mass identity and transport of the
integrability required by C13d.

No Gaussian estimate is assumed. -/
theorem c14_window_receipt
    (q : ℕ) (ε b xstar s : ℝ)
    (χ : ℝ → ℝ)
    (G : ℂ → ℂ) (ell : ℂ)
    (hb : 0 ≤ b)
    (hlo : χ (-b) + ε^6 ≤ xstar)
    (hhi : χ b + ε^6 ≤ xstar)
    (hgap : b + c13Width (q : ℝ) < |s|) :
    let ν := c14GlobalDensity q ε b xstar χ G ell
    let φ := c14Phase ε G ell
    let z := cartPoint xstar s

    c8Mass volume ν (c14Window q s) =
      c13Mass q ε φ z ∧

    (Integrable ν →
      IntegrableOn (c13Density q ε φ z)
        (c12Window (c13Width (q : ℝ)))
        volume) := by

  intro ν φ z

  have hp := c14_translate_measure q s

  have hemb :
      MeasurableEmbedding
        (fun u : ℝ => s + u) :=
    (MeasurableEquiv.addLeft s).measurableEmbedding

  have he :
      Set.EqOn
        (fun u : ℝ => ν (s + u))
        (c13Density q ε φ z)
        (c12Window (c13Width (q : ℝ))) := by
    intro u hu
    exact c14_density_translate
      q ε b xstar s χ G ell
      hb hlo hhi hgap u hu

  constructor

  · unfold c8Mass c13Mass

    calc
      (∫ y in c14Window q s, ν y) =
          ∫ u in c12Window (c13Width (q : ℝ)),
            ν (s + u) :=
        (hp.integral_comp hemb ν).symm

      _ = _ :=
        setIntegral_congr_fun
          measurableSet_Icc he

  · intro hν

    have hN :
        Integrable ν
          (volume.restrict (c14Window q s)) :=
      hν.integrableOn

    have hJ :
        IntegrableOn
          (fun u : ℝ => ν (s + u))
          (c12Window (c13Width (q : ℝ)))
          volume :=
      (hp.integrable_comp_emb hemb).mpr hN

    exact hJ.congr_fun he measurableSet_Icc

/-- The same receipt applies to both literal
saddles on one common correction contour. -/
theorem c14_two_windows
    (q : ℕ) (ε b xstar ystar : ℝ)
    (χ : ℝ → ℝ)
    (G : ℂ → ℂ) (ell : ℂ)
    (hb : 0 ≤ b)
    (hlo : χ (-b) + ε^6 ≤ xstar)
    (hhi : χ b + ε^6 ≤ xstar)
    (hgap : b + c13Width (q : ℝ) < ystar) :

    ∀ s : ℝ, s = ystar ∨ s = -ystar →

      let ν :=
        c14GlobalDensity q ε b xstar χ G ell
      let φ := c14Phase ε G ell
      let z := cartPoint xstar s

      c8Mass volume ν (c14Window q s) =
        c13Mass q ε φ z ∧

      (Integrable ν →
        IntegrableOn (c13Density q ε φ z)
          (c12Window (c13Width (q : ℝ)))
          volume) := by

  intro s hs

  have hW : 0 ≤ c13Width (q : ℝ) :=
    sq_nonneg (c13Scale (q : ℝ))

  have hy : 0 ≤ ystar := by
    linarith only [hb, hW, hgap]

  have hsabs : |s| = ystar := by
    rcases hs with rfl | rfl
    · exact abs_of_nonneg hy
    · rw [abs_neg, abs_of_nonneg hy]

  exact c14_window_receipt
    q ε b xstar s χ G ell
    hb hlo hhi
    (by rw [hsabs]; exact hgap)

/-! Names for the existing C13d Gaussian
model and its explicit absolute error.
No new estimates are introduced here. -/

def c14GaussMass
    (q : ℕ) (ε : ℝ)
    (φ : ℂ → ℂ) (z κ : ℂ) : ℂ :=
  z ^ (7 / 4 : ℂ) *
    Complex.exp ((q : ℂ) * c13Action ε φ z) /
      c12Half
        (4 * (Real.pi : ℂ) * (q : ℂ) * κ)

def c14GaussBudget
    (q : ℕ) (ε : ℝ)
    (φ : ℂ → ℂ) (z κ : ℂ)
    (aerr rerr : ℝ) : ℝ :=

  let β := (q : ℂ) * κ / 2
  let W := c13Width (q : ℝ)
  let amp :=
    Complex.exp ((q : ℂ) * c13Action ε φ z)
  let f0 := z ^ (7 / 4 : ℂ)

  ‖c12Normalizer‖ * ‖amp‖ *
    (c12LocalError f0 aerr rerr *
      Real.sqrt (Real.pi / β.re) +
     ‖f0‖ *
      Real.exp (-β.re * W^2 / 2) *
      Real.sqrt (Real.pi / (β.re / 2)))

/-- Apply the audited C13d estimate to the actual
global windows and then the audited C9 mass
replacement theorem.

The full Fredholm expansion is not repeated. -/
theorem c14_replace_masses
    (q : ℕ) (ε b xstar ystar : ℝ)
    (χ : ℝ → ℝ)
    (G : ℂ → ℂ) (ell : ℂ)
    (hq : 0 < q)
    (hb : 0 ≤ b)
    (hlo : χ (-b) + ε^6 ≤ xstar)
    (hhi : χ b + ε^6 ≤ xstar)
    (hgap : b + c13Width (q : ℝ) < ystar)
    (Q : ℂ)
    (K : ℝ → ℝ → ℂ)
    (κ : ℝ → ℂ)
    (aerr rerr : ℝ → ℝ)
    (E C B η : ℝ)
    (hC : 0 ≤ C)
    (hB : 0 ≤ B)
    (hη : 0 ≤ η)
    (hkplus : ‖K ystar ystar‖ ≤ C)
    (hkminus : ‖K (-ystar) (-ystar)‖ ≤ C)
    (hD : ‖c7PairDet K ystar (-ystar)‖ ≤ B) :

    let φ := c14Phase ε G ell
    let ν :=
      c14GlobalDensity q ε b xstar χ G ell
    let z := cartPoint xstar
    let m := fun s : ℝ =>
      c14GaussMass q ε φ (z s) (κ s)

    Integrable ν →

    -- Only the actual analytic inputs of C13d.
    (∀ s : ℝ, s = ystar ∨ s = -ystar →
      0 < ((q : ℂ) * κ s / 2).re ∧
      0 ≤ aerr s ∧
      0 ≤ rerr s ∧
      rerr s ≤ 1 ∧

      (∀ u ∈ c12Window (c13Width (q : ℝ)),
        ‖c13Amplitude q ε (z s) u -
          (z s) ^ (7 / 4 : ℂ)‖ ≤ aerr s) ∧

      (∀ u ∈ c12Window (c13Width (q : ℝ)),
        ‖c13Remainder q ε φ (z s)
          ((q : ℂ) * κ s / 2) u‖ ≤ rerr s) ∧

      c14GaussBudget q ε φ (z s) (κ s)
        (aerr s) (rerr s) ≤ η) →

    -- Existing C9 estimate with exact masses.
    ‖Q - c9MassModel
      (c8Mass volume ν (c14Window q ystar))
      (c8Mass volume ν (c14Window q (-ystar)))
      (K ystar ystar)
      (K (-ystar) (-ystar))
      (c7PairDet K ystar (-ystar))‖ ≤ E →

    ‖Q - c9MassModel
      (m ystar) (m (-ystar))
      (K ystar ystar)
      (K (-ystar) (-ystar))
      (c7PairDet K ystar (-ystar))‖ ≤

      E + 2 * C * η +
        B * η *
          (2 * (∫ y : ℝ, ‖ν y‖) + η) := by

  intro φ ν z m hν hlocal hQ

  let W : ℝ := ∫ y : ℝ, ‖ν y‖

  let Aplus :=
    c8Mass volume ν (c14Window q ystar)

  let Aminus :=
    c8Mass volume ν (c14Window q (-ystar))

  have hreceipts :=
    c14_two_windows q ε b xstar ystar
      χ G ell hb hlo hhi hgap

  have hmass
      (s : ℝ)
      (hs : s = ystar ∨ s = -ystar) :
      ‖c8Mass volume ν (c14Window q s) -
        m s‖ ≤ η := by

    obtain ⟨hκ, ha, hr, hr1,
      hAmp, hTaylor, hbudget⟩ :=
      hlocal s hs

    have hrec := hreceipts s hs

    have hI :
        IntegrableOn
          (c13Density q ε φ (z s))
          (c12Window (c13Width (q : ℝ)))
          volume :=
      hrec.2 hν

    have H :=
      c13_literal_mass_gaussian
        q ε φ (z s) (κ s)
        hq hκ
        (aerr s) (rerr s)
        ha hr hr1 hAmp hTaylor hI

    have hmodel :
        ‖c13Mass q ε φ (z s) - m s‖ ≤
          c14GaussBudget q ε φ
            (z s) (κ s) (aerr s) (rerr s) := by
      simpa only [m, c14GaussMass,
        c14GaussBudget] using H

    change
      ‖c8Mass volume
        (c14GlobalDensity q ε b xstar χ G ell)
        (c14Window q s) - m s‖ ≤ η

    rw [hrec.1]

    exact hmodel.trans hbudget

  have hAplus : ‖Aplus‖ ≤ W :=
    c9_mass_norm_le volume ν hν
      (c14Window q ystar)

  have hAminus : ‖Aminus‖ ≤ W :=
    c9_mass_norm_le volume ν hν
      (c14Window q (-ystar))

  exact c9_replace_masses
    Q Aplus Aminus (m ystar) (m (-ystar))
    (K ystar ystar)
    (K (-ystar) (-ystar))
    (c7PairDet K ystar (-ystar))
    E C B W η
    hC hB hη
    hAplus hAminus
    hkplus hkminus hD
    (hmass ystar (Or.inl rfl))
    (hmass (-ystar) (Or.inr rfl))
    hQ

end

end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.c14_weight_eq
#print axioms Nuttall.DeficitII.c14_exterior_deriv_zero
#print axioms Nuttall.DeficitII.c14_windows_disjoint
#print axioms Nuttall.DeficitII.c14_density_translate
#print axioms Nuttall.DeficitII.c14_translate_measure
#print axioms Nuttall.DeficitII.c14_window_receipt
#print axioms Nuttall.DeficitII.c14_two_windows
#print axioms Nuttall.DeficitII.c14_replace_masses
