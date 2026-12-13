import Nuttall.DeficitIILowerRingReflection
import Nuttall.DeficitIIFarLiteralMass
import Nuttall.DeficitIIIntermediateLiteralMass
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open scoped ComplexConjugate Topology

noncomputable section

def c43Remainder (q : ℕ) (ystar : ℝ) : Set ℝ :=
  (c14Window q ystar ∪
    c14Window q (-ystar))ᶜ

def c43LowerRemoteBand
    (q : ℕ)
    (e b V B r₀ ystar : ℝ) : Set ℝ :=
  (fun y : ℝ => -y) ⁻¹'
    c19RemoteBand q e b V B r₀ ystar

/-- Reflection exchanges the two windows
and preserves their exact complement. -/
theorem c43_remainder_neg_mem
    (q : ℕ) (ystar y : ℝ) :

    -y ∈ c43Remainder q ystar ↔
      y ∈ c43Remainder q ystar := by

  simp only [
    c43Remainder,mem_compl_iff,mem_union,
    c42_window_neg_mem,neg_neg,or_comm]

/-- Explicit lower C19 region, with the
correct reversed endpoint convention. -/
theorem c43_lower_remote_eq
    (q : ℕ)
    (e b V B r₀ ystar : ℝ) :

    c43LowerRemoteBand q e b V B r₀ ystar =

      (Ico (-(b+e^2*V)) (-b) ∩
        {y : ℝ |
          r₀ ≤ |(-y-b)/e^2-B^2|}) ∩

      c43Remainder q ystar := by

  ext y

  have H :
      -y ∈ Ioc b (b+e^2*V) ↔
        y ∈ Ico (-(b+e^2*V)) (-b) := by

    constructor

    · intro h
      exact ⟨by linarith [h.2],
        by linarith [h.1]⟩

    · intro h
      exact ⟨by linarith [h.2],
        by linarith [h.1]⟩

  simp only [
    c43LowerRemoteBand,c19RemoteBand,
    c43Remainder,mem_preimage,
    mem_inter_iff,mem_setOf_eq,
    mem_compl_iff,mem_union,H,
    c42_window_neg_mem,neg_neg,or_comm]

/-- Exact coverage of the original remainder.

The three nontransition pieces are clipped
by the TRUE window complement. No saddle
location estimate is needed for this identity. -/
theorem c43_exact_partition
    (q : ℕ)
    (e b V B r₀ ystar : ℝ)
    (hb : 0 ≤ b) :

    let E := c43Remainder q ystar

    let P :=
      c19RemoteBand q e b V B r₀ ystar ∪
        c39UpperNearBand q e b V B r₀ ystar

    let L :=
      c43LowerRemoteBand q e b V B r₀ ystar ∪
        c42LowerNearBand q e b V B r₀ ystar

    E =
      (Icc (-b) b ∩ E) ∪
        ((P ∪ L) ∪
          ((c38IntermediateSet b e V ∩ E) ∪
            (c37FarSet b ∩ E))) := by

  intro E P L

  have hP :
      Ioc b (b+e^2*V) ∩ E = P :=
    c39_upper_transition_partition
      q e b V B r₀ ystar

  have hReflect (y : ℝ) :
      y ∈ L ↔ -y ∈ P := by
    rfl

  ext y

  change y ∈ E ↔
    (y ∈ Icc (-b) b ∧ y ∈ E) ∨
      ((y ∈ P ∨ y ∈ L) ∨
        ((y ∈ c38IntermediateSet b e V ∧
          y ∈ E) ∨
          (y ∈ c37FarSet b ∧ y ∈ E)))

  constructor

  · intro hy

    by_cases hmid : |y| ≤ b

    · exact Or.inl ⟨abs_le.mp hmid,hy⟩

    · have houtside : b < |y| :=
        lt_of_not_ge hmid

      by_cases htrans : |y|-b ≤ e^2*V

      · by_cases hy0 : 0 ≤ y

        -- Actual upper transition band.
        · have hY : y ∈ Ioc b (b+e^2*V) := by
            rw [abs_of_nonneg hy0]
              at houtside htrans

            exact ⟨houtside,by linarith⟩

          have hYP : y ∈ P := by
            rw [← hP]
            exact ⟨hY,hy⟩

          exact Or.inr
            (Or.inl (Or.inl hYP))

        -- Actual reflected transition band.
        · have hY : -y ∈ Ioc b (b+e^2*V) := by

            rw [abs_of_nonpos
              (le_of_not_ge hy0)]
              at houtside htrans

            exact ⟨houtside,by linarith⟩

          have hEneg : -y ∈ E :=
            (c43_remainder_neg_mem
              q ystar y).2 hy

          have hYP : -y ∈ P := by
            rw [← hP]
            exact ⟨hY,hEneg⟩

          exact Or.inr
            (Or.inl
              (Or.inr ((hReflect y).2 hYP)))

      · by_cases hfar : 1 ≤ |y|-b

        · have hF : y ∈ c37FarSet b := by
            change b+1 ≤ |y|
            linarith only [hfar]

          exact Or.inr
            (Or.inr (Or.inr ⟨hF,hy⟩))

        · have hI :
              y ∈ c38IntermediateSet b e V := by

            change V*e^2 ≤ |y|-b ∧
              |y|-b ≤ 1

            constructor

            · simpa only [mul_comm] using
                (le_of_lt (lt_of_not_ge htrans))

            · exact le_of_not_ge hfar

          exact Or.inr
            (Or.inr (Or.inl ⟨hI,hy⟩))

  · intro hy

    rcases hy with hmid | ((hup | hlo) | (hi | hf))

    · exact hmid.2

    · rw [← hP] at hup
      exact hup.2

    · have H := (hReflect y).1 hlo
      rw [← hP] at H

      exact (c43_remainder_neg_mem
        q ystar y).1 H.2

    · exact hi.2

    · exact hf.2

/-- Both TRUE saddle windows lie strictly
between the central and intermediate pieces. -/
theorem c43_window_abs_room
    (q : ℕ)
    (e b V ystar : ℝ)
    (hb : 0 ≤ b)

    (hlo : b+c13Width (q:ℝ) < ystar)
    (hhi :
      ystar+c13Width (q:ℝ) < b+e^2*V) :

    ∀ y ∈ c14Window q ystar ∪
      c14Window q (-ystar),

      b < |y| ∧ |y| < b+e^2*V := by

  have hUpper (y : ℝ)
      (hy : y ∈ c14Window q ystar) :
      b < |y| ∧ |y| < b+e^2*V := by

    change
      ystar-c13Width (q:ℝ) ≤ y ∧
        y ≤ ystar+c13Width (q:ℝ)
      at hy

    have hy0 : 0 ≤ y := by
      linarith only [hb,hlo,hy.1]

    rw [abs_of_nonneg hy0]

    exact ⟨by linarith only [hlo,hy.1],
      hy.2.trans_lt hhi⟩

  intro y hy

  rcases hy with H | H

  · exact hUpper y H

  · have H' : -y ∈ c14Window q ystar :=
      (c42_window_neg_mem q ystar y).2 H

    simpa only [abs_neg] using
      hUpper (-y) H'

/-- Exact coverage using the original,
unclipped mass domains. -/
theorem c43_full_partition
    (q : ℕ)
    (e b V B r₀ ystar : ℝ)
    (hb : 0 ≤ b)

    (hlo : b+c13Width (q:ℝ) < ystar)
    (hhi :
      ystar+c13Width (q:ℝ) < b+e^2*V)

    (hVsmall : e^2*V ≤ 1) :

    c43Remainder q ystar =

      Icc (-b) b ∪

        (((c19RemoteBand q e b V B r₀ ystar ∪
            c39UpperNearBand q e b V B r₀ ystar) ∪

          (c43LowerRemoteBand q e b V B r₀ ystar ∪
            c42LowerNearBand q e b V B r₀ ystar)) ∪

          (c38IntermediateSet b e V ∪
            c37FarSet b)) := by

  let E := c43Remainder q ystar

  have hRoom :=
    c43_window_abs_room
      q e b V ystar hb hlo hhi

  have hMid : Icc (-b) b ⊆ E := by

    intro y hy

    change y ∉ c14Window q ystar ∪
      c14Window q (-ystar)

    intro H

    exact (not_lt_of_ge (abs_le.mpr hy))
      (hRoom y H).1

  have hInt : c38IntermediateSet b e V ⊆ E := by

    intro y hy

    change V*e^2 ≤ |y|-b ∧
      |y|-b ≤ 1 at hy

    change y ∉ c14Window q ystar ∪
      c14Window q (-ystar)

    intro H

    have J := (hRoom y H).2

    nlinarith only [hy.1,J]

  have hFar : c37FarSet b ⊆ E := by

    intro y hy

    change b+1 ≤ |y| at hy

    change y ∉ c14Window q ystar ∪
      c14Window q (-ystar)

    intro H

    have J := (hRoom y H).2

    linarith only [hy,J,hVsmall]

  have H := c43_exact_partition q e b V B r₀ ystar hb
  dsimp only at H
  change Icc (-b) b ⊆ c43Remainder q ystar at hMid
  change c38IntermediateSet b e V ⊆ c43Remainder q ystar at hInt
  change c37FarSet b ⊆ c43Remainder q ystar at hFar
  rw [inter_eq_left.mpr hMid, inter_eq_left.mpr hInt, inter_eq_left.mpr hFar] at H
  exact H

/-- Transfer an integrable piece through
reflection of the parameter and conjugation
of the value. No global integrability. -/
theorem c43_reflect_abs_mass
    (ν : ℝ → ℂ)
    (U : Set ℝ)
    (hU : MeasurableSet U)

    (hRef : ∀ y ∈ U,
      ν (-y) = conj (ν y))

    (hI : IntegrableOn ν U volume) :

    let L := (fun y : ℝ => -y) ⁻¹' U

    IntegrableOn ν L volume ∧

    c8AbsMass volume ν L =
      c8AbsMass volume ν U := by

  intro L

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

  have hRefL :
      ∀ y ∈ L, ν y = conj (ν (-y)) := by

    intro y hy

    simpa only [neg_neg] using
      hRef (-y) hy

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
      (fun y : ℝ => conj (ν (-y))) =
        ᵐ[volume.restrict L] ν :=
    (ae_restrict_iff' hL).2
      (Eventually.of_forall
        (fun y hy => (hRefL y hy).symm))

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

/-- Apply the reflection adapter to the
actual C19 density and exact remote band. -/
theorem c43_literal_remote_reflection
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
      c19RemoteBand q e b V B r₀ ystar

    let L :=
      c43LowerRemoteBand q e b V B r₀ ystar

    IntegrableOn ν U volume →

    IntegrableOn ν L volume ∧

    c8AbsMass volume ν L =
      c8AbsMass volume ν U := by

  intro ν U L hI

  exact c43_reflect_abs_mass
    ν U
    (c19_remoteBand_measurable
      q e b V B r₀ ystar)
    (fun y hy =>
      c42_literal_density_reflection
        q p χ hq he hu hb hx
        hlo hhi hp y hy.1.1.1)
    hI

end
end Nuttall.DeficitII






