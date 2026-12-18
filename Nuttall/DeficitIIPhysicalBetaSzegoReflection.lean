import Nuttall.DeficitIIPhysicalBetaGap
import Nuttall.DeficitIOuterReflection
import Nuttall.DeficitIISzegoExact
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.SzegoRegularizedTrace
open scoped ComplexConjugate Topology

noncomputable section

/-- The literal limiting Szego factor of
Tempo (19a), with the original curved cut. -/
def d63Szego
    (a b : ℝ)
    (χ : ℝ → ℝ)
    (w : ℂ) : ℂ :=

  szegoFunction a b χ (deriv χ)
    (fun s => (7/4:ℂ)*Complex.log s) w

/-- The actual weight logarithm respects
reflection on the same physical cut.

Only the central point can lie on the real
axis. Its positive coordinate fixes the
principal-log branch. -/
private theorem d63_weight_reflection
    (χ : ℝ → ℝ)
    (hmid : 0 < χ 0)
    (y : ℝ) :

    (7/4:ℂ)*
      Complex.log (conj (cartPoint (χ y) y)) =

    conj ((7/4:ℂ)*
      Complex.log (cartPoint (χ y) y)) := by

  have harg :
      (cartPoint (χ y) y).arg ≠ Real.pi := by

    intro H

    obtain ⟨hre,him⟩ :=
      Complex.arg_eq_pi_iff.mp H

    rw [cartPoint_re] at hre
    rw [cartPoint_im] at him

    subst y

    exact (not_le_of_gt hmid) hre.le

  rw [Complex.log_conj _ harg]

  simp only [
    map_mul,map_div₀,
    Complex.conj_ofNat]

/-- Reflection of the actual Szego integral.

No reflection of D is assumed. The graph
derivative's oddness is derived from the
evenness of the same graph. -/
theorem d63_szego_pair
    {a b : ℝ}
    (χ : ℝ → ℝ)
    {w : ℂ}
    (hb : 0 < b)
    (hw : b < w.im)
    (hmid : 0 < χ 0)

    (hEven : ∀ y ∈ Icc (-b) b,
      χ (-y) = χ y)

    (hpos : ∀ y ∈ Ioo (-b) b,
      a < χ y)

    (hder : ∀ y ∈ Ioo (-b) b,
      HasDerivAt χ (deriv χ y) y) :

    d63Szego a b χ (conj w) =
      conj (d63Szego a b χ w) ∧

    d63Szego a b χ w ≠ 0 ∧

    d63Szego a b χ (conj w) ≠ 0 := by

  have hodd :
      ∀ y ∈ Ioo (-b) b,

        deriv χ (-y) = -(deriv χ y) :=

    fun y hy =>
      derivative_odd_of_even_height
        hEven hder hy

  have hA : w ≠ cartPoint a b := by

    intro H

    have J := congrArg Complex.im H

    rw [cartPoint_im] at J

    linarith only [J,hw]

  have hB : w ≠ cartPoint a (-b) := by

    intro H

    have J := congrArg Complex.im H

    rw [cartPoint_im] at J

    linarith only [J,hw,hb]

  have hExponent :=
    szegoExponent_conj
      (χ':=deriv χ)
      (g:=fun s => (7/4:ℂ)*Complex.log s)
      hb hEven hpos hodd
      (fun y _ =>
        d63_weight_reflection χ hmid y)
      hA hB

  constructor

  · unfold d63Szego szegoFunction

    rw [hExponent,Complex.exp_conj]

  · constructor <;>
      unfold d63Szego szegoFunction <;>
      exact Complex.exp_ne_zero _

/-- Supply C10's literal D-reflection on the
exact D60 physical window filter.

The saddle, rank, cut and evaluation points
are retained from the existing physical data. -/
theorem d63_physical_beta_szego_reflection
    (t₀ : ℝ)
    (center : ℕ → Fin 5 → ℝ)
    (W : ℕ → ℝ)

    (z v D Dm :
      D60WindowPoint t₀ center → ℂ)

    (hActual :

      ∀ᶠ i in d60WindowFilter t₀ center,

        ∃ (S : TempoA16Saddle
              i.e (d61RankParameter W i))
          (χ : ℝ → ℝ)
          (ζ : ℂ),

          A52StationaryData S χ ζ
            (2*Real.log 2) ∧

          z i = c18W S.a S.b ζ ∧

          v i = conj (z i) ∧

          S.b < (z i).im ∧

          0 < χ 0 ∧

          (∀ y ∈ Icc (-S.b) S.b,
            χ (-y) = χ y) ∧

          (∀ y ∈ Ioo (-S.b) S.b,
            S.a < χ y) ∧

          (∀ y ∈ Ioo (-S.b) S.b,
            HasDerivAt χ (deriv χ y) y) ∧

          D i =
            d63Szego S.a S.b χ (z i) ∧

          Dm i =
            d63Szego S.a S.b χ (v i)) :

    ∀ᶠ i in d60WindowFilter t₀ center,

      Dm i = conj (D i) ∧

      D i ≠ 0 ∧ Dm i ≠ 0 := by

  filter_upwards [hActual] with i hi

  obtain ⟨S,χ,ζ,hData,hz,hv,
    hHeight,hmid,hEven,hpos,hder,
    hD,hDm⟩ := hi

  obtain ⟨hReflection,hNZ,hNZm⟩ :=
    d63_szego_pair
      (a:=S.a)
      χ S.b_pos hHeight
      hmid hEven hpos hder

  rw [hD,hDm,hv]

  exact ⟨hReflection,hNZ,hNZm⟩

end
end Nuttall.DeficitII
