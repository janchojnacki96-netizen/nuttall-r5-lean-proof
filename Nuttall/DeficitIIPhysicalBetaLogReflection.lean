import Nuttall.DeficitIIPhysicalBetaMargin
import Nuttall.DeficitIIPhysicalActionStability
import Nuttall.DeficitIPhysicalExteriorRootReflection
import Nuttall.DeficitIOuterReflection
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.OuterReflection
open scoped ComplexConjugate Topology

noncomputable section

/-- Literal logarithmic lift of the exterior
quarter root, normalized at infinity. -/
def d62ExteriorLog (a b : ℝ) (w : ℂ) : ℂ :=
  Complex.log (cutRatio a b w)/4

/-- Exact reflection of the logarithmic lift.

Both exponentials are identified with the
actual curved quarter root, not merely
with some fourth root of cutRatio. -/
theorem d62_exterior_log_pair
    {a b : ℝ}
    {χ : ℝ → ℝ}
    {w : ℂ}
    (hb : 0 < b)
    (hw : b < w.im) :

    Complex.exp (d62ExteriorLog a b w) =
      curvedGamma a b χ w ∧

    Complex.exp
      (d62ExteriorLog a b (conj w)) =
        curvedGamma a b χ (conj w) ∧

    d62ExteriorLog a b (conj w) =
      -conj (d62ExteriorLog a b w) := by

  have hwJ : w ∉ oldSlit a b :=
    fun hs => (not_lt_of_ge hw.le) hs.2.2

  have hwU : w ∉ betweenCuts a b χ :=
    fun hs => (not_lt_of_ge hw.le) hs.1.2

  have hLow : (conj w).im < -b := by
    rw [Complex.conj_im]
    linarith only [hw]

  have hvJ : conj w ∉ oldSlit a b :=
    fun hs => (not_lt_of_ge hLow.le) hs.2.1

  have hvU : conj w ∉ betweenCuts a b χ :=
    fun hs => (not_lt_of_ge hLow.le) hs.1.1

  refine ⟨?_,?_,?_⟩

  · -- Actual upper exterior branch.
    exact
      (gamma_outside_cuts hb hwJ hwU).symm

  · -- Actual lower exterior branch.
    exact
      (gamma_outside_cuts hb hvJ hvU).symm

  · -- Exact logarithmic reflection,
    -- without an unspecified period.
    unfold d62ExteriorLog

    rw [cutRatio_exterior_reflection,
      principalLog_inv_conj]

    simp only [
      map_div₀,
      Complex.conj_ofNat,
      neg_div]

/-- Supply C10's hReflection on precisely the
D60 filter and the same stationary pair as D61.

The strict upper height is retained from D33.
The logarithms are the literal exterior lifts. -/
theorem d62_physical_beta_log_reflection
    (t₀ : ℝ)
    (center : ℕ → Fin 5 → ℝ)
    (W : ℕ → ℝ)

    (z v g h :
      D60WindowPoint t₀ center → ℂ)

    (hActual :

      ∀ᶠ i in d60WindowFilter t₀ center,

        ∃ (S : TempoA16Saddle i.e
              ((tempoCandidateRank W
                (tempoA16U W)
                i.q i.j.val : ℝ)/(i.q:ℝ)))
          (χ : ℝ → ℝ)
          (ζ : ℂ),

          A52StationaryData S χ ζ
            (2*Real.log 2) ∧

          z i = c18W S.a S.b ζ ∧

          v i = conj (z i) ∧

          S.b < (z i).im ∧

          g i =
            d62ExteriorLog S.a S.b (z i) ∧

          h i =
            d62ExteriorLog S.a S.b (v i)) :

    ∀ᶠ i in d60WindowFilter t₀ center,

      h i = -conj (g i)+

        (0:ℤ) • (2*(Real.pi:ℂ)*I) := by

  filter_upwards [hActual] with i hi

  obtain ⟨S,χ,ζ,hData,hz,hv,
    hHeight,hg,hh⟩ := hi

  have hPair :=
    d62_exterior_log_pair
      (a:=S.a)
      (χ:=χ)
      S.b_pos hHeight

  rw [hh,hv,hg,
    zero_zsmul,add_zero]

  exact hPair.2.2

end
end Nuttall.DeficitII
