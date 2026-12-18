import Nuttall.DeficitIIFiveRankPhysicalDomain
import Nuttall.DeficitIIPhysicalBetaSzegoReflection
import Nuttall.DeficitIILiteralOuterNumerator
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.SzegoRegularizedTrace
open scoped ComplexConjugate

noncomputable section

/-- Regularity receipts indexed by the EXACT
cut, not an independently chosen graph. -/
structure D69CutRegularity
    (b : ℝ)
    (f : ℝ → ℝ) : Prop where

  even :
    ∀ y ∈ Icc (-b) b,
      f (-y) = f y

  derivative :
    ∀ y ∈ Ioo (-b) b,
      HasDerivAt f (deriv f y) y

/-- D63 on the same cut used by A44 and C55.

The two Szego factors are definitionally
the limiting factors of C55, with χ := f. -/
theorem d69_szego_of_a44_same_cut
    {e lam δ m X J d U : ℝ}
    (S : TempoA16Saddle e lam)
    (f : ℝ → ℝ)
    (ζ : ℂ)

    (H : A44PhysicalCutData
      S f δ m X J d U)

    (hRegular : D69CutRegularity S.b f)

    (hδ : 0 < δ)
    (hm : 0 < m)
    (ha : |S.a| ≤ δ/2)

    (hw : S.b < (c18W S.a S.b ζ).im) :

    let w := c18W S.a S.b ζ

    let D :=
      szegoFunction S.a S.b f (deriv f)
        (fun s => (7/4:ℂ)*Complex.log s) w

    let Dm :=
      szegoFunction S.a S.b f (deriv f)
        (fun s => (7/4:ℂ)*Complex.log s)
        (conj w)

    Dm = conj D ∧
    D ≠ 0 ∧ Dm ≠ 0 := by

  intro w D Dm

  -- A44: the midpoint belongs to the SAME cut.
  have hZeroMem : (0:ℝ) ∈ Icc (-S.b) S.b :=
    ⟨by linarith only [S.b_pos],
     S.b_pos.le⟩

  have hPoint :
      cartPoint (f 0) 0 ∈ curvedCut S.b f := by

    change
      (cartPoint (f 0) 0).im ∈
        Icc (-S.b) S.b ∧
      (cartPoint (f 0) 0).re =
        f (cartPoint (f 0) 0).im

    rw [cartPoint_re,cartPoint_im]

    exact ⟨hZeroMem,rfl⟩

  -- Actual physical clearance excludes zero.
  have hAbs : δ ≤ |f 0| := by

    have Hclear :=
      (H.geometry.pointwise _ hPoint).2.1

    simpa [cartPoint,Complex.norm_real,
      Real.norm_eq_abs] using Hclear

  have hLower : S.a ≤ f 0 :=
    (H.level_depth 0 hZeroMem).1.1

  have hmid : 0 < f 0 := by

    by_contra! h

    rw [abs_of_nonpos h] at hAbs

    have haLower := (abs_le.mp ha).1

    linarith only [
      hAbs,hLower,haLower,hδ]

  -- Strict interior depth from A43/A44.
  have hpos :
      ∀ y ∈ Ioo (-S.b) S.b,
        S.a < f y := by

    intro y hy

    have hDepth :=
      (H.level_depth y
        (Ioo_subset_Icc_self hy)).2.2

    have habs : |y| < S.b :=
      abs_lt.mpr hy

    have hPositive :
        0 < m*(S.b-|y|) :=
      mul_pos hm (sub_pos.mpr habs)

    linarith only [hDepth,hPositive]

  -- D63, with the exact original cut f.
  have hReflection :=
    d63_szego_pair
      (a:=S.a)
      f S.b_pos hw
      hmid hRegular.even
      hpos hRegular.derivative

  -- These are EXACTLY C55's limiting factors.
  exact hReflection

end
end Nuttall.DeficitII
