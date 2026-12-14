import Nuttall.DeficitIISameCutBetaSzego
import Nuttall.DeficitIIPhysicalBetaLogReflection
import Nuttall.DeficitIIReferenceToCentral
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI.CurvedQuarterRoot
open scoped ComplexConjugate

noncomputable section

/-- Literal C55 factors and their exact
mixed C10 model entry on one supplied cut. -/
def D71C55Receipt
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (f : ℝ → ℝ)
    (ζ : ℂ) : Prop :=

  let w := c18W S.a S.b ζ
  let v := conj w

  let g := d62ExteriorLog S.a S.b w
  let h := d62ExteriorLog S.a S.b v

  let D := d63Szego S.a S.b f w
  let Dm := d63Szego S.a S.b f v

  let g₀ := fun s : ℂ =>
    (7/4:ℂ)*Complex.log s

  Dm = conj D ∧

  D ≠ 0 ∧ Dm ≠ 0 ∧

  cdColumnDet
    (c55OuterColumn S.a S.b f g₀ w)
    (c55OuterColumn S.a S.b f g₀ v) /
      (v-w) =

    c10Off w v g h D Dm

/-- D69 + D62 + exact C55 algebra.

No new cut or saddle is selected. -/
theorem d71_c55_of_regular_cut
    {e lam δ m X J d U B r s N : ℝ}
    {α : ℂ}

    (S : TempoA16Saddle e lam)
    (f : ℝ → ℝ)
    (ζ : ℂ)

    (H : D68CutTail true S.b f
      (A44PhysicalCutData
        S f δ m X J d U))

    (hDisk :
      A59D33WindowData
        S f ζ B r s N α)

    (hδ : 0 < δ)
    (hm : 0 < m)
    (ha : |S.a| ≤ δ/2) :

    D71C55Receipt S f ζ := by

  unfold D71C55Receipt

  let w := c18W S.a S.b ζ
  let v := conj w

  let g := d62ExteriorLog S.a S.b w
  let h := d62ExteriorLog S.a S.b v

  let D := d63Szego S.a S.b f w
  let Dm := d63Szego S.a S.b f v

  let g₀ := fun s : ℂ =>
    (7/4:ℂ)*Complex.log s

  -- I. Strict physical localization:
  -- the original D32/D33 receipt.
  have hw : S.b < w.im :=
    hDisk.above

  -- II. Exact reflection of the C55 factors.
  -- Both fields refer to precisely f.
  have hRegular :
      D69CutRegularity S.b f :=
    ⟨H.2.1,H.2.2⟩

  have hSzego :=
    d69_szego_of_a44_same_cut
      S f ζ H.1 hRegular
      hδ hm ha hw

  have hReflection :
      Dm = conj D ∧
        D ≠ 0 ∧ Dm ≠ 0 :=
    hSzego

  -- III. Transport the literal numerator
  -- to the exact mixed C10 kernel.
  have hLog :=
    d62_exterior_log_pair
      (a:=S.a) (χ:=f)
      S.b_pos hw

  have hg :
      Complex.exp g =
        curvedGamma S.a S.b f w :=
    hLog.1

  have hh :
      Complex.exp h =
        curvedGamma S.a S.b f v :=
    hLog.2.1

  have hSinh :
      Complex.sinh (h-g) =

        (Complex.exp h/Complex.exp g -
          Complex.exp g/Complex.exp h)/2 := by

    unfold Complex.sinh

    rw [Complex.exp_sub,
      show -(h-g) = g-h by ring,
      Complex.exp_sub]

  refine ⟨hReflection.1,
    hReflection.2.1,
    hReflection.2.2,?_⟩

  change
    cdColumnDet
      (c55OuterColumn S.a S.b f g₀ w)
      (c55OuterColumn S.a S.b f g₀ v) /
        (v-w) =
      c10Off w v g h D Dm

  rw [c55_literal_outer_det]

  change
    ((I/2)*
      (curvedGamma S.a S.b f v /
        curvedGamma S.a S.b f w -
       curvedGamma S.a S.b f w /
        curvedGamma S.a S.b f v) /
      (D*Dm))/(v-w) =
      c10Off w v g h D Dm

  rw [← hg,← hh,c10Off,hSinh]

  simp only [div_eq_mul_inv,mul_inv_rev]

  ring

/-- Both actual adjacent ranks at the SAME
comparison epsilon and with the SAME constants.

Each cut keeps its own supplied stationary
root and its own exact regularity receipt. -/
theorem d71_same_pair_c55
    {e δ m X J d U B r s N : ℝ}
    {α : ℂ}

    (q p : ℕ)

    (S : TempoA16Saddle e
      ((p:ℝ)/(q:ℝ)))

    (T : TempoA16Saddle e
      (((p-1:ℕ):ℝ)/(q:ℝ)))

    (fS fT : ℝ → ℝ)
    (ζS ζT : ℂ)

    (hFS : D68CutTail true S.b fS
      (A44PhysicalCutData
        S fS δ m X J d U))

    (hFT : D68CutTail true T.b fT
      (A44PhysicalCutData
        T fT δ m X J d U))

    (hDiskS :
      A59D33WindowData
        S fS ζS B r s N α)

    (hDiskT :
      A59D33WindowData
        T fT ζT B r s N α)

    (hδ : 0 < δ)
    (hm : 0 < m)

    (haS : |S.a| ≤ δ/2)
    (haT : |T.a| ≤ δ/2) :

    D71C55Receipt S fS ζS ∧
    D71C55Receipt T fT ζT := by

  exact ⟨
    d71_c55_of_regular_cut
      S fS ζS hFS hDiskS
      hδ hm haS,

    d71_c55_of_regular_cut
      T fT ζT hFT hDiskT
      hδ hm haT⟩

end
end Nuttall.DeficitII
