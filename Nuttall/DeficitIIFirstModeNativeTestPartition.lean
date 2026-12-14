import Nuttall.DeficitIIFirstModeFullForcing
import Nuttall.DeficitIIFirstModeLowerParallelTestBudget
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory
open Nuttall.DeficitI
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 1000000

/-- The eight disjoint classes of the actual
    native stopped-contour index. -/
inductive C74Family where
  | circle
  | ray
  | upperShort
  | lowerShort
  | upperParallel
  | lowerParallel
  | splice
  | central
  deriving DecidableEq

instance : Fintype C74Family where
  elems := {.circle, .ray, .upperShort, .lowerShort, .upperParallel,
    .lowerParallel, .splice, .central}
  complete := by intro x; cases x <;> decide

/-- Exactly the previously used family indices.

    The splice index has the literal C73 shape,
    without requiring its pending import. -/
abbrev C74FamilyIndex
    (stop : D10ActualStoppedContour) :
    C74Family → Type

  | .circle => Bool × Fin 24

  | .ray => Bool

  | .upperShort => C70UpperShortIndex stop

  | .lowerShort => C71LowerShortIndex stop

  | .upperParallel =>
      Σ right : Bool,
        Fin (stop.R right (.inl (true,true))
          ).cells.count

  | .lowerParallel => C72LowerParallelIndex stop

  | .splice =>
      Σ p : Bool × Bool,
        Fin (stop.R p.1 (.inr (some p.2))
          ).cells.count

  | .central =>
      Σ right : Bool,
        Fin (stop.R right (.inr none)).cells.count

instance c74FamilyFintype
    (stop : D10ActualStoppedContour)
    (f : C74Family) :
    Fintype (C74FamilyIndex stop f) := by

  cases f <;>
    dsimp only [C74FamilyIndex] <;>
    infer_instance

/-- Embed each family into the ORIGINAL
    dependent D8StoppedArcIndex. -/
def c74NativeIndex
    (stop : D10ActualStoppedContour) :
    (f : C74Family) →
      C74FamilyIndex stop f →
      D8StoppedArcIndex stop.E stop.N stop.R

  | .circle, j =>
      c58CircleIndex stop j

  | .ray, tip =>
      c61RayIndex stop tip

  | .upperShort, j =>
      c70UpperShortNativeIndex stop j

  | .lowerShort, j =>
      c71LowerShortNativeIndex stop j

  | .upperParallel, ⟨right,k⟩ =>
      ⟨.inr (right,.inl (true,true)),k⟩

  | .lowerParallel, j =>
      c72LowerParallelNativeIndex stop j

  | .splice, ⟨p,k⟩ =>
      ⟨.inr (p.1,.inr (some p.2)),k⟩

  | .central, ⟨right,k⟩ =>
      ⟨.inr (right,.inr none),k⟩

/-- Exhaustive classification by the actual
    native label, retaining its dependent cell. -/
def c74Classify
    (stop : D10ActualStoppedContour)
    (i : D8StoppedArcIndex stop.E stop.N stop.R) :
    Σ f : C74Family, C74FamilyIndex stop f := by

  rcases i with
    ⟨⟨tip,piece⟩|⟨right,piece⟩,k⟩

  · rcases piece with j|(_|j)

    · exact ⟨.circle,(tip,j)⟩

    · exact ⟨.ray,tip⟩

    · cases tip
      · exact ⟨.lowerShort,.inr j⟩
      · exact ⟨.upperShort,.inr j⟩

  · rcases piece with ⟨tip,par⟩|(_|tip)

    · cases tip <;> cases par

      · exact ⟨.lowerShort,.inl ⟨right,k⟩⟩

      · exact ⟨.lowerParallel,⟨right,k⟩⟩

      · exact ⟨.upperShort,.inl ⟨right,k⟩⟩

      · exact ⟨.upperParallel,⟨right,k⟩⟩

    · exact ⟨.central,⟨right,k⟩⟩

    · exact ⟨.splice,⟨(right,tip),k⟩⟩

/-- Exact partition: every native index occurs
    in precisely one family and exactly once.

    No geometric disjointness hypothesis. -/
def c74NativeEquiv
    (stop : D10ActualStoppedContour) :

    (Σ f : C74Family, C74FamilyIndex stop f) ≃
      D8StoppedArcIndex stop.E stop.N stop.R where

  toFun := fun j =>
    c74NativeIndex stop j.1 j.2

  invFun := c74Classify stop

  left_inv := by

    rintro ⟨f,j⟩

    cases f with

    | circle =>
        rcases j with ⟨tip,k⟩
        rfl

    | ray =>
        rfl

    | upperShort =>
        rcases j with ⟨right,k⟩|j <;> rfl

    | lowerShort =>
        rcases j with ⟨right,k⟩|j <;> rfl

    | upperParallel =>
        rcases j with ⟨right,k⟩
        rfl

    | lowerParallel =>
        rcases j with ⟨right,k⟩
        rfl

    | splice =>
        rcases j with ⟨⟨right,tip⟩,k⟩
        rfl

    | central =>
        rcases j with ⟨right,k⟩
        rfl

  right_inv := by

    intro i

    rcases i with
      ⟨⟨tip,piece⟩|⟨right,piece⟩,k⟩

    · -- C61: every frame parent has
      -- exactly one native fibre.
      have hk :
          k = ⟨0,by change 0 < 1; decide⟩ := by

        apply Fin.ext

        have H : k.val < 1 := k.isLt

        exact Nat.eq_zero_of_le_zero
          (Nat.le_of_lt_succ H)

      subst k

      rcases piece with j|(_|j)

      · rfl

      · rfl

      · cases tip <;> rfl

    · rcases piece with ⟨tip,par⟩|(_|tip)

      · cases tip <;> cases par <;> rfl

      · rfl

      · rfl

/-- Exact summation on the original native
    index, for arbitrary additive quantities.

    In particular, this applies to lengths,
    integral energies and squared L² norms. -/
theorem c74_sum_native
    (stop : D10ActualStoppedContour)
    {M : Type*} [AddCommMonoid M]
    (F : D8StoppedArcIndex
      stop.E stop.N stop.R → M) :

    (∑ i, F i) =

      ∑ f : C74Family,
        ∑ j : C74FamilyIndex stop f,
          F (c74NativeIndex stop f j) := by

  classical

  calc
    _ = ∑ j : (Σ f, C74FamilyIndex stop f), F (c74NativeEquiv stop j) :=
      ((c74NativeEquiv stop).sum_comp F).symm
    _ = _ := by
      simpa only [c74NativeEquiv] using
        (Fintype.sum_sigma (fun j : (Σ f, C74FamilyIndex stop f) =>
          F (c74NativeIndex stop j.1 j.2)))

/-- Local off-contour receipts imply the
    global receipt through the exact partition. -/
theorem c74_off_of_families
    (stop : D10ActualStoppedContour)
    (w : ℂ)

    (hLocal : ∀ (f : C74Family)
        (j : C74FamilyIndex stop f),

      w ∉ (d10StoppedSource stop.E stop.N stop.R
        (c74NativeIndex stop f j)).closedSource) :

    ∀ i : D8StoppedArcIndex stop.E stop.N stop.R,

      w ∉ (d10StoppedSource
        stop.E stop.N stop.R i).closedSource := by

  intro i

  let j := (c74NativeEquiv stop).symm i

  have hj :
      c74NativeIndex stop j.1 j.2 = i :=
    (c74NativeEquiv stop).apply_symm_apply i

  rw [← hj]

  exact hLocal j.1 j.2

/-- C74: exact assembly of the EXISTING C56
    tests on the SAME stop, point and orientations.

    No triangle inequality and no multiplicity
    factor is introduced. -/
theorem c74_native_test_norm_sq_partition
    (stop : D10ActualStoppedContour)
    (w : ℂ)
    (circle : Bool → ℝ) :

    let A := d10StoppedSource
      stop.E stop.N stop.R

    let σ (i : D8StoppedArcIndex
        stop.E stop.N stop.R) : ℂ :=

      (d10StoppedOrientation
        (E := stop.E)
        (N := stop.N)
        (R := stop.R)
        circle
        (fun _ => d8StoppedLipParent_direction)
        i : ℝ)

    ∀ (hLocal : ∀ (f : C74Family)
        (j : C74FamilyIndex stop f),
      w ∉ (A (c74NativeIndex stop f j)).closedSource),

    ∃ hw : ∀ i, w ∉ (A i).closedSource,

      ‖c56ContourTest A σ w hw‖^2 =

        ∑ f : C74Family,

          ‖c56ContourTest
            (fun j : C74FamilyIndex stop f =>
              A (c74NativeIndex stop f j))

            (fun j : C74FamilyIndex stop f =>
              σ (c74NativeIndex stop f j))

            w (hLocal f)‖^2 := by

  classical

  intro A σ hLocal

  have hw : ∀ i, w ∉ (A i).closedSource :=
    c74_off_of_families stop w hLocal

  refine ⟨hw,?_⟩

  rw [cauchyContourL2_norm_sq,
    c74_sum_native stop]

  apply Finset.sum_congr rfl

  intro f hf

  rw [cauchyContourL2_norm_sq] <;> rfl

end
end Nuttall.DeficitII
