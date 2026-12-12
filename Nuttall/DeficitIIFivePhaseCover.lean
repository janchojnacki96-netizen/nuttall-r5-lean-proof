import Nuttall.DeficitIIFivePhaseConstants
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Ideal and stable five-phase cover in Tempo §9. -/

namespace Nuttall.DeficitII

noncomputable section

local notation "B" => (2 * Real.log 2)
local notation "d₀" => (3 * B - Real.pi)

/-- Half of the largest ideal gap. -/
def fivePhaseRadius : ℝ := d₀

/-- Representatives indexed by the physical offset `j`, not by angle. -/
def fivePhaseRep (j : Fin 5) : ℝ :=
  match j.val with
  | 0 => 0
  | 1 => 2 * B
  | 2 => 4 * B
  | 3 => 6 * B - 2 * Real.pi
  | _ => 8 * B - 2 * Real.pi

/-- The extra lift at the seam does not create a new physical index. -/
def fivePhaseLift (a : Fin 5 → ℝ) (j : Fin 5) (wrap : Bool) : ℝ :=
  match wrap with
  | false => a j
  | true => a j + 2 * Real.pi

/-- The ideal covering radius on `[0, 2π]`. The extra lift is used
only for physical index zero. -/
theorem fivePhase_ideal_cover (x : ℝ) (hx0 : 0 ≤ x)
    (hxend : x ≤ 2 * Real.pi) :
    ∃ (j : Fin 5) (wrap : Bool),
      (wrap = false ∨ j = 0) ∧
      |x - fivePhaseLift fivePhaseRep j wrap| ≤ fivePhaseRadius := by
  have h := fivePhase_gap_and_order
  dsimp only at h
  rcases h with ⟨hd, _hdB, _h03, _h31, _h14, _h42, _h2end, hs⟩
  by_cases h0 : x ≤ d₀
  · refine ⟨0, false, Or.inl rfl, ?_⟩
    change |x - 0| ≤ d₀
    exact abs_le.mpr ⟨by linarith only [hx0, hd], by linarith only [h0]⟩
  by_cases h3 : x ≤ 6 * B - 2 * Real.pi + d₀
  · refine ⟨3, false, Or.inl rfl, ?_⟩
    change |x - (6 * B - 2 * Real.pi)| ≤ d₀
    exact abs_le.mpr ⟨by linarith only [lt_of_not_ge h0],
      by linarith only [h3]⟩
  by_cases h1 : x ≤ 2 * B + d₀
  · refine ⟨1, false, Or.inl rfl, ?_⟩
    change |x - 2 * B| ≤ d₀
    exact abs_le.mpr ⟨by linarith only [hs, lt_of_not_ge h3],
      by linarith only [h1]⟩
  by_cases h4 : x ≤ 8 * B - 2 * Real.pi + d₀
  · refine ⟨4, false, Or.inl rfl, ?_⟩
    change |x - (8 * B - 2 * Real.pi)| ≤ d₀
    exact abs_le.mpr ⟨by linarith only [lt_of_not_ge h1],
      by linarith only [h4]⟩
  by_cases h2 : x ≤ 4 * B + d₀
  · refine ⟨2, false, Or.inl rfl, ?_⟩
    change |x - 4 * B| ≤ d₀
    exact abs_le.mpr ⟨by linarith only [hs, lt_of_not_ge h4],
      by linarith only [h2]⟩
  refine ⟨0, true, Or.inr rfl, ?_⟩
  change |x - (0 + 2 * Real.pi)| ≤ d₀
  exact abs_le.mpr ⟨by linarith only [hs, lt_of_not_ge h2],
    by linarith only [hxend, hd]⟩

/-- Any already selected ideal witness remains valid at the same
physical index and the same lift after a representative perturbation. -/
theorem fivePhase_same_index_stable (a : Fin 5 → ℝ)
    (x e : ℝ) (j : Fin 5) (wrap : Bool)
    (herror : |a j - fivePhaseRep j| ≤ e)
    (hideal : |x - fivePhaseLift fivePhaseRep j wrap| ≤ fivePhaseRadius) :
    |x - fivePhaseLift a j wrap| ≤ fivePhaseRadius + e := by
  have hshift : fivePhaseLift fivePhaseRep j wrap - fivePhaseLift a j wrap =
      fivePhaseRep j - a j := by
    cases wrap <;> simp only [fivePhaseLift] <;> ring
  have hpert : |fivePhaseLift fivePhaseRep j wrap - fivePhaseLift a j wrap| ≤ e := by
    rw [hshift, abs_sub_comm (fivePhaseRep j) (a j)]
    exact herror
  calc
    |x - fivePhaseLift a j wrap| ≤
        |x - fivePhaseLift fivePhaseRep j wrap| +
          |fivePhaseLift fivePhaseRep j wrap - fivePhaseLift a j wrap| :=
      abs_sub_le _ _ _
    _ ≤ fivePhaseRadius + e := add_le_add hideal hpert

/-- Ideal and perturbed bounds with a single common witness. -/
theorem fivePhase_stable_cover (a : Fin 5 → ℝ) (x e : ℝ)
    (hx0 : 0 ≤ x) (hxend : x ≤ 2 * Real.pi)
    (herror : ∀ j : Fin 5, |a j - fivePhaseRep j| ≤ e) :
    ∃ (j : Fin 5) (wrap : Bool),
      (wrap = false ∨ j = 0) ∧
      |x - fivePhaseLift fivePhaseRep j wrap| ≤ fivePhaseRadius ∧
      |x - fivePhaseLift a j wrap| ≤ fivePhaseRadius + e := by
  obtain ⟨j, wrap, hw, hi⟩ := fivePhase_ideal_cover x hx0 hxend
  exact ⟨j, wrap, hw, hi,
    fivePhase_same_index_stable a x e j wrap (herror j) hi⟩

end

end Nuttall.DeficitII
