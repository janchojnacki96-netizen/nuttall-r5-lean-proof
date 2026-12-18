import Nuttall.DeficitIIFivePhaseDerivative
import Nuttall.DeficitIIPhaseTuning
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Nuttall.DeficitII

open Set

noncomputable section

local notation "B" => (2 * Real.log 2)

/-- Integer correction corresponding to the reduction
and seam lift of D1/D2. -/
private def phaseOddIndex
    (n0 : ℤ) (j : Fin 5) (wrap : Bool) : ℤ :=
  n0 - (if j.val < 3 then 0 else 1) +
    (if wrap then 1 else 0)

/-- Recover the actual odd target from the representative
on the normalized circle. -/
private theorem fivePhase_odd_target_identity
    (F : ℝ → ℝ) (lstart q : ℝ)
    (j : Fin 5) (wrap : Bool) (n0 : ℤ) :
    F lstart - (2 * (n0 : ℝ) + 1) * Real.pi -
        fivePhaseLift
          (fivePhaseActualRep F lstart q) j wrap =
      F (lstart + (j.val : ℝ) / q) -
        (2 * (phaseOddIndex n0 j wrap : ℝ) + 1) *
          Real.pi := by
  cases wrap <;> by_cases hj : j.val < 3 <;>
    simp [phaseOddIndex, fivePhaseLift,
      fivePhaseActualRep, fivePhaseRaw,
      fivePhaseReduction, hj, Int.cast_add,
      Int.cast_sub] <;> ring

/-- D1 + D2 + D3.

F is the real phase along the central amplitude curve.
theta j is the real phase at the fixed physical order
p0 + j.val, as a function of epsilon.

Both tuning witnesses use one and the same j. -/
theorem fivePhase_tune_odd_even
    (F F' : ℝ → ℝ)
    (theta theta' : Fin 5 → ℝ → ℝ)
    (center : Fin 5 → ℝ)
    (lstart q C eps0 κ : ℝ)
    (hq : 0 < q)
    (hC : 0 ≤ C)
    (heps : 0 ≤ eps0)
    (hκ : 0 < κ)
    (hFderiv : ∀ u ∈ Icc lstart (lstart + 4 / q),
      HasDerivWithinAt F (F' u)
        (Icc lstart (lstart + 4 / q)) u)
    (hFerror : ∀ u ∈ Icc lstart (lstart + 4 / q),
      |F' u + 2 * B * q| ≤ C * q * eps0)
    (hcenter : ∀ j : Fin 5,
      theta j (center j) =
        F (lstart + (j.val : ℝ) / q))
    (hcont : ∀ j : Fin 5,
      ContinuousOn (theta j)
        (Icc (center j - 10 / q)
          (center j + 10 / q)))
    (hderiv : ∀ j : Fin 5, ∀ u ∈
        Ioo (center j - 10 / q)
          (center j + 10 / q),
      HasDerivAt (theta j) (theta' j u) u)
    (hdown : ∀ j : Fin 5, ∀ u ∈
        Ioo (center j - 10 / q)
          (center j + 10 / q),
      theta' j u ≤ -(κ * q))
    (hsmall : fivePhaseRadius + 4 * C * eps0 ≤ Real.pi)
    (hwindow : Real.pi ≤ 10 * κ) :
    ∃ (j : Fin 5) (n k : ℤ) (em ep : ℝ),
      (k = n ∨ k = n + 1) ∧
      em ∈ Icc (center j - 10 / q)
        (center j + 10 / q) ∧
      ep ∈ Icc (center j - 10 / q)
        (center j + 10 / q) ∧
      theta j em = (2 * (n : ℝ) + 1) * Real.pi ∧
      theta j ep = 2 * (k : ℝ) * Real.pi ∧
      |em - center j| ≤
        (fivePhaseRadius + 4 * C * eps0) / (κ * q) ∧
      |ep - center j| ≤ Real.pi / (κ * q) := by

  -- Normalize the odd target to [0, 2π].
  let z : ℝ := (F lstart - Real.pi) / (2 * Real.pi)
  let n0 : ℤ := ⌊z⌋
  let x : ℝ :=
    F lstart - (2 * (n0 : ℝ) + 1) * Real.pi

  have hπ : 0 < Real.pi := Real.pi_pos
  have hden : 0 < 2 * Real.pi := by linarith

  have hlo : (n0 : ℝ) ≤
      (F lstart - Real.pi) / (2 * Real.pi) :=
    Int.floor_le z

  have hhi : (F lstart - Real.pi) / (2 * Real.pi) <
      (n0 : ℝ) + 1 :=
    Int.lt_floor_add_one z

  have hlo' := (le_div_iff₀ hden).mp hlo
  have hhi' := (div_lt_iff₀ hden).mp hhi

  have hx0 : 0 ≤ x := by
    dsimp only [x]
    nlinarith only [hlo']

  have hxend : x ≤ 2 * Real.pi := by
    dsimp only [x]
    nlinarith only [hhi']

  -- D2: uniform error for the actual representatives.
  have hpert : ∀ j : Fin 5,
      |fivePhaseActualRep F lstart q j -
        fivePhaseRep j| ≤ 4 * C * eps0 := by
    intro j
    simpa only [fivePhaseLift] using
      fivePhase_derivative_to_representatives
        F F' lstart q C eps0 hq hC heps
        hFderiv hFerror j false

  -- D1: select the physical index exactly once.
  obtain ⟨j, wrap, _hw, _hideal, hclose⟩ :=
    fivePhase_stable_cover
      (fivePhaseActualRep F lstart q)
      x (4 * C * eps0) hx0 hxend hpert

  -- Convert the selected representative to an odd
  -- multiple on the original real phase lift.
  let n : ℤ := phaseOddIndex n0 j wrap
  let odd : ℝ := (2 * (n : ℝ) + 1) * Real.pi

  have hshift :
      x - fivePhaseLift
          (fivePhaseActualRep F lstart q) j wrap =
        theta j (center j) - odd := by
    rw [hcenter j]
    exact fivePhase_odd_target_identity
      F lstart q j wrap n0

  have hodd :
      |odd - theta j (center j)| ≤
        fivePhaseRadius + 4 * C * eps0 := by
    rw [abs_sub_comm odd (theta j (center j)), ← hshift]
    exact hclose

  have hoddπ :
      |odd - theta j (center j)| ≤ Real.pi :=
    hodd.trans hsmall

  -- Choose the adjacent even multiple on the side
  -- of the central phase.
  let k : ℤ :=
    if theta j (center j) ≤ odd then n else n + 1

  have hk : k = n ∨ k = n + 1 := by
    by_cases h : theta j (center j) ≤ odd
    · exact Or.inl (by simp [k, h])
    · exact Or.inr (by simp [k, h])

  have heven :
      |2 * (k : ℝ) * Real.pi -
        theta j (center j)| ≤ Real.pi := by
    have hab := abs_le.mp hoddπ
    by_cases h : theta j (center j) ≤ odd
    · have heq : 2 * (k : ℝ) * Real.pi =
          odd - Real.pi := by
        simp [k, h, odd] <;> ring
      rw [heq]
      exact abs_le.mpr
        ⟨by linarith only [h],
          by linarith only [hab.2, hπ]⟩
    · have heq : 2 * (k : ℝ) * Real.pi =
          odd + Real.pi := by
        simp [k, h, odd, Int.cast_add] <;> ring
      rw [heq]
      have hlt : odd < theta j (center j) :=
        lt_of_not_ge h
      exact abs_le.mpr
        ⟨by linarith only [hab.1, hπ],
          by linarith only [hlt]⟩

  -- D3: tune the same theta j to both targets.
  obtain ⟨em, hem, hmval, hmdist⟩ :=
    phaseTuning_hit_window
      (theta j) (theta' j) (center j) q κ odd
      hq hκ (hcont j) (hderiv j)
      (Or.inr (hdown j)) (hoddπ.trans hwindow)

  obtain ⟨ep, hep, hpval, hpdist⟩ :=
    phaseTuning_hit_window
      (theta j) (theta' j) (center j) q κ
      (2 * (k : ℝ) * Real.pi)
      hq hκ (hcont j) (hderiv j)
      (Or.inr (hdown j)) (heven.trans hwindow)

  refine ⟨j, n, k, em, ep, hk, hem, hep,
    hmval, hpval, ?_, ?_⟩
  · exact hmdist.trans
      (div_le_div_of_nonneg_right hodd
        (mul_nonneg hκ.le hq.le))
  · exact hpdist.trans
      (div_le_div_of_nonneg_right heven
        (mul_nonneg hκ.le hq.le))

end

end Nuttall.DeficitII
