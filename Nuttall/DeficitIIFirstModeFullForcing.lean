import Nuttall.DeficitIIFirstModeVerticalForcing
import Nuttall.DeficitIIFirstModeCircleForcing
import Nuttall.DeficitIIFirstModeLensLengthBudget
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open scoped BigOperators ENNReal

noncomputable section

/-- The original native vertical index,
identical to the index in C57. -/
def c61RayIndex
    (stop : D10ActualStoppedContour)
    (tip : Bool) :
    D8StoppedArcIndex stop.E stop.N stop.R :=
  ⟨.inl (tip,.inr none),
    ⟨0,by change 0 < 1; decide⟩⟩

/-- The three disjoint physical classes:
circle, vertical ray, finite lens.

Only the first two are populated here.
All finite-lip fibres are zero. -/
def c61FrameForcing
    (gv : Bool →
      Lp D8Row 2 (volume : Measure ℝ))
    (gc : D8TraceRows (Bool × Fin 24) (Fin 2)) :

    D8StoppedContourIndex D8StoppedLipParent →
      Lp D8Row 2 (volume : Measure ℝ)

  | .inl (tip,.inl j) => gc.ofLp (tip,j)
  | .inl (tip,.inr none) => gv tip
  | .inl (_,.inr (some _)) => 0
  | .inr _ => 0

/-- Exact assembly of C57, C58 and C59.

Every source uses the SAME stop, Delta
and normalization row Hinf.

The equality of squared norms follows
from the actual disjoint native fibres. -/
theorem c61_assemble_forcing
    (stop : D10ActualStoppedContour)

    (Δ :
      D8StoppedArcIndex stop.E stop.N stop.R →
        ℝ → D8JumpMatrix)

    (Hinf : D8Row)

    (gv : Bool →
      Lp D8Row 2 (volume : Measure ℝ))

    (gc : D8TraceRows
      (Bool × Fin 24) (Fin 2))

    (gl : D8TraceRows
      (D8StoppedArcIndex stop.E stop.N stop.R)
      (Fin 2)) :

    let A := d10StoppedSource
      stop.E stop.N stop.R

    -- C57.
    (∀ tip,
      (gv tip : ℝ → D8Row) =ᵐ[volume]
        (A (c61RayIndex stop tip)).support.indicator
          (fun s =>
            d8RowMul Hinf
              (Δ (c61RayIndex stop tip) s))) →

    -- C58.
    (∀ j,
      (gc.ofLp j : ℝ → D8Row) =ᵐ[volume]
        (A (c58CircleIndex stop j)).support.indicator
          (fun s =>
            d8RowMul Hinf
              (Δ (c58CircleIndex stop j) s))) →

    -- C59, including its zero fibres.
    (∀ i,
      (gl.ofLp i : ℝ → D8Row) =ᵐ[volume]
        (c59LipSupport stop i).indicator
          (fun s => d8RowMul Hinf (Δ i s))) →

    ∃ g₀ : D8TraceRows
        (D8StoppedArcIndex stop.E stop.N stop.R)
        (Fin 2),

      (∀ i,
        (g₀.ofLp i : ℝ → D8Row) =ᵐ[volume]
          (A i).support.indicator
            (fun s =>
              d8RowMul Hinf (Δ i s))) ∧

      ‖g₀‖^2 =
        (∑ tip : Bool, ‖gv tip‖^2) +
          ‖gc‖^2 + ‖gl‖^2 := by

  classical
  intro A hv hc hl

  let Ix := D8StoppedArcIndex
    stop.E stop.N stop.R

  let g₀ : D8TraceRows Ix (Fin 2) :=
    WithLp.toLp 2
      (fun i =>
        c61FrameForcing gv gc i.1 +
          gl.ofLp i)

  -- C59 is identically zero in the
  -- circle and vertical fibres.
  have hZero
      (i : Ix)
      (hs : c59LipSupport stop i = ∅) :
      gl.ofLp i = 0 := by

    apply Lp.ext

    have H :
        (gl.ofLp i : ℝ → D8Row) =ᵐ[volume]
          (0 : ℝ → D8Row) := by

      change _ =ᵐ[volume] (fun _ : ℝ => (0 : D8Row))
      simpa only [hs, Set.indicator_empty] using hl i

    exact H.trans (Lp.coeFn_zero D8Row 2 (volume : Measure ℝ)).symm

  -- Explicit disjointness of the three
  -- native classes, at the L² fibre level.
  have hDisjoint (i : Ix) :
      c61FrameForcing gv gc i.1 = 0 ∨
        gl.ofLp i = 0 := by

    rcases i with ⟨⟨tip,piece⟩|⟨bank,j⟩,k⟩

    · rcases piece with j|(_|j)
      · exact Or.inr (hZero _ rfl)
      · exact Or.inr (hZero _ rfl)
      · exact Or.inl rfl

    · exact Or.inl rfl

  have hRep (i : Ix) :
      (g₀.ofLp i : ℝ → D8Row) =ᵐ[volume]
        (A i).support.indicator
          (fun s => d8RowMul Hinf (Δ i s)) := by

    rcases i with ⟨⟨tip,piece⟩|⟨bank,j⟩,k⟩

    · -- Each original frame parent
      -- has exactly one native cell.
      have hk :
          k = ⟨0,by change 0 < 1; decide⟩ := by

        apply Fin.ext
        have H : k.val < 1 := k.isLt
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ H)

      subst k

      rcases piece with j|(_|j)

      · change
          ⇑((gc.ofLp (tip,j) +
            gl.ofLp (c58CircleIndex stop (tip,j)))
              : Lp D8Row 2 (volume : Measure ℝ)) =ᵐ[volume] _

        rw [hZero _ rfl,add_zero]
        exact hc (tip,j)

      · change
          ⇑((gv tip +
            gl.ofLp (c61RayIndex stop tip))
              : Lp D8Row 2 (volume : Measure ℝ)) =ᵐ[volume] _

        rw [hZero _ rfl,add_zero]
        exact hv tip

      · change
          ⇑((0 + gl.ofLp
            ⟨.inl (tip,.inr (some j)),
              ⟨0,by change 0 < 1; decide⟩⟩)
              : Lp D8Row 2 (volume : Measure ℝ)) =ᵐ[volume] _

        rw [zero_add]
        exact hl _

    · change
        ⇑((0 + gl.ofLp ⟨.inr (bank,j),k⟩)
          : Lp D8Row 2 (volume : Measure ℝ)) =ᵐ[volume] _

      rw [zero_add]
      exact hl _

  -- Exact energy, not a triangle estimate.
  have hCell (i : Ix) :
      ‖g₀.ofLp i‖^2 =
        ‖c61FrameForcing gv gc i.1‖^2 +
          ‖gl.ofLp i‖^2 := by

    change
      ‖c61FrameForcing gv gc i.1 +
        gl.ofLp i‖^2 = _

    rcases hDisjoint i with H|H <;>
      simp [H]

  have hFrameCount
      (tip : Bool)
      (k : CauchyLensEndpointPiece) :

      (d8StoppedArcParents
        stop.E stop.N stop.R
        (.inl (tip,k))).count = 1 :=
    rfl

  have hFrameEnergy :
      (∑ i : Ix,
        ‖c61FrameForcing gv gc i.1‖^2) =

        (∑ tip : Bool, ‖gv tip‖^2) +
          ‖gc‖^2 := by

    change
      (∑ i : Sigma
        (fun p : D8StoppedContourIndex
          D8StoppedLipParent =>
            Fin (d8StoppedArcParents
              stop.E stop.N stop.R p).count),

        ‖c61FrameForcing gv gc i.1‖^2) = _

    rw [Fintype.sum_sigma,
      cauchyContourL2_norm_sq gc]

    simp only [
      D8StoppedContourIndex,
      CauchyLensEndpointPiece,
      Fintype.sum_sum_type,
      Fintype.sum_prod_type,
      Fintype.sum_option,
      Finset.sum_const,
      Finset.card_univ,
      nsmul_eq_mul,
      hFrameCount,
      Fintype.card_fin,
      Nat.cast_one,
      one_mul,
      c61FrameForcing,
      norm_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),
      mul_zero,
      add_zero,
      zero_add,
      Finset.sum_add_distrib] <;> ring

  refine ⟨g₀,hRep,?_⟩

  rw [cauchyContourL2_norm_sq g₀]

  simp_rw [hCell]

  rw [Finset.sum_add_distrib,
    hFrameEnergy,
    ← cauchyContourL2_norm_sq gl]

/-- Concrete full forcing budget.
Uses the actual outputs of C57--C60,
without re-estimating any contour piece. -/
theorem c61_full_forcing_budget
    (stop : D10ActualStoppedContour)
    (q : ℕ)
    (ε aL Cv Ac BL C₀ dlo dhi : ℝ)

    (Δ :
      D8StoppedArcIndex stop.E stop.N stop.R →
        ℝ → D8JumpMatrix)

    (Hinf : D8Row)

    (he : 0 < ε)
    (hBL : 0 ≤ BL) :

    let A := d10StoppedSource
      stop.E stop.N stop.R

    let Λ := ∑ i, c59LipLength stop i

    let Λmax := C₀*c60LengthConstant
      dlo dhi stop.Q.C₁

    let V :=
      ‖Hinf‖ *
        ((Cv/Real.sqrt (ε^8)) *
          Real.exp
            (-((q:ℝ)*(ε/960)*
              (ε^8)^(3/2:ℝ)))) *
        Real.exp (-(ε^8))

    let C :=
      Real.sqrt (8*Real.pi) *
        ‖Hinf‖*Ac/((q:ℝ)*ε^12)

    let Lraw :=
      Real.sqrt 2*‖Hinf‖*
        Real.sqrt Λ*(BL/ε^4) *
          Real.exp (-((q:ℝ)*aL*ε^12))

    let Lcap :=
      Real.sqrt 2*‖Hinf‖*
        Real.sqrt Λmax*(BL/ε^4) *
          Real.exp (-((q:ℝ)*aL*ε^12))

    -- C57, on both actual rays.
    (∀ tip,
      ∃ v : Lp D8Row 2 (volume : Measure ℝ),

        (v : ℝ → D8Row) =ᵐ[volume]
          (A (c61RayIndex stop tip)).support.indicator
            (fun s =>
              d8RowMul Hinf
                (Δ (c61RayIndex stop tip) s)) ∧

        ‖v‖ ≤ V) →

    -- C58, both actual circles.
    (∃ c : D8TraceRows (Bool × Fin 24) (Fin 2),

      (∀ j,
        (c.ofLp j : ℝ → D8Row) =ᵐ[volume]
          (A (c58CircleIndex stop j)).support.indicator
            (fun s =>
              d8RowMul Hinf
                (Δ (c58CircleIndex stop j) s))) ∧

      ‖c‖ ≤ C) →

    -- C59, finite lips only.
    (∃ l : D8TraceRows
        (D8StoppedArcIndex stop.E stop.N stop.R)
        (Fin 2),

      (∀ i,
        (l.ofLp i : ℝ → D8Row) =ᵐ[volume]
          (c59LipSupport stop i).indicator
            (fun s => d8RowMul Hinf (Δ i s))) ∧

      ‖l‖ ≤ Lraw) →

    -- Exact output of C60.
    Λ ≤ Λmax →

    ∃ g₀ : D8TraceRows
        (D8StoppedArcIndex stop.E stop.N stop.R)
        (Fin 2),

      (∀ i,
        (g₀.ofLp i : ℝ → D8Row) =ᵐ[volume]
          (A i).support.indicator
            (fun s => d8RowMul Hinf (Δ i s))) ∧

      ‖g₀‖^2 ≤ 2*V^2+C^2+Lcap^2 ∧

      ‖g₀‖ ≤ Real.sqrt (2*V^2+C^2+Lcap^2) := by

  intro A Λ Λmax V C Lraw Lcap
    hVertical hCircle hLip hLength

  choose gv hvRep hvNorm using hVertical

  obtain ⟨gc,hcRep,hcNorm⟩ := hCircle
  obtain ⟨gl,hlRep,hlNorm⟩ := hLip

  obtain ⟨g₀,hRep,hExact⟩ :=
    c61_assemble_forcing
      stop Δ Hinf gv gc gl
      hvRep hcRep hlRep

  have hL : ‖gl‖ ≤ Lcap := by

    refine hlNorm.trans ?_

    unfold Lraw Lcap

    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt hLength)
          (by positivity))
        (by positivity))
      (Real.exp_pos _).le

  have hV₂ :
      (∑ tip : Bool, ‖gv tip‖^2) ≤ 2*V^2 := by

    calc
      _ ≤ ∑ _tip : Bool, V^2 :=
        Finset.sum_le_sum
          (fun tip _ =>
            pow_le_pow_left₀
              (norm_nonneg _) (hvNorm tip) 2)

      _ = _ := by
        rw [Fintype.sum_bool]
        ring

  have hC₂ :=
    pow_le_pow_left₀
      (norm_nonneg _) hcNorm 2

  have hL₂ :=
    pow_le_pow_left₀
      (norm_nonneg _) hL 2

  have hEnergy :
      ‖g₀‖^2 ≤ 2*V^2+C^2+Lcap^2 := by

    rw [hExact]

    linarith only [hV₂,hC₂,hL₂]

  refine ⟨g₀,hRep,hEnergy,?_⟩

  apply (sq_le_sq₀
    (norm_nonneg _) (Real.sqrt_nonneg _)).mp

  rw [Real.sq_sqrt (by positivity)]

  exact hEnergy

end
end Nuttall.DeficitII
