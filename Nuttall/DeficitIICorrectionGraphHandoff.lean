import Nuttall.DeficitIIFiveRankPhysicalDomain
import Nuttall.DeficitIIFiveRankCentralDecay
import Nuttall.DeficitIICorrectionContour
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation

noncomputable section

set_option autoImplicit false

/-- A44 supplies exactly the physical
    zero graph required by C28.

    The correction contour is NOT substituted
    for the original signed cut. -/
theorem a45_c28_graph_data
    {e lam δ m X J d U : ℝ}
    {S : TempoA16Saddle e lam}
    {f : ℝ → ℝ}

    (H : A44PhysicalCutData
      S f δ m X J d U) :

    C28GraphData S f J m := by

  refine ⟨H.ends,?_,?_,?_,?_⟩

  · intro y hy z hz
    exact H.lip z hz y hy

  · intro y hy
    exact (H.level_depth y hy).1.1

  · intro y hy
    exact (H.level_depth y hy).2.1

  · intro y hy
    exact (H.level_depth y hy).2.2

/-- Exact displacement of the correction
    contour from the SAME original cut.

    No new graph and no new phase.
    The displacement is purely horizontal. -/
theorem a45_correction_displacement
    {b xstar e y : ℝ}
    (f : ℝ → ℝ)
    (he : 0 < e)
    (hy : y ∈ Icc (-b) b) :

    correctionPoint b xstar e f y =
      cartPoint (max xstar (f y+e^6)) y ∧

    correctionPoint b xstar e f y -
        cartPoint (f y) y =

      ((max (xstar-f y) (e^6):ℝ):ℂ) ∧

    f y+e^6 ≤
      (correctionPoint b xstar e f y).re ∧

    f y <
      (correctionPoint b xstar e f y).re := by

  have hPoint :
      correctionPoint b xstar e f y =
        cartPoint (max xstar (f y+e^6)) y := by

    unfold correctionPoint correctionX
    rw [correctionHeight_eq hy]

  have hMax :
      max xstar (f y+e^6)-f y =
        max (xstar-f y) (e^6) := by

    by_cases H : xstar ≤ f y+e^6

    · rw [max_eq_right H,
        max_eq_right
          (show xstar-f y ≤ e^6 by
            linarith only [H])]
      ring

    · have H' : f y+e^6 ≤ xstar :=
        le_of_not_ge H

      rw [max_eq_left H',
        max_eq_left
          (show e^6 ≤ xstar-f y by
            linarith only [H'])]

  have hDiff :
      correctionPoint b xstar e f y -
          cartPoint (f y) y =
        ((max (xstar-f y) (e^6):ℝ):ℂ) := by

    rw [hPoint]

    apply Complex.ext

    · simpa only [
        Complex.sub_re,cartPoint_re,
        Complex.ofReal_re] using hMax

    · simp only [
        Complex.sub_im,cartPoint_im,
        Complex.ofReal_im,sub_self]

  have hGap :
      f y+e^6 ≤
        (correctionPoint b xstar e f y).re := by

    rw [hPoint,cartPoint_re]

    exact le_max_right _ _

  exact ⟨hPoint,hDiff,hGap,
    (lt_add_of_pos_right _ (pow_pos he 6)).trans_le
      hGap⟩

/-- Reuse C23 for the actual A44 graph.

    On the shifted part the displacement
    equals e^6.

    On the clipped part the cubic room
    controls both displacement and
    distance in height from the endpoints. -/
theorem a45_correction_middle_geometry
    {e lam δ m X J d U xstar c D y : ℝ}
    {S : TempoA16Saddle e lam}
    {f : ℝ → ℝ}

    (H : A44PhysicalCutData
      S f δ m X J d U)

    (he : 0 < e)
    (hm : 0 < m)
    (hRoom : C28SaddleRoom S xstar c D)
    (hy : y ∈ Icc (-S.b) S.b) :

    let x := correctionX S.b xstar e f y

    f y < x ∧
    xstar ≤ x ∧

    ((x = f y+e^6) ∨

      (x = xstar ∧
        x-f y ≤ D*e^3 ∧
        S.b-|y| ≤ (D/m)*e^3)) := by

  exact c23_middle_geometry
    S.a S.b xstar e D m y f
    he hm
    (H.level_depth y hy).1.1
    hRoom.shift
    (H.level_depth y hy).2.2
    hy

end
end Nuttall.DeficitII
