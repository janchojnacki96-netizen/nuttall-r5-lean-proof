import Nuttall.DeficitIICentralParameterLimit
import Nuttall.DeficitIRightStripGlobalGraphRegular
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter Metric
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open Nuttall.DeficitI.RightStripGlobalGraphRegular
open scoped Topology

noncomputable section

set_option autoImplicit false

private theorem a32_reference_data :
    PhaseData 0 2 1 1 2 1 0 := by
  constructor <;> norm_num

/-- Joint continuity at P0 in the FULL
    parameter space, including signed a. -/
private theorem a32_phase_continuousAt_P0
    {x s : ℝ}
    (hx : 0 < x)
    (hs : s ∈ Icc (-1:ℝ) 1) :

    ContinuousAt
      (fun j : GraphParameter => vectorPhase j x)
      (a18P0,s) := by

  have hc (i : Fin 7) :
      Continuous
        (fun j : GraphParameter => j.1 i) :=
    (continuous_apply i).comp continuous_fst

  have hHeight : Continuous setHeight := by
    unfold setHeight
    exact (hc 1).mul continuous_snd

  have hData :
      PhaseData
        (a18P0 0) (a18P0 1)
        (a18P0 2) (a18P0 3)
        (a18P0 4) (a18P0 5)
        (a18P0 6) := by
    simpa [a18P0] using a32_reference_data

  have hY :
      setHeight (a18P0,s) ∈
        Icc (-(a18P0 1)) (a18P0 1) := by

    have H : 2*s ∈ Icc (-2:ℝ) 2 :=
      ⟨by linarith only [hs.1],
       by linarith only [hs.2]⟩

    simpa [setHeight,a18P0] using H

  have hzero :
      cartPoint x (setHeight (a18P0,s)) ≠ 0 := by

    intro H
    have E := congrArg Complex.re H

    simp only [cartPoint_re,Complex.zero_re] at E

    exact hx.ne' E

  exact boundaryRePhase_joint_continuousAt
    (hc 0).continuousAt
    (hc 1).continuousAt
    (hc 2).continuousAt
    (hc 3).continuousAt
    (hc 4).continuousAt
    (hc 5).continuousAt
    (hc 6).continuousAt
    continuousAt_const
    hHeight.continuousAt
    hData hzero
    (by simpa [a18P0] using hx.le)
    hY

/-- Reference brackets with adjustable anchors.

    The reference graph is already available
    from Part I. No signed graph is assumed. -/
private theorem a32_reference_bracket
    {θ ℓcap Xmin : ℝ}
    (hθ : 0 < θ)
    (hθ1 : θ < 1)
    (hcap : 0 < ℓcap) :

    ∃ ℓ X : ℝ,
      0 < ℓ ∧ ℓ ≤ ℓcap ∧
      ℓ < X ∧ Xmin < X ∧

      ∀ y ∈ Icc
          (-(2*(1-θ))) (2*(1-θ)),

        boundaryRePhase
          0 2 1 1 2 1 0 ℓ y < 0 ∧

        0 < boundaryRePhase
          0 2 1 1 2 1 0 X y := by

  let x₀ := max 2 Xmin

  -- Existing right-anchor theorem,
  -- restricted to the reference parameters.

  obtain ⟨X,hX,hPos⟩ :=
    exists_uniform_right_boundary
      (P:=({0}:Set ℝ))
      (a:=fun _ => 0)
      (b:=fun _ => 2)
      (u:=fun _ => 1)
      (h:=fun _ => 1)
      (R:=fun _ => 2)
      (lam:=fun _ => 1)
      (ε:=fun _ => 0)
      (x₀:=x₀) (Rmax:=2)
      isCompact_singleton
      continuous_const continuous_const
      continuous_const continuous_const
      continuous_const continuous_const
      continuous_const
      (fun _ _ => a32_reference_data)
      (fun _ _ => by
        change 2*0 ≤ max 2 Xmin
        exact (by norm_num : (2:ℝ)*0 ≤ 2).trans
          (le_max_left _ _))
      (fun _ _ => le_max_left _ _)
      (by
        exact (by norm_num : (0:ℝ)<2).trans_le
          (le_max_left _ _))
      (by norm_num)
      (fun _ _ => le_rfl)

  have hX0 : 0 < X := by
    exact
      ((by norm_num : (0:ℝ)<2).trans_le
        (le_max_left 2 Xmin)).trans hX

  have hRight :
      ∀ y ∈ Icc (-2:ℝ) 2,
        0 < boundaryRePhase
          0 2 1 1 2 1 0 X y :=
    hPos 0 (by simp)

  let J := Icc (-(2*(1-θ))) (2*(1-θ))

  let g :=
    closedZeroCoordinate 0 2 1 1 2 1 0 X

  have hJ (y : ℝ) (hy : y ∈ J) :
      y ∈ Ioo (-2:ℝ) 2 := by

    change
      y ∈ Icc (-(2*(1-θ))) (2*(1-θ))
      at hy

    exact ⟨by linarith only [hy.1,hθ],
      by linarith only [hy.2,hθ]⟩

  have hG (y : ℝ) (hy : y ∈ J) :
      g y ∈ Ioo 0 X ∧
      boundaryRePhase
        0 2 1 1 2 1 0 (g y) y = 0 := by

    have H := hJ y hy

    unfold g
    rw [closedZeroCoordinate_eq_interior H]

    exact zeroCoordinate_spec
      a32_reference_data hX0 H
      (hRight y ⟨H.1.le,H.2.le⟩)

  have hCont : ContinuousOn g J := by

    intro y hy

    exact
      (closedZeroCoordinate_analyticAt
        a32_reference_data hX0 hRight
        (hJ y hy)).continuousAt.continuousWithinAt

  have hJnonempty : J.Nonempty := by
    refine ⟨0,?_⟩
    change (0:ℝ) ∈
      Icc (-(2*(1-θ))) (2*(1-θ))
    exact ⟨by linarith,by linarith⟩

  obtain ⟨y₀,hy₀,hMin⟩ :=
    (isCompact_Icc : IsCompact J).exists_isMinOn
      hJnonempty hCont

  have hg₀ := (hG y₀ hy₀).1

  let ℓ := min (ℓcap/2) (g y₀/2)

  have hℓ : 0 < ℓ :=
    lt_min (half_pos hcap)
      (half_pos hg₀.1)

  have hℓcap : ℓ ≤ ℓcap :=
    (min_le_left _ _).trans
      (half_le_self hcap.le)

  have hℓg : ℓ < g y₀ :=
    (min_le_right _ _).trans_lt
      (half_lt_self hg₀.1)

  refine ⟨ℓ,X,hℓ,hℓcap,
    hℓg.trans hg₀.2,
    (le_max_right 2 Xmin).trans_lt hX,
    ?_⟩

  intro y hy

  have H := hJ y hy
  have E := hG y hy

  have hgy : g y₀ ≤ g y :=
    isMinOn_iff.mp hMin y hy

  have hY : y ∈ Icc (-2:ℝ) 2 :=
    ⟨H.1.le,H.2.le⟩

  have hNeg :=
    horizontal_strictMono a32_reference_data hY
      hℓ E.1.1 (hℓg.trans_le hgy)

  change boundaryRePhase 0 2 1 1 2 1 0 ℓ y <
    boundaryRePhase 0 2 1 1 2 1 0 (g y) y at hNeg
  rw [E.2] at hNeg

  exact ⟨hNeg,hRight y hY⟩

/-- One physical bracket for all sufficiently
    near signed saddles, with fixed anchors.

    No zero selector, Lipschitz estimate or
    global cut geometry is assumed. -/
theorem a32_physical_central_bracket
    {θ ℓcap Xmin : ℝ}
    (hθ : 0 < θ)
    (hθ1 : θ < 1)
    (hcap : 0 < ℓcap) :

    ∃ ℓ X r : ℝ,
      0 < ℓ ∧ ℓ ≤ ℓcap ∧
      ℓ < X ∧ Xmin < X ∧
      0 < r ∧ r ≤ ℓ/2 ∧

      ∀ {e lam : ℝ}
        (S : TempoA16Saddle e lam),

        dist (a18Parameters S) a18P0 < r →

        |S.a| ≤ ℓ/2 ∧

        ∀ y ∈ Icc
            (-(S.b*(1-θ))) (S.b*(1-θ)),

          boundaryRePhase
            S.a S.b S.u S.h S.R lam e
            ℓ y < 0 ∧

          0 < boundaryRePhase
            S.a S.b S.u S.h S.R lam e
            X y := by

  obtain ⟨ℓ,X,hℓ,hℓcap,hℓX,hXmin,hRef⟩ :=
    a32_reference_bracket
      (Xmin:=Xmin) hθ hθ1 hcap

  let J := Icc (-(1-θ)) (1-θ)

  have hRefN (s : ℝ) (hs : s ∈ J) :
      vectorPhase (a18P0,s) ℓ < 0 ∧
      0 < vectorPhase (a18P0,s) X := by

    have H : 2*s ∈ Icc
        (-(2*(1-θ))) (2*(1-θ)) :=
      ⟨by linarith only [hs.1],
       by linarith only [hs.2]⟩

    simpa [vectorPhase,setHeight,a18P0]
      using hRef (2*s) H

  -- Compact uniformization in normalized height.
  -- All parameter coordinates vary freely.

  have hEv :
      ∀ᶠ P : PhaseParameterVector in 𝓝 a18P0,
        ∀ s ∈ J,
          vectorPhase (P,s) ℓ < 0 ∧
          0 < vectorPhase (P,s) X := by

    apply (isCompact_Icc : IsCompact J).eventually_forall_of_forall_eventually

    intro s hs

    have hs' : s ∈ Icc (-1:ℝ) 1 :=
      ⟨by linarith only [hs.1,hθ],
       by linarith only [hs.2,hθ]⟩

    have E := hRefN s hs

    have hL :=
      (a32_phase_continuousAt_P0 hℓ hs').
        tendsto.eventually (Iio_mem_nhds E.1)

    have hR :=
      (a32_phase_continuousAt_P0
        (hℓ.trans hℓX) hs').
        tendsto.eventually (Ioi_mem_nhds E.2)

    filter_upwards [hL,hR] with j h₁ h₂

    exact ⟨h₁,h₂⟩

  have hN :
      {P : PhaseParameterVector |
        ∀ s ∈ J,
          vectorPhase (P,s) ℓ < 0 ∧
          0 < vectorPhase (P,s) X}
        ∈ 𝓝 a18P0 :=
    hEv

  obtain ⟨r₀,hr₀,hBall⟩ :=
    Metric.mem_nhds_iff.mp hN

  let r := min r₀ (ℓ/2)

  have hr : 0 < r :=
    lt_min hr₀ (half_pos hℓ)

  have hrℓ : r ≤ ℓ/2 :=
    min_le_right _ _

  refine ⟨ℓ,X,r,hℓ,hℓcap,hℓX,
    hXmin,hr,hrℓ,?_⟩

  intro e lam S hNear

  have hDist :
      dist (a18Parameters S) a18P0 ≤ ℓ/2 :=
    hNear.le.trans hrℓ

  have ha :
      |S.a| ≤ ℓ/2 := by

    have H :=
      (dist_pi_le_iff (half_pos hℓ).le).mp
        hDist 0

    simpa [a18Parameters,a18P0,Real.dist_eq]
      using H

  have hPhysical :=
    hBall
      (show a18Parameters S ∈ ball a18P0 r₀
        from hNear.trans_le (min_le_left _ _))

  refine ⟨ha,?_⟩

  intro y hy

  have hs : y/S.b ∈ J := by

    change y/S.b ∈ Icc (-(1-θ)) (1-θ)

    constructor

    · apply (le_div_iff₀ S.b_pos).2
      calc
        -(1-θ)*S.b =
          -(S.b*(1-θ)) := by ring
        _ ≤ y := hy.1

    · apply (div_le_iff₀ S.b_pos).2
      calc
        y ≤ S.b*(1-θ) := hy.2
        _ = (1-θ)*S.b := by ring

  have hY : S.b*(y/S.b) = y := by
    field_simp [S.b_pos.ne']

  simpa [vectorPhase,setHeight,a18Parameters,hY]
    using hPhysical (y/S.b) hs

end
end Nuttall.DeficitII
