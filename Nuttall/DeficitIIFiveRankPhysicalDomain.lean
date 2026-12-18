import Nuttall.DeficitIISignedCutClearanceDepth
import Nuttall.DeficitIISignedContourAdapter
import Nuttall.DeficitIICentralParameterLimit
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.RightStripBoundary
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- All receipts concern the SAME actual
    physical cut from A43. -/
structure A44PhysicalCutData
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (f : ℝ → ℝ)
    (δ m X J d U : ℝ) : Prop where

  ends :
    f (-S.b) = S.a ∧ f S.b = S.a

  cont :
    ContinuousOn f (Icc (-S.b) S.b)

  clearance_le_height :
    δ ≤ S.b

  geometry :
    PhysicalCutGeometry
      S.a δ (X+3) (curvedCut S.b f)

  lip :
    ∀ x ∈ Icc (-S.b) S.b,
      ∀ y ∈ Icc (-S.b) S.b,
        |f y-f x| ≤ J*|y-x|

  level_depth :
    ∀ y ∈ Icc (-S.b) S.b,

      f y ∈ Icc S.a X ∧

      boundaryRePhase
        S.a S.b S.u S.h S.R lam e
        (f y) y = 0 ∧

      m*(S.b-|y|) ≤ f y-S.a

  tube_domain :
    physicalCutTube
      (curvedCut S.b f) (U*e^8)
      ⊆ firstModeLogDomain d

  source_domain :
    ∀ z ∈ range
        (physicalMomentPoint S.a S.b f),

      ∀ w ∈ closedBall z (U*e^8),
        w ∈ firstModeLogDomain d

/-- One uniform threshold for all five ranks,
    their predecessors, and the complete
    physical tuning windows.

    A16 supplies the actual saddle pair.
    A18 places both in the A43 neighborhood.
    A43 supplies the actual signed cuts.
    A17 supplies their logarithmic domains.

    No independently chosen geometry. -/
abbrev A44FiveRankDomainReceipt
    (regular : Bool) (t₀ M c κ U : ℝ) (W : ℕ → ℝ) : Prop :=

    ∃ δ > 0, ∃ m > 0,
    ∃ X > 0, ∃ J > 0,

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q)
        (j : Fin 5) (ec e : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |ec-e₀| ≤ M*e₀^3 →

        e ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        let p :=
          tempoCandidateRank W
            (tempoA16U W) q j.val

        let t := tempoPhysicalTime q e
        let d := 4*(q:ℝ)*e
        let x₀ := c/d

        -- Retain the actual A16 data.

        2 ≤ p ∧
        0 < e ∧ e ≤ 1 ∧ 0 < t ∧

        |e/e₀-1| ≤ (M+1)*e₀^2 ∧

        tempoCommonEps q hq t = e ∧
        tempoCommonD q hq t = d ∧

        0 < d ∧ 0 < x₀ ∧

        tempoCommonD q hq t*x₀ = c ∧
        128 ≤ tempoCommonD q hq t*x₀ ∧

        x₀ ≤ κ*e^3 ∧
        9 ≤ (q:ℝ)*e^3 ∧

        ∃ (S : TempoA16Saddle e
                ((p:ℝ)/(q:ℝ)))

          (T : TempoA16Saddle e
                (((p-1:ℕ):ℝ)/(q:ℝ))),

          |S.a| ≤ tempoA16Band M*e^3 ∧

          0 ≤ T.a-S.a ∧
          T.a-S.a ≤ 9/(q:ℝ) ∧

          |S.a| ≤ (tempoA16Band M+1)*e^3 ∧
          |T.a| ≤ (tempoA16Band M+1)*e^3 ∧

          -- Actual cuts for the SAME pair.

          ∃ fS fT : ℝ → ℝ,

            D68CutTail regular S.b fS
              (A44PhysicalCutData S fS δ m X J d U) ∧

            D68CutTail regular T.b fT
              (A44PhysicalCutData T fT δ m X J d U)

theorem eventually_a44_actual_five_rank_domain_core (regular : Bool)
    (t₀ M c κ U : ℝ)
    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hc : 128 ≤ c)
    (hκ : 0 < κ)
    (hU : 0 < U)

    (W : ℕ → ℝ)
    (hW : ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,
        W q = tempoPhysicalW q hq t₀) :
    A44FiveRankDomainReceipt regular t₀ M c κ U W := by

  -- A43: select the physical constants ONCE.

  obtain ⟨δ,hδ,m,hm,X,hX,J,hJ,ρ,hρ,hCut⟩ :=
    a43_uniform_signed_cut_clearance_depth_regular

  let A := tempoA16Band M+1

  let P := 3*tempoA16L+A+3

  have hA16L : 0 ≤ tempoA16L := by
    unfold tempoA16L
    positivity

  have hA : 0 ≤ A := by
    unfold A tempoA16Band
    positivity

  have hP : 0 < P := by
    unfold P
    linarith only [hA16L,hA]

  have hSmall₀ : 0 < ρ/(2*P) :=
    div_pos hρ
      (mul_pos (by norm_num) hP)

  refine ⟨δ,hδ,m,hm,X,hX,J,hJ,?_⟩

  -- Intersect the actual uniform tails.
  -- No threshold depends on j or the sign of a.

  filter_upwards [

    eventually_tempoA16_fiveRank_geometry
      t₀ M c κ ht₀ hM hc hκ W hW,

    eventually_a17_window_guards
      t₀ M A U δ
      ht₀ hM hA hU hδ,

    eventually_tempo_tuning_parameter_guards
      t₀ M c κ (1/2)
      ht₀ hM hc hκ (by norm_num),

    eventually_tempo_physicalEps_small
      t₀ hSmall₀

    ] with q HA HG H15 Hsmall

  intro hq j ec e e₀ hcenter hwin p t d x₀

  -- A16: the actual adjacent pair.

  obtain ⟨hp,he,he1,ht,hrel,hE,hD,
    hd,hx,hline,h128,hroom,h9,
    S,T,hSa,hST0,hST9,hSb,hTb⟩ :=

    HA hq j ec e hcenter hwin

  -- A17: scalar guards for the same d
  -- and the same physical epsilon.

  obtain ⟨_,_,_,hBudget,hRadius,
    hRoom,hLarge⟩ :=
    HG hq ec e hcenter hwin

  -- The complete tuning window approaches
  -- the reference parameter vector.

  obtain ⟨_,_,_,_,_,_,hUpper,_,_⟩ :=
    H15 hq ec e hcenter hwin

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  have hRatio :=
    (div_le_iff₀ he₀).mp hUpper

  have hEsmall : e ≤ 2*e₀ := by
    linarith only [hRatio,he₀]

  have hNearBudget : P*e < ρ := by

    calc
      P*e ≤ P*(2*e₀) :=
        mul_le_mul_of_nonneg_left
          hEsmall hP.le

      _ = e₀*(2*P) := by ring

      _ < ρ :=
        (lt_div_iff₀
          (mul_pos (by norm_num) hP)).mp
          (Hsmall hq)

  -- Apply the SAME producer to any member
  -- of the actual adjacent pair.

  have hOne {lam : ℝ}
      (R : TempoA16Saddle e lam)
      (ha : |R.a| ≤ A*e^3) :

      ∃ f : ℝ → ℝ,
        D68CutTail regular R.b f (A44PhysicalCutData R f δ m X J d U) := by

    have hbudget : 384*|R.a| ≤ e :=
      a17_vertical_budget he ha hBudget

    -- A18: literal signed parameter distance.

    have hDist :
        dist (a18Parameters R) a18P0 ≤
          P*e :=
      a18_saddle_dist_le
        R he.le he1 hA ha

    have hNear :
        dist (a18Parameters R) a18P0 < ρ :=
      hDist.trans_lt hNearBudget

    -- A43: choose the actual physical cut.

    obtain ⟨hδb,f,hends,hCont,
      hGeom,hLip,hLevel,hEven,hDeriv⟩ :=
      hCut R he.le he1 hbudget hNear

    -- A17: domain on EXACTLY this f.

    obtain ⟨hTube,hSource⟩ :=
      a17_firstMode_domains
        (C:=A) (T:=U)
        hGeom hends hδb hd he hU ha
        hRadius hRoom hLarge

    have hBase : A44PhysicalCutData R f δ m X J d U :=
      ⟨hends,hCont,hδb,hGeom,hLip,hLevel,hTube,hSource⟩
    refine ⟨f,?_⟩
    cases regular
    · exact hBase
    · exact ⟨hBase,hEven,hDeriv⟩

  -- Both ranks receive the common constants.

  obtain ⟨fS,hFS⟩ := hOne S hSb
  obtain ⟨fT,hFT⟩ := hOne T hTb

  exact ⟨hp,he,he1,ht,hrel,hE,hD,
    hd,hx,hline,h128,hroom,h9,
    S,T,hSa,hST0,hST9,hSb,hTb,
    fS,fT,hFS,hFT⟩

theorem eventually_a44_actual_five_rank_domain
    (t₀ M c κ U : ℝ)
    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hc : 128 ≤ c)
    (hκ : 0 < κ)
    (hU : 0 < U)

    (W : ℕ → ℝ)
    (hW : ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,
        W q = tempoPhysicalW q hq t₀) :
    ∃ δ > 0, ∃ m > 0,
    ∃ X > 0, ∃ J > 0,

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q)
        (j : Fin 5) (ec e : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |ec-e₀| ≤ M*e₀^3 →

        e ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        let p :=
          tempoCandidateRank W
            (tempoA16U W) q j.val

        let t := tempoPhysicalTime q e
        let d := 4*(q:ℝ)*e
        let x₀ := c/d

        -- Retain the actual A16 data.

        2 ≤ p ∧
        0 < e ∧ e ≤ 1 ∧ 0 < t ∧

        |e/e₀-1| ≤ (M+1)*e₀^2 ∧

        tempoCommonEps q hq t = e ∧
        tempoCommonD q hq t = d ∧

        0 < d ∧ 0 < x₀ ∧

        tempoCommonD q hq t*x₀ = c ∧
        128 ≤ tempoCommonD q hq t*x₀ ∧

        x₀ ≤ κ*e^3 ∧
        9 ≤ (q:ℝ)*e^3 ∧

        ∃ (S : TempoA16Saddle e
                ((p:ℝ)/(q:ℝ)))

          (T : TempoA16Saddle e
                (((p-1:ℕ):ℝ)/(q:ℝ))),

          |S.a| ≤ tempoA16Band M*e^3 ∧

          0 ≤ T.a-S.a ∧
          T.a-S.a ≤ 9/(q:ℝ) ∧

          |S.a| ≤ (tempoA16Band M+1)*e^3 ∧
          |T.a| ≤ (tempoA16Band M+1)*e^3 ∧

          -- Actual cuts for the SAME pair.

          ∃ fS fT : ℝ → ℝ,

            A44PhysicalCutData
              S fS δ m X J d U ∧

            A44PhysicalCutData
              T fT δ m X J d U :=
  eventually_a44_actual_five_rank_domain_core false t₀ M c κ U ht₀ hM hc hκ hU W hW

theorem eventually_a44_actual_five_rank_domain_regular
    (t₀ M c κ U : ℝ)
    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hc : 128 ≤ c)
    (hκ : 0 < κ)
    (hU : 0 < U)

    (W : ℕ → ℝ)
    (hW : ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,
        W q = tempoPhysicalW q hq t₀) :
    A44FiveRankDomainReceipt true t₀ M c κ U W :=
  eventually_a44_actual_five_rank_domain_core true t₀ M c κ U ht₀ hM hc hκ hU W hW

end
end Nuttall.DeficitII
