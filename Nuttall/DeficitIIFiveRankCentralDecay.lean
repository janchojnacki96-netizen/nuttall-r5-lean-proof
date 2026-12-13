import Nuttall.DeficitIICentralCombinedCaps
import Nuttall.DeficitIICentralEventualGuards
import Nuttall.DeficitIIFiveRankGeometry
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.RightStripBoundary
open scoped Topology

noncomputable section

/-- Track A: the SAME signed physical graph.

Neither a decay estimate nor a multiplier
bound is assumed here. -/
structure C28GraphData
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ)
    (J m : ℝ) : Prop where

  ends :
    χ (-S.b) = S.a ∧ χ S.b = S.a

  lip :
    ∀ y ∈ Icc (-S.b) S.b,
      ∀ z ∈ Icc (-S.b) S.b,
        |χ y-χ z| ≤ J*|y-z|

  side :
    ∀ y ∈ Icc (-S.b) S.b,
      S.a ≤ χ y

  level :
    ∀ y ∈ Icc (-S.b) S.b,
      boundaryRePhase
        S.a S.b S.u S.h S.R lam e
        (χ y) y = 0

  depth :
    ∀ y ∈ Icc (-S.b) S.b,
      m*(S.b-|y|) ≤ χ y-S.a

/-- Track D: cubic room of the actual
correction vertical. -/
structure C28SaddleRoom
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (xstar c D : ℝ) : Prop where

  lower :
    c*e^3 ≤ xstar

  shift :
    xstar-S.a ≤ D*e^3

/-- Literal central decay, on the original
correctionPoint with epsilon^6. -/
def c28CentralDecay
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ)
    (xstar k : ℝ) : Prop :=
  ∀ y ∈ Icc (-S.b) S.b,

    (c13Action e
      (c18LiteralPhi
        S.a S.b S.u S.h S.R lam e χ)
      (correctionPoint S.b xstar e χ y)).re ≤

      -k*e^4

/-- C27 supplies every scalar smallness guard.
C26c supplies the actual central decay. -/
theorem c28_decay_from_guards
    {e lam A c D J m η δ K : ℝ}
    (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ)
    (xstar : ℝ)

    (G : C27ScalarGuards
      A c D J m η δ K e)

    (hc : 0 < c)
    (hD : 0 ≤ D)
    (hJ : 0 ≤ J)
    (hm : 0 < m)
    (hη : 0 < η)
    (hδ : 0 < δ)
    (hK : 0 < K)

    (hδu : δ ≤ 1/2)
    (hδdepth : 2*δ ≤ m*η)

    (hroot :
      (D+6*J+7)*(D*(1+1/m)) ≤ K^2)

    (ha : |S.a| ≤ A*e^3)

    (hA : C28GraphData S χ J m)
    (hDroom : C28SaddleRoom S xstar c D) :

    c28CentralDecay S χ xstar
      (c*Real.log 2) := by

  obtain ⟨hbudget,hbranch⟩ :=
    c27_actual_saddle_guards S G ha

  have hGraph :
      ∀ y ∈ Icc (-S.b) S.b,

        S.a ≤ χ y ∧

        boundaryRePhase
          S.a S.b S.u S.h S.R lam e
          (χ y) y = 0 ∧

        m*(S.b-|y|) ≤ χ y-S.a := by

    intro y hy

    exact ⟨hA.side y hy,
      hA.level y hy,
      hA.depth y hy⟩

  have H :=
    c26_physical_central_decay
      S χ xstar c D J m η δ K

      G.eps_pos G.eps_le_one hbudget

      hc hD hJ hm hη hK

      hδ hδu hδdepth G.central

      hDroom.lower hDroom.shift G.collars

      hA.ends hA.lip hGraph

      hroot hbranch G.shift G.clip

  have hk :
      (2*Real.log 2)*c/2 =
        c*Real.log 2 := by ring

  simpa only [c28CentralDecay,hk] using H

/-- Canonical physical W.

The value at q = 0 is irrelevant.
At every positive q this is the exact
physical Lambert coordinate. -/
def c28PhysicalW (t₀ : ℝ) (q : ℕ) : ℝ :=
  if hq : 0 < q then
    tempoPhysicalW q hq t₀
  else 1

/-- One common constant and one common threshold
for all five literal ranks, their predecessors,
and all points of all admissible tuning windows.

The graph and saddle inputs remain explicit,
independently for each member of the pair. -/
theorem eventually_c28_five_rank_decay
    (t₀ U C κ c D J m : ℝ)

    (ht₀ : 0 < t₀)
    (hU : 0 ≤ U)

    -- Existing A16 common-line inputs.
    (hC : 128 ≤ C)
    (hκ : 0 < κ)

    -- Fixed physical geometry/saddle constants.
    (hc : 0 < c)
    (hD : 0 ≤ D)
    (hJ : 0 ≤ J)
    (hm : 0 < m) :

    ∃ k > 0,
      k = c*Real.log 2 ∧

      ∃ Q : ℕ,
        ∀ q : ℕ, Q ≤ q →

        ∀ (hq : 0 < q)
          (j : Fin 5) (ec e : ℝ),

          let e₀ := tempoPhysicalEps q hq t₀

          |ec-e₀| ≤ U*e₀^3 →

          e ∈ Icc
            (ec-10/(q:ℝ))
            (ec+10/(q:ℝ)) →

          let W := c28PhysicalW t₀
          let p :=
            tempoCandidateRank
              W (tempoA16U W) q j.val

          2 ≤ p ∧ 0 < e ∧

          ∃ (S :
              TempoA16Saddle e
                ((p:ℝ)/(q:ℝ)))
            (T :
              TempoA16Saddle e
                (((p-1:ℕ):ℝ)/(q:ℝ))),

            -- Keep the actual adjacent pair.
            0 ≤ T.a-S.a ∧
            T.a-S.a ≤ 9/(q:ℝ) ∧

            |S.a| ≤ (tempoA16Band U+1)*e^3 ∧
            |T.a| ≤ (tempoA16Band U+1)*e^3 ∧

            -- Rank p.
            (∀ (χ : ℝ → ℝ) (xstar : ℝ),
              C28GraphData S χ J m →
              C28SaddleRoom S xstar c D →
              c28CentralDecay S χ xstar k) ∧

            -- Rank p-1, independently.
            (∀ (χ : ℝ → ℝ) (xstar : ℝ),
              C28GraphData T χ J m →
              C28SaddleRoom T xstar c D →
              c28CentralDecay T χ xstar k) := by

  let A : ℝ := tempoA16Band U+1
  let W : ℕ → ℝ := c28PhysicalW t₀

  have hA16L : 0 ≤ tempoA16L := by
    unfold tempoA16L
    positivity

  have hA : 0 ≤ A := by
    unfold A tempoA16Band
    positivity

  have hW :
      ∀ᶠ q : ℕ in atTop,
        ∀ hq : 0 < q,
          W q = tempoPhysicalW q hq t₀ :=
    Eventually.of_forall (fun q hq => by
      simp [W,c28PhysicalW,hq])

  -- Choose scalar constants ONCE.
  obtain ⟨η,hη,δ,hδ,K,hK,
    hδu,hδdepth,hroot,hGuards⟩ :=

    eventually_c27_caps_guards
      t₀ U A c D J m
      ht₀ hU hA hc hD hJ hm

  have hk : 0 < c*Real.log 2 :=
    mul_pos hc
      (Real.log_pos
        (by norm_num : (1:ℝ) < 2))

  refine ⟨c*Real.log 2,hk,rfl,?_⟩

  -- Extract one common threshold only
  -- after joining the two actual tails.
  apply Filter.eventually_atTop.mp

  filter_upwards [
    hGuards,
    eventually_tempoA16_fiveRank_geometry
      t₀ U C κ ht₀ hU hC hκ W hW]
    with q HG HA

  intro hq j ec e e₀ hcenter hwin W' p

  have G :=
    HG hq ec e hcenter hwin

  obtain ⟨hp,he,he1,ht,hrel,hE,hD',
    hd,hx,hline,h128,hroom,h9,
    S,T,hSa,hST0,hST9,hSb,hTb⟩ :=

    HA hq j ec e hcenter hwin

  refine ⟨hp,he,S,T,
    hST0,hST9,hSb,hTb,?_,?_⟩

  · intro χ xstar hGraph hRoom

    exact c28_decay_from_guards
      S χ xstar G
      hc hD hJ hm hη hδ hK
      hδu hδdepth hroot hSb
      hGraph hRoom

  · intro χ xstar hGraph hRoom

    exact c28_decay_from_guards
      T χ xstar G
      hc hD hJ hm hη hδ hK
      hδu hδdepth hroot hTb
      hGraph hRoom

end
end Nuttall.DeficitII
