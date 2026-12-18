import Nuttall.DeficitIISignedCentralPhase
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.Complex.RealDeriv

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.RightStripPhase
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.PhaseGraphSlope
open scoped Topology

noncomputable section

/-- Extend an existing open-segment cap
to both endpoints by continuity. -/
theorem c25_closed_cap
    (f : ℝ → ℝ)
    (hf : Continuous f)
    {l r L : ℝ}
    (hlr : l < r)
    (hcap : ∀ x ∈ Ioo l r, f x ≤ L)
    {x : ℝ}
    (hx : x ∈ Icc l r) :
    f x ≤ L := by

  have hclosed :
      IsClosed {z : ℝ | f z ≤ L} :=
    isClosed_le hf continuous_const

  have hsub :
      Ioo l r ⊆ {z : ℝ | f z ≤ L} :=
    hcap

  have hx' : x ∈ closure (Ioo l r) := by
    rw [closure_Ioo hlr.ne]
    exact hx

  exact closure_minimal hsub hclosed hx'

/-- The branch guard holds on the WHOLE
closed horizontal segment.

Negative real coordinates use the actual
C23 endpoint cap. Positive coordinates
need no endpoint approximation. -/
theorem c25_segment_guard
    (a b u e xstar D m L K y : ℝ)
    (χ : ℝ → ℝ)
    (he : 0 < e)
    (hm : 0 < m)
    (hL : 0 ≤ L)
    (hK : 0 < K)
    (hxstar : 0 < xstar)
    (hχ : a ≤ χ y)
    (hdepth : m*(b-|y|) ≤ χ y-a)
    (hmove : xstar-a ≤ D*e^3)
    (hbudget :
      L*(D*(1+1/m)) ≤ K^2)
    (hsmall :
      K*e*Real.sqrt e < 2*u)
    (hy : y ∈ Icc (-b) b) :

    let X := correctionX b xstar e χ

    (∀ x ∈ Ioo (χ y) (X y),
      ‖cartPoint x y-cartPoint a b‖ ≤ L ∧
      ‖cartPoint x y-cartPoint a (-b)‖ ≤ L) →

    ∀ x ∈ Icc (χ y) (X y),
      c24BranchGuard a b u (cartPoint x y) := by

  intro X hCaps x hx

  obtain ⟨hright,hstar,_⟩ :=
    c23_middle_geometry
      a b xstar e D m y χ
      he hm hχ hmove hdepth hy

  have hlen : χ y < X y := hright

  by_cases hpos : 0 < x

  · exact Or.inl (by simpa using hpos)

  · right

    have hx0 : x ≤ 0 :=
      le_of_not_gt hpos

    have hxa : a ≤ x :=
      hχ.trans hx.1

    have hxx : x ≤ xstar :=
      hx0.trans hxstar.le

    have hdep :
        m*(b-|y|) ≤ D*e^3 := by
      linarith only [hdepth,hx.1,hxx,hmove]

    have hdep' :
        b-|y| ≤ (D/m)*e^3 := by

      calc
        _ ≤ (D*e^3)/m :=
          (le_div_iff₀ hm).mpr
            (by simpa only [mul_comm] using hdep)
        _ = _ := by ring

    have hA :
        ‖cartPoint x y-cartPoint a b‖ ≤ L := by

      apply c25_closed_cap
        (fun z : ℝ =>
          ‖cartPoint z y-cartPoint a b‖)
        (by unfold cartPoint; fun_prop)
        hlen _ hx

      intro z hz
      exact (hCaps z hz).1

    have hB :
        ‖cartPoint x y-cartPoint a (-b)‖ ≤ L := by

      apply c25_closed_cap
        (fun z : ℝ =>
          ‖cartPoint z y-cartPoint a (-b)‖)
        (by unfold cartPoint; fun_prop)
        hlen _ hx

      intro z hz
      exact (hCaps z hz).2

    have hnear :=
      c23_clipped_tip_distance
        a b xstar e D m x y
        hm hy hxa hxx hmove hdep'

    have hroot :=
      c23_clipped_root_cap
        a b e D m L K (cartPoint x y)
        he hm hL hK hbudget
        hA hB hnear

    exact hroot.trans_lt hsmall

/-- Supply both missing C23 phase inputs
on the entire actual central contour.

The existing physical zero-level graph
and multiplier caps remain unchanged. -/
theorem c25_central_phase_receipt
    (a b u h R lam e xstar D m L K M : ℝ)
    (χ : ℝ → ℝ)

    (he : 0 < e)
    (hu : 0 < u)
    (hh : 0 < h)
    (hb : 0 < b)
    (hR : 0 < R)
    (hm : 0 < m)
    (hL : 0 ≤ L)
    (hK : 0 < K)

    (ha : a = u-h)
    (hb2 : b^2 = 4*u*h)
    (hs : R = u+h)
    (hl : lam = h*(2/R+e))
    (hsolve :
      2/R = 1+e*(Real.log u+1-
        (9/4-2*Real.log 2)))

    (hxstar : 0 < xstar)
    (hmove : xstar-a ≤ D*e^3)
    (hbudget :
      L*(D*(1+1/m)) ≤ K^2)
    (hsmall :
      K*e*Real.sqrt e < 2*u) :

    let X := correctionX b xstar e χ
    let P := boundaryRePhase a b u h R lam e
    let φ := c18LiteralPhi a b u h R lam e χ

    (∀ y ∈ Icc (-b) b,
      a ≤ χ y ∧
      P (χ y) y = 0 ∧
      m*(b-|y|) ≤ χ y-a) →

    (∀ y ∈ Icc (-b) b,
      ∀ x ∈ Ioo (χ y) (X y),
        ‖phaseM u h R e (cartPoint x y)‖ ≤ M ∧
        ‖cartPoint x y-cartPoint a b‖ ≤ L ∧
        ‖cartPoint x y-cartPoint a (-b)‖ ≤ L) →

    -- Exact branch guard, including endpoints.
    (∀ y ∈ Icc (-b) b,
      ∀ x ∈ Icc (χ y) (X y),
        c24BranchGuard a b u
          (cartPoint x y)) ∧

    -- Exact hJet required by C23.
    (∀ y ∈ Icc (-b) b,
      ContinuousOn
        (fun x => P x y)
        (Icc (χ y) (X y)) ∧
      ∀ x ∈ Ioo (χ y) (X y),
        HasDerivAt (fun r => P r y)
          (closedStripRoot a b (cartPoint x y) *
            phaseM u h R e (cartPoint x y)).re x) ∧

    -- Exact hCal required by C23.
    (∀ y ∈ Icc (-b) b,
      (φ (cartPoint (X y) y)).re =
        P (X y) y) := by

  intro X P φ hGraph hCaps

  have hGuard :
      ∀ y ∈ Icc (-b) b,
        ∀ x ∈ Icc (χ y) (X y),
          c24BranchGuard a b u
            (cartPoint x y) := by

    intro y hy

    exact c25_segment_guard
      a b u e xstar D m L K y χ
      he hm hL hK hxstar
      (hGraph y hy).1
      (hGraph y hy).2.2
      hmove hbudget hsmall hy
      (fun x hx => (hCaps y hy x hx).2)

  refine ⟨hGuard,?_,?_⟩

  · intro y hy

    have hχ := (hGraph y hy).1

    refine ⟨?_,?_⟩

    -- Continuity on the closed segment.
    · intro x hx

      have hC :=
        c24_closed_phase_continuous
          (w := cartPoint x y)
          (lam := lam) (e := e)
          hu hh hR ha hb2
          (by simpa using hχ.trans hx.1)
          (by simpa using hy)
          (hGuard y hy x hx)

      have hxy : ContinuousAt (fun z : ℝ => cartPoint z y) x :=
        (horizontal_hasDerivAt y x).continuousAt
      have HD : ContinuousAt
          (fun z : ℝ => closedRightStripPhase a b u h R lam e (cartPoint z y)) x :=
        hC.tendsto.comp hxy.tendsto
      have hr : ContinuousAt Complex.re
          (closedRightStripPhase a b u h R lam e (cartPoint x y)) :=
        Complex.continuous_re.continuousAt
      exact (show ContinuousAt (fun z : ℝ =>
        (closedRightStripPhase a b u h R lam e (cartPoint z y)).re) x from
        hr.tendsto.comp HD.tendsto).continuousWithinAt

    -- Derivative only in the open segment.
    · intro x hx

      have H :=
        c24_closed_phase_hasDerivAt
          (w := cartPoint x y)
          hu hh hR ha hb2 hs hl
          (by simpa using hχ.trans_lt hx.1)
          (by simpa using hy)
          (hGuard y hy x
            (Ioo_subset_Icc_self hx))

      have HD :=
        H.comp x (horizontal_hasDerivAt y x)

      simpa only [
        P,boundaryRePhase,
        Function.comp_def,mul_one,
        Complex.reCLM_apply] using
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt
            x HD

  · intro y hy

    obtain ⟨hχ,_,hdepth⟩ :=
      hGraph y hy

    obtain ⟨hright,hstar,_⟩ :=
      c23_middle_geometry
        a b xstar e D m y χ
        he hm hχ hmove hdepth hy

    have hpos : 0 < X y :=
      hxstar.trans_le hstar

    change
      (c18LiteralPhi a b u h R lam e χ
        (cartPoint (X y) y)).re =
      (closedRightStripPhase a b u h R lam e
        (cartPoint (X y) y)).re

    exact c24_literal_re_calibration
      hu hh hb ha hb2
      (by simpa using hpos)
      (by simpa using hy)
      (by simpa using hχ)
      (by simpa using hright)
      hsolve

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.c25_closed_cap
#print axioms Nuttall.DeficitII.c25_segment_guard
#print axioms Nuttall.DeficitII.c25_central_phase_receipt
