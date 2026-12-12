import Nuttall.DeficitIBranchCompatibility
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Nuttall.DeficitI.TruncatedDeformation

open Complex Set MeasureTheory
open Nuttall.DeficitI.BranchCompatibility
open scoped Interval

noncomputable section

def cartPoint (x y : ℝ) : ℂ :=
  (x : ℂ) + Complex.I * (y : ℂ)

@[simp] theorem cartPoint_re (x y : ℝ) :
    (cartPoint x y).re = x := by
  simp [cartPoint, Complex.mul_re]

@[simp] theorem cartPoint_im (x y : ℝ) :
    (cartPoint x y).im = y := by
  simp [cartPoint, Complex.mul_im]

/-- Every point of the truncated band
lies in the domain and stays away from w. -/
theorem cutPoint_domain_gap
    {b M σ x y : ℝ} {w : ℂ}
    (hσ : 0 < σ)
    (hM : M+σ ≤ w.re)
    (hx : x ≤ M)
    (hy : y ∈ Ioo (-b) b) :
    cartPoint x y ∈ deformationDomain b w ∧
      σ ≤ ‖cartPoint x y-w‖ := by
  have hp : x < w.re := by linarith
  constructor
  · change
      (cartPoint x y).im ∈ Ioo (-b) b ∧
        (cartPoint x y).re < w.re
    rw [cartPoint_im, cartPoint_re]
    exact ⟨hy, hp⟩
  · calc
      σ ≤ (w-cartPoint x y).re := by
        rw [Complex.sub_re, cartPoint_re]
        linarith
      _ ≤ ‖w-cartPoint x y‖ :=
        Complex.re_le_norm _
      _ = _ := norm_sub_rev _ _

private theorem cast_hasDerivAt (y : ℝ) :
    HasDerivAt
      (fun t : ℝ => (t : ℂ)) (1 : ℂ) y := by
  simpa using (hasDerivAt_id y).ofReal_comp

theorem graph_hasDerivAt
    {χ : ℝ → ℝ} {d y : ℝ}
    (hd : HasDerivAt χ d y) :
    HasDerivAt
      (fun t => cartPoint (χ t) t)
      ((d : ℂ)+Complex.I) y := by
  have H :=
    (cast_hasDerivAt y).const_mul Complex.I
  rw [mul_one] at H
  change HasDerivAt ((fun t : ℝ => (χ t : ℂ)) + (fun t : ℝ => Complex.I * (t : ℂ))) ((d : ℂ) + Complex.I) y
  exact hd.ofReal_comp.add H

theorem vertical_hasDerivAt (a y : ℝ) :
    HasDerivAt (cartPoint a) Complex.I y := by
  have H :=
    (cast_hasDerivAt y).const_mul Complex.I
  rw [mul_one] at H
  change HasDerivAt (fun t : ℝ => (a : ℂ) + Complex.I * (t : ℂ)) Complex.I y
  exact H.const_add (a : ℂ)

theorem horizontal_hasDerivAt (y x : ℝ) :
    HasDerivAt
      (fun t => cartPoint t y) (1 : ℂ) x := by
  simpa [cartPoint] using
    (cast_hasDerivAt x).add_const
      (Complex.I*(y : ℂ))

/-- FTC for a truncated path.
Integrability is derived from continuity,
not assumed at the branch endpoints. -/
theorem truncated_path_FTC
    {a b lo hi : ℝ} {w : ℂ}
    {F : ℂ → ℂ} {γ γ' : ℝ → ℂ}
    (hF : ∀ z ∈ deformationDomain b w,
      HasDerivAt F
        (deformationKernel a b w z) z)
    (hγ : ∀ t ∈ uIcc lo hi,
      γ t ∈ deformationDomain b w)
    (hd : ∀ t ∈ uIcc lo hi,
      HasDerivAt γ (γ' t) t)
    (hc : ContinuousOn γ' (uIcc lo hi)) :
    IntervalIntegrable
      (fun t => deformationKernel a b w (γ t) *
        γ' t) volume lo hi ∧
    (∫ t in lo..hi,
      deformationKernel a b w (γ t)*γ' t) =
        F (γ hi)-F (γ lo) := by
  have hcomp : ContinuousOn
      (fun t => deformationKernel a b w (γ t))
      (uIcc lo hi) := by
    intro t ht
    exact ((deformationKernel_diff
      (hγ t ht)).continuousAt.comp
      (hd t ht).continuousAt).continuousWithinAt

  have hi' : IntervalIntegrable
      (fun t => deformationKernel a b w (γ t) *
        γ' t) volume lo hi :=
    (hcomp.mul hc).intervalIntegrable

  refine ⟨hi', ?_⟩
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => F (γ t)) _ hi'
  intro t ht
  exact (hF (γ t) (hγ t ht)).comp t (hd t ht)

/-- Exact cancellation on the four truncated paths:
K upwards, top connector leftwards,
vertical downwards, bottom connector rightwards. -/
theorem four_cut_paths
    {a b M σ δ : ℝ} {w : ℂ}
    {χ χ' : ℝ → ℝ}
    (hδ : 0 < δ)
    (hδb : δ < b)
    (hσ : 0 < σ)
    (hM : M+σ ≤ w.re)
    (hχ : ∀ y ∈ Icc (-b+δ) (b-δ),
      a ≤ χ y ∧ χ y ≤ M)
    (hd : ∀ y ∈ Icc (-b+δ) (b-δ),
      HasDerivAt χ (χ' y) y)
    (hc : ContinuousOn χ'
      (Icc (-b+δ) (b-δ))) :
    let lo := -b+δ
    let hi := b-δ
    let G := deformationKernel a b w
    (∫ y in lo..hi,
      G (cartPoint (χ y) y) *
        ((χ' y : ℂ)+Complex.I)) +
    (∫ x in χ hi..a, G (cartPoint x hi)) -
    (∫ y in lo..hi,
      G (cartPoint a y)*Complex.I) +
    (∫ x in a..χ lo, G (cartPoint x lo)) = 0 := by

  intro lo hi G

  have hab : lo ≤ hi := by
    dsimp [lo, hi]
    linarith

  have hlo : -b < lo := by
    dsimp [lo]
    linarith

  have hhi : hi < b := by
    dsimp [hi]
    linarith

  have hL : lo ∈ Icc lo hi := ⟨le_rfl, hab⟩
  have hH : hi ∈ Icc lo hi := ⟨hab, le_rfl⟩

  have haM : a ≤ M :=
    (hχ lo hL).1.trans (hχ lo hL).2

  have hbox (x : ℝ) (hx : x ≤ M)
      (y : ℝ) (hy : y ∈ Icc lo hi) :
      cartPoint x y ∈ deformationDomain b w ∧
        σ ≤ ‖cartPoint x y-w‖ :=
    cutPoint_domain_gap hσ hM hx
      ⟨hlo.trans_le hy.1, hy.2.trans_lt hhi⟩

  -- K, upwards.
  have hK : ∀ y ∈ uIcc lo hi,
      cartPoint (χ y) y ∈
        deformationDomain b w := by
    intro y hy
    rw [uIcc_of_le hab] at hy
    exact (hbox (χ y) (hχ y hy).2 y hy).1

  -- Vertical, upwards; its integral is subtracted.
  have hV : ∀ y ∈ uIcc lo hi,
      cartPoint a y ∈
        deformationDomain b w := by
    intro y hy
    rw [uIcc_of_le hab] at hy
    exact (hbox a haM y hy).1

  -- Upper connector: χ(hi) -> a.
  have hTop : ∀ x ∈ uIcc (χ hi) a,
      cartPoint x hi ∈
        deformationDomain b w := by
    intro x hx
    rw [uIcc_of_ge (hχ hi hH).1] at hx
    exact (hbox x
      (hx.2.trans (hχ hi hH).2) hi hH).1

  -- Lower connector: a -> χ(lo).
  have hBot : ∀ x ∈ uIcc a (χ lo),
      cartPoint x lo ∈
        deformationDomain b w := by
    intro x hx
    rw [uIcc_of_le (hχ lo hL).1] at hx
    exact (hbox x
      (hx.2.trans (hχ lo hL).2) lo hL).1

  obtain ⟨F, hF⟩ :=
    deformationKernel_primitive a b w

  have hKd : ∀ y ∈ uIcc lo hi,
      HasDerivAt
        (fun t => cartPoint (χ t) t)
        ((χ' y : ℂ)+Complex.I) y := by
    intro y hy
    rw [uIcc_of_le hab] at hy
    exact graph_hasDerivAt (hd y hy)

  have hKc : ContinuousOn
      (fun y => (χ' y : ℂ)+Complex.I)
      (uIcc lo hi) := by
    rw [uIcc_of_le hab]
    exact
      (Complex.continuous_ofReal.comp_continuousOn'
        hc).add continuousOn_const

  have IK := truncated_path_FTC
    hF hK hKd hKc

  have IV := truncated_path_FTC
    (γ := cartPoint a)
    (γ' := fun _ => Complex.I)
    hF hV
    (fun y _ => vertical_hasDerivAt a y)
    continuousOn_const

  have IT := truncated_path_FTC
    (γ := fun x => cartPoint x hi)
    (γ' := fun _ => (1 : ℂ))
    hF hTop
    (fun x _ => horizontal_hasDerivAt hi x)
    continuousOn_const

  have IB := truncated_path_FTC
    (γ := fun x => cartPoint x lo)
    (γ' := fun _ => (1 : ℂ))
    hF hBot
    (fun x _ => horizontal_hasDerivAt lo x)
    continuousOn_const

  simp only [mul_one] at IT IB

  rw [IK.2, IT.2, IV.2, IB.2]
  ring

#print axioms cutPoint_domain_gap
#print axioms truncated_path_FTC
#print axioms four_cut_paths

end

end Nuttall.DeficitI.TruncatedDeformation
