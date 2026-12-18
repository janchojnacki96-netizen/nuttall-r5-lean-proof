import Nuttall.DeficitIISzegoExact
import Nuttall.DeficitIISaddlePrefactorGerm
import Nuttall.DeficitIISaddleCommonPhase
import Nuttall.DeficitIIJointRadial
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.SzegoRegularizedTrace
open scoped Topology

noncomputable section

def d17Hs (x : TempoJointSpace) : ℂ :=
  tempoJointH (c18Square x)

def d17Ht (x : TempoJointSpace) : ℂ :=
  jointDt tempoJointH (c18Square x)

def d17F (x : TempoJointSpace) : ℂ :=
  Complex.exp ((7/4 : ℂ) *
    (Complex.log (c18JointW x) -
      Complex.log (x.1 2) -
      2*Complex.log (1-c18JointSheet 1 x)))

def d17G (B : ℝ) (x : TempoJointSpace) : ℂ :=
  x.1 1 * d17Hs x ^ 2 /
    (2*(B : ℂ)^2*(2*x.1 1+x.2^2))

def d17Q (B : ℝ) (x : TempoJointSpace) : ℂ :=
  (d17Hs x ^ 2 +
    2*x.2^2*d17Hs x*d17Ht x) /
      (2*I*(B : ℂ))

def d17P (B : ℝ) (x : TempoJointSpace) : ℂ :=
  tempoPrefactorRegular
    (d17F x) (d17G B x) (d17Q B x)

/-- The actual D13 multiplier and C18 sheet
produce the three regular analytic factors.

X is the common physical parameter germ,
including the selected small saddle coordinate. -/
theorem d17_prefactor_germ
    (B : ℝ) (hB : 0 < B)
    (X : TempoParam → TempoJointSpace)
    (p0 : TempoParam)
    (hX : AnalyticAt ℝ X p0)
    (hX0 : X p0 = tempoJointBase) :
    AnalyticAt ℝ (fun p => d17P B (X p)) p0 ∧
    d17P B (X p0) =
      1/(4*(B : ℂ)^2 *
        tempoPrefactorRoot
          (4*(Real.pi : ℂ) *
            (-I/(2*(B : ℂ))))) ∧
    d17P B (X p0) ≠ 0 := by

  have hp (j : Fin 7) :
      AnalyticAt ℂ
        (fun x : TempoJointSpace => x.1 j)
        tempoJointBase :=
    (((ContinuousLinearMap.proj j :
        TempoJointParams →L[ℂ] ℂ)).comp
        (ContinuousLinearMap.fst ℂ
          TempoJointParams ℂ)).analyticAt _

  have hz :
      AnalyticAt ℂ
        (fun x : TempoJointSpace => x.2)
        tempoJointBase :=
    analyticAt_snd

  have hsq :
      AnalyticAt ℂ c18Square tempoJointBase :=
    analyticAt_fst.prod (hz.pow 2)

  have hsq0 :
      c18Square tempoJointBase = tempoJointBase := by
    simp [c18Square,tempoJointBase]

  have hHs :
      AnalyticAt ℂ d17Hs tempoJointBase := by
    have H :
        AnalyticAt ℂ tempoJointH
          (c18Square tempoJointBase) := by
      rw [hsq0]
      exact tempoJointH_analytic

    change AnalyticAt ℂ
      (tempoJointH ∘ c18Square) tempoJointBase

    exact H.comp hsq

  have hHt :
      AnalyticAt ℂ d17Ht tempoJointBase := by
    have H :
        AnalyticAt ℂ (jointDt tempoJointH)
          (c18Square tempoJointBase) := by
      rw [hsq0]
      exact jointDt_analytic _ _ tempoJointH_analytic

    change AnalyticAt ℂ
      ((jointDt tempoJointH) ∘ c18Square)
      tempoJointBase

    exact H.comp hsq

  have hW :
      AnalyticAt ℂ c18JointW tempoJointBase := by
    unfold c18JointW tempoJointW c18Square
    exact ((hp 0).add
      ((hp 1).mul analyticAt_const)).add
        (analyticAt_const.mul (hz.pow 2))

  have hW0 :
      c18JointW tempoJointBase = 2*I := by
    norm_num [c18JointW,tempoJointW,
      c18Square,tempoJointBase]

  have hV :=
    c18_joint_analytic.2.2 (1 : ℂ)

  have hV0 :
      c18JointSheet 1 tempoJointBase = -I := by
    norm_num [c18JointSheet,c18JointW,
      c18JointT,c18Square,tempoJointW,
      tempoJointBase] <;> ring

  have hWslit :
      c18JointW tempoJointBase ∈ slitPlane := by
    rw [hW0]
    exact mem_slitPlane_iff.mpr
      (Or.inr (by simp [Complex.mul_im]))

  have huslit :
      tempoJointBase.1 2 ∈ slitPlane := by
    simp [tempoJointBase]

  have hvslit :
      1-c18JointSheet 1 tempoJointBase ∈ slitPlane := by
    rw [hV0]
    exact mem_slitPlane_iff.mpr
      (Or.inl (by simp))

  have hLogV :
      AnalyticAt ℂ
        (fun x => Complex.log (1-c18JointSheet 1 x))
        tempoJointBase :=
    (analyticAt_const.sub hV).clog hvslit

  have hFa :
      AnalyticAt ℂ d17F tempoJointBase := by
    unfold d17F
    exact analyticAt_cexp.comp
      (analyticAt_const.mul
        (((hW.clog hWslit).sub
          ((hp 2).clog huslit)).sub
            (analyticAt_const.mul hLogV)))

  have hBc : (B : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hB.ne'

  have hdenG :
      AnalyticAt ℂ
        (fun x : TempoJointSpace =>
          2*(B : ℂ)^2*(2*x.1 1+x.2^2))
        tempoJointBase :=
    analyticAt_const.mul
      ((analyticAt_const.mul (hp 1)).add (hz.pow 2))

  have hdenG0 :
      2*(B : ℂ)^2 *
        (2*tempoJointBase.1 1+tempoJointBase.2^2)
          ≠ 0 := by
    norm_num [tempoJointBase,hBc]

  have hGa :
      AnalyticAt ℂ (d17G B) tempoJointBase := by
    unfold d17G
    exact ((hp 1).mul (hHs.pow 2)).div hdenG hdenG0

  have hQa :
      AnalyticAt ℂ (d17Q B) tempoJointBase := by
    unfold d17Q
    exact ((hHs.pow 2).add
      (((analyticAt_const.mul (hz.pow 2)).mul
        hHs).mul hHt)).div_const

  -- Exact central multiplier value from D9/D13.
  have hsqrt : Real.sqrt (2*(2 : ℝ)) = 2 := by
    rw [show (2 : ℝ)*2 = 2^2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

  have hH0 : tempoJointH tempoJointBase = 1 := by
    have H := tempoJointH_literal 0 2 1 1 2 0 0
    rw [tempoSaddleH_limit_value] at H
    simpa [tempoJointBase,hsqrt] using H

  have hHs0 : d17Hs tempoJointBase = 1 := by
    simp only [d17Hs,hsq0,hH0]

  have hF0 : d17F tempoJointBase = 1 := by
    unfold d17F
    rw [hW0,hV0]
    simpa [tempoJointBase] using
      tempoPrefactor_szegoRatio_base

  have hG0 :
      d17G B tempoJointBase =
        1/(4*(B : ℂ)^2) := by
    rw [d17G, hHs0]
    norm_num [tempoJointBase] <;>
      field_simp [hBc] <;> ring

  have hQ0 :
      d17Q B tempoJointBase =
        -I/(2*(B : ℂ)) := by
    rw [d17Q, hHs0]
    norm_num [tempoJointBase] <;>
      field_simp [hBc, Complex.I_ne_zero] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring

  -- Pull the common complex germ back to the
  -- actual two-dimensional real parameter space.
  have pull {f : TempoJointSpace → ℂ}
      (hf : AnalyticAt ℂ f tempoJointBase) :
      AnalyticAt ℝ (fun p => f (X p)) p0 := by

    have ha : AnalyticAt ℂ f (X p0) := by
      rw [hX0]
      exact hf

    exact (ha.restrictScalars (𝕜 := ℝ)).comp hX

  exact tempoPrefactor_regular_germ B hB
    (pull hFa) (pull hGa) (pull hQa)
    (hX0 ▸ hF0)
    (hX0 ▸ hG0)
    (hX0 ▸ hQ0)

/-- D13's joint partial derivative is exactly
the derivative of the literal physical multiplier
with the six physical parameters frozen. -/
private theorem d17Ht_literal
    (a b u h R e : ℝ) (z : ℂ)
    (hH : AnalyticAt ℂ tempoJointH
      (c18Params a b u h R e,z^2)) :
    d17Ht (c18Params a b u h R e,z) =
      deriv (tempoSaddleH a b u h R e) (z^2) := by

  let p := c18Params a b u h R e

  have hpath :
      HasDerivAt
        (fun t : ℂ => (p,t))
        (0,1) (z^2) :=
    (hasDerivAt_const (z^2) p).prodMk
      (hasDerivAt_id' (z^2))

  have H :=
    hH.differentiableAt.hasFDerivAt.comp_hasDerivAt
      (z^2) hpath

  have heq :
      (fun t : ℂ => tempoJointH (p,t)) =
        tempoSaddleH a b u h R e :=
    funext (tempoJointH_literal a b u h R e)

  change HasDerivAt
    (fun t : ℂ => tempoJointH (p,t))
    (d17Ht (p,z)) (z^2) at H

  rw [heq] at H
  exact H.deriv.symm

/-- Literal equality with Tempo (19).

The selected-root identity hroot is the geometric
receipt for the same saddle lift, not a choice of
an independent square root. -/
theorem d17_prefactor_literal
    {a b u h R e B M L : ℝ}
    {χ χ' : ℝ → ℝ}
    {z Q : ℂ}
    (hB : 0 < B)
    (he : 0 < e)
    (hb : 0 < b)
    (hu : 0 < u)
    (hh : 0 < h)
    (ha : a = u-h)
    (hb2 : b^2 = 4*u*h)
    (hmid : 0 < χ 0)
    (hχ : ∀ y ∈ Ioo (-b) b,
      a < χ y ∧ χ y ≤ M)
    (hd : ∀ y ∈ Ioo (-b) b,
      HasDerivAt χ (χ' y) y)
    (hc : ContinuousOn χ' (Ioo (-b) b))
    (hcont : ContinuousOn χ (Icc (-b) b))
    (hL : ∀ y ∈ Ioo (-b) b, |χ' y| ≤ L)
    (hleft : χ (-b) = a)
    (hright : χ b = a)
    (hAna : AnalyticAt ℂ tempoJointH
      (c18Params a b u h R e,z^2))
    (hstation :
      z*tempoSaddleH a b u h R e (z^2) =
        ((B*e : ℝ) : ℂ))
    (hQ :
      Q =
        (tempoSaddleH a b u h R e (z^2) +
          2*z^2*deriv (tempoSaddleH a b u h R e)
            (z^2))/(2*I*z))
    (hQre : 0 < Q.re) :
    let x := (c18Params a b u h R e,z)
    let w := cartPoint a b+I*z^2
    let D0 := szegoFunction a b χ χ'
      (fun s => (7/4 : ℂ)*Complex.log s) w

    b < w.im →
    a < w.re →
    curvedRoot a b χ w = c18JointT x →

    d17P B x =
      ((e^(3/2 : ℝ) : ℝ) : ℂ) *
        w^(7/4 : ℂ) *
          (I*deriv (tempoUpperG a b) w) /
        (D0^2 *
          tempoPrefactorRoot (4*(Real.pi : ℂ)*Q)) := by

  intro x w D0 hwTop hwRight hroot

  have hz : z ≠ 0 := by
    intro hz0
    rw [hz0,zero_mul] at hstation
    exact (Complex.ofReal_ne_zero.mpr
      (mul_pos hB he).ne') hstation.symm

  have hwne : w ≠ 0 := by
    intro H
    rw [H,Complex.zero_im] at hwTop
    linarith

  have ht : 2*(b : ℂ)+z^2 ≠ 0 := by
    intro H
    have H' := congrArg Complex.re H
    have hwI : w.im = b+(z^2).re := by
      simp [w,Complex.add_im,Complex.I_mul_im]
    simp [Complex.add_re,Complex.mul_re] at H'
    linarith

  have hQne : Q ≠ 0 := by
    intro H
    rw [H,Complex.zero_re] at hQre
    exact (lt_irrefl _ hQre)

  have hW : c18JointW x = w := by
    simp [x,w,c18JointW,tempoJointW,
      c18Square,c18Params,cartPoint] <;> ring

  have hV :
      c18JointSheet 1 x =
        rootSheet a u w (curvedRoot a b χ w) := by
    unfold c18JointSheet rootSheet
    rw [hW,← hroot]
    simp [x,c18Params]

  have hD :
      D0 = Complex.exp
        ((7/8 : ℂ)*Complex.log (u : ℂ) +
          (7/4 : ℂ)*Complex.log
            (1-rootSheet a u w
              (curvedRoot a b χ w))) :=
    tempoSzego_literal_exact
      hb hu hh ha hb2 hmid hχ hd hc hcont
      hL hleft hright hwTop

  have hucoord : x.1 2 = (u : ℂ) := by
    simp [x,c18Params]

  have hF : d17F x = w^(7/4 : ℂ)/D0^2 := by
    unfold d17F
    rw [hW,hV,hucoord,hD,
      Complex.cpow_def_of_ne_zero hwne,
      ← Complex.exp_nat_mul _ 2,
      ← Complex.exp_sub]
    congr 1
    push_cast
    ring

  have hHs :
      d17Hs x = tempoSaddleH a b u h R e (z^2) :=
    tempoJointH_literal a b u h R e (z^2)

  have hHt :
      d17Ht x =
        deriv (tempoSaddleH a b u h R e) (z^2) :=
    d17Ht_literal a b u h R e z hAna

  have hg :=
    (tempoUpperG_hasDerivAt hb hwTop hwRight).deriv

  have hG :
      d17G B x =
        ((e^2 : ℝ) : ℂ) *
          (I*deriv (tempoUpperG a b) w) := by

    have H :=
      tempoSaddle_gPrime_scaled
        hB.ne' hz ht
        (show w = cartPoint a b+I*z^2 from rfl)
        hstation hg

    unfold d17G
    rw [hHs]
    simpa [x,c18Params] using H.symm

  have hQs : d17Q B x = (e : ℂ)*Q := by

    have H :=
      tempoSaddle_hessian_scaled_exact
        hB.ne' hz hstation hQ

    unfold d17Q
    rw [hHs,hHt]
    simpa [x] using H.symm

  unfold d17P tempoPrefactorRegular
  rw [hF,hG,hQs]

  exact (tempoPrefactor_normalization he hQne).symm

end
end Nuttall.DeficitII
