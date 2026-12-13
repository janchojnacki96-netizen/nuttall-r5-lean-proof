import Nuttall.DeficitIINearRingHessian
import Nuttall.DeficitIISaddleStationaryIdentification
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhaseGraphSlope

noncomputable section

/-- Two first-order mean-value arguments
give the exact quadratic loss on either
side of the actual stationary point. -/
theorem c41_quadratic_of_jets
    (f g j : ℝ → ℝ)
    (l r s μ : ℝ)
    (hs : s ∈ Ioc l r)
    (hstat : g s = 0)

    (hf : ∀ x ∈ Ioc l r,
      HasDerivAt f (g x) x)

    (hg : ∀ x ∈ Ioc l r,
      HasDerivAt g (j x) x)

    (hj : ∀ x ∈ Ioc l r,
      j x ≤ -μ) :

    ∀ y ∈ Ioc l r,
      f y ≤ f s-μ/2*(y-s)^2 := by

  let U := Ioc l r

  let P (x : ℝ) :=
    f x+μ/2*(x-s)^2

  let Q (x : ℝ) :=
    g x+μ*(x-s)

  have hQ (x : ℝ) (hx : x ∈ U) :
      HasDerivAt Q (j x+μ) x := by

    have H :=
      ((hasDerivAt_id' x).sub_const s).const_mul μ

    change HasDerivAt (g + fun y : ℝ => μ * (y - s)) (j x + μ) x
    simpa only [mul_one] using (hg x hx).add H

  have hP (x : ℝ) (hx : x ∈ U) :
      HasDerivAt P (Q x) x := by

    have H :
        HasDerivAt
          (fun v : ℝ => μ/2*(v-s)^2)
          (μ*(x-s)) x := by

      convert
        (((hasDerivAt_id' x).sub_const s).pow 2
          ).const_mul (μ/2)
        using 1 <;> ring

    exact (hf x hx).add H

  have hQc : ContinuousOn Q U :=
    fun x hx => (hQ x hx).continuousAt.continuousWithinAt

  have hPc : ContinuousOn P U :=
    fun x hx => (hP x hx).continuousAt.continuousWithinAt

  have hQanti : AntitoneOn Q U := by

    apply antitoneOn_of_deriv_nonpos
      (convex_Ioc l r) hQc

    · intro x hx

      exact (hQ x (interior_subset hx)
        ).differentiableAt.differentiableWithinAt

    · intro x hx

      rw [(hQ x (interior_subset hx)).deriv]

      linarith only [hj x (interior_subset hx)]

  have hQs : Q s = 0 := by
    simp [Q,hstat]

  intro y hy

  have hMax : P y ≤ P s := by

    by_cases H : y ≤ s

    -- Left of the actual saddle:
    -- the corrected function increases.
    · have hsub : Icc y s ⊆ U := by
        intro x hx

        exact ⟨hy.1.trans_le hx.1,
          hx.2.trans hs.2⟩

      have hmono : MonotoneOn P (Icc y s) := by

        apply monotoneOn_of_deriv_nonneg
          (convex_Icc y s) (hPc.mono hsub)

        · intro x hx

          exact
            (hP x (hsub (interior_subset hx))
              ).differentiableAt.differentiableWithinAt

        · intro x hx

          have hx' := interior_subset hx

          rw [(hP x (hsub hx')).deriv,← hQs]

          exact hQanti (hsub hx') hs hx'.2

      exact hmono
        ⟨le_rfl,H⟩ ⟨H,le_rfl⟩ H

    -- Right of the actual saddle:
    -- the corrected function decreases.
    · have H' : s ≤ y :=
        le_of_not_ge H

      have hsub : Icc s y ⊆ U := by
        intro x hx

        exact ⟨hs.1.trans_le hx.1,
          hx.2.trans hy.2⟩

      have hanti : AntitoneOn P (Icc s y) := by

        apply antitoneOn_of_deriv_nonpos
          (convex_Icc s y) (hPc.mono hsub)

        · intro x hx

          exact
            (hP x (hsub (interior_subset hx))
              ).differentiableAt.differentiableWithinAt

        · intro x hx

          have hx' := interior_subset hx

          rw [(hP x (hsub hx')).deriv,← hQs]

          exact hQanti hs (hsub hx') hx'.1

      exact hanti
        ⟨le_rfl,H'⟩ ⟨H',le_rfl⟩ H'

  simp only [P,sub_self,zero_pow,
    OfNat.ofNat_ne_zero,not_false_eq_true,
    mul_zero,add_zero] at hMax

  linarith only [hMax]

/-- Physical quadratic loss on the actual
upper vertical, using C39, C40 and the
literal stationary receipt from D32. -/
theorem c41_upper_quadratic_decay
    {e lam : ℝ}
    (S : TempoA16Saddle e lam)
    (χ : ℝ → ℝ)
    (xstar ystar D V K r A C N ρ : ℝ)
    (α zstar : ℂ)

    (he : 0 < e)
    (he1 : e ≤ 1)
    (hD : 0 ≤ D)
    (hV : 0 ≤ V)
    (hK : 0 < K)

    (hr : 0 < r)
    (hr1 : r ≤ 1)
    (hα : α^2 = I)

    (hcap : V+D ≤ K^2)
    (hsmall : K*e < r)

    (disk :
      C18Disk S.a S.b S.u S.h S.R
        lam e r α)

    (hgap : S.a+e^6 ≤ xstar)
    (hmove : xstar-S.a ≤ D*e^3)

    (hχc : ContinuousOn χ (Icc (-S.b) S.b))
    (hends : χ (-S.b) = S.a ∧ χ S.b = S.a)
    (hχ : ∀ y ∈ Ioo (-S.b) S.b,
      S.a < χ y)

    (hA : 0 ≤ A)
    (hC : 0 ≤ C)
    (hN : 0 ≤ N)
    (ha : |S.a| ≤ A*e^3)

    (hSize :
      d25JointSize K A*e < min ρ 1)

    (hD30 :
      d30GeomSize A*e ≤ 1/6)

    (hLip :
      ∀ x ∈ ball tempoJointBase ρ,
      ∀ y ∈ ball tempoJointBase ρ,
        ‖tempoJointH x-tempoJointH y‖ ≤
          N*dist x y)

    (hCenter :
      ‖tempoSaddleH
        S.a S.b S.u S.h S.R e 0-1‖ ≤ C*e)

    (hSmallRe :
      C*e+3*N*K^2*e^2 ≤ 1)

    (hSmallIm :
      (d30ImagBudget A+3*N*K^2)*e ≤ 1/2)

    -- The SAME stationary point as D32.
    (hStarPoint :
      c18W S.a S.b zstar =
        cartPoint xstar ystar)

    (hStar :
      ystar ∈ Ioc S.b (S.b+e^2*V))

    (hStation :
      curvedRoot S.a S.b χ
        (c18W S.a S.b zstar) *
      phaseM S.u S.h S.R e
        (c18W S.a S.b zstar) =
          ((2*Real.log 2*e:ℝ):ℂ)) :

    let φ :=
      c18LiteralPhi
        S.a S.b S.u S.h S.R lam e χ

    let f (y : ℝ) :=
      (c13Action e φ
        (cartPoint xstar y)).re

    ∀ y ∈ Ioc S.b (S.b+e^2*V),

      f y ≤ f ystar-
        (y-ystar)^2/(16*K) := by

  intro φ f

  let U := Ioc S.b (S.b+e^2*V)

  let w (y : ℝ) := cartPoint xstar y

  let z (y : ℝ) :=
    c18ActualLift S.a S.b χ
      (correctionPoint S.b xstar e χ y)

  let H := tempoSaddleH
    S.a S.b S.u S.h S.R e

  let κ (y : ℝ) := c40Hessian H (z y)

  let g (y : ℝ) :=
    (deriv φ (w y)*I).re

  have hu : 0 < S.u := by
    linarith only [S.u_lower]

  have hR : 0 < S.R := by
    linarith only [S.R_box.1]

  have hs : S.R = S.u+S.h := by
    linarith only [S.u_eq]

  have hl : lam = S.h*(2/S.R+e) :=
    a18_lambda_eq S he.le

  have hsolve :
      2/S.R =
        1+e*(Real.log S.u+1-
          (9/4-2*Real.log 2)) := by
    simpa only [tempoSaddleC] using S.solve

  have hright : S.a < xstar := by
    linarith only [hgap,pow_pos he 6]

  have hWing (v : ℂ) (hv : S.b < v.im) :
      v ∈ c22Wing S.b 1 := by
    simpa [c22Wing] using hv

  have hRate :
      ∀ v : ℂ, S.b < v.im →
        HasDerivAt φ
          (curvedRoot S.a S.b χ v *
            phaseM S.u S.h S.R e v) v := by

    intro v hv

    exact c22_literal_wing_rate
      hu S.h_pos S.b_pos hR
      S.a_eq S.b_eq hs hl hsolve
      (Or.inl rfl)
      hχc hends.1 hends.2 hχ
      v (hWing v hv)

  have hAbove (y : ℝ) (hy : y ∈ U) :
      S.b < (w y).im := by
    simpa [w] using hy.1

  have hFirst (y : ℝ) (hy : y ∈ U) :
      HasDerivAt φ
        (deriv φ (w y)) (w y) :=

    (hRate (w y) (hAbove y hy)
      ).differentiableAt.hasDerivAt

  -- C39 and C40 on the entire band.
  have hSecond (y : ℝ) (hy : y ∈ U) :

      HasDerivAt (deriv φ)
        (κ y) (w y) ∧

      1/(8*K) ≤ (κ y).re := by

    obtain ⟨hpt,hzball,hzr,hzi,hzs,
      hzCap,hzsq,_,_⟩ :=
      c39_upper_band_lift
        S χ xstar D V K r α
        he he1 hD hV hK
        hr hr1 hα hcap hsmall
        disk hgap hmove hends
        y hy

    have hW : c18W S.a S.b (z y) = w y := by

      change
        (z y)^2 =
          ((y-S.b:ℝ):ℂ)-
            I*((xstar-S.a:ℝ):ℂ)
        at hzsq

      rw [c18W,hzsq]

      apply Complex.ext <;>
        simp [w,Complex.mul_re,
          Complex.mul_im] <;> ring

    have hAna :
        AnalyticAt ℂ φ (w y) :=
      c22_literal_analytic
        hu S.b_pos hχc
        hends.1 hends.2 hχ
        (hWing (w y) (hAbove y hy))

    have H₂ :=
      c40_literal_second_at_lift
        S χ r α (z y)
        hr hr1 disk hzball hzr
        (by rw [hW]; simpa [w] using hright)
        (by rw [hW]; exact hAbove y hy)
        hRate
        (by rw [hW]; exact hAna)

    rw [hW] at H₂

    refine ⟨H₂,?_⟩

    exact c40_physical_hessian_positive
      S (z y)
      he he1 hA hK hC hN
      ha hzCap hzr hzi.le hzs
      hSize hD30 hLip hCenter
      hSmallRe hSmallIm

  -- D32, at the exact stationary point.
  have hstat : g ystar = 0 := by

    have H₁ :=
      (hRate (w ystar)
        (hAbove ystar hStar)).deriv

    have H₂ := hStation
    rw [hStarPoint] at H₂

    change curvedRoot S.a S.b χ (w ystar) *
      phaseM S.u S.h S.R e (w ystar) =
        ((2*Real.log 2*e:ℝ):ℂ) at H₂

    unfold g
    rw [H₁,H₂]
    change (((2*Real.log 2*e:ℝ):ℂ)*I).re = 0
    simp only [Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul]

  -- Along a fixed vertical, the real part
  -- of the linear second-mode term is constant.
  have hf (y : ℝ) (hy : y ∈ U) :
      HasDerivAt f (g y) y := by

    have H₁ :=
      (hFirst y hy).comp y
        (vertical_hasDerivAt xstar y)

    have H₂ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt
        y H₁

    have H₃ :=
      H₂.sub_const
        ((2*Real.log 2*e)*xstar)

    simpa only [
      f,g,w,c13Action,Function.comp_def,
      Complex.reCLM_apply,Complex.sub_re,
      Complex.re_ofReal_mul,cartPoint_re]
      using H₃

  -- The second vertical derivative carries
  -- the exact sign i*i = -1.
  have hg (y : ℝ) (hy : y ∈ U) :
      HasDerivAt g (-(κ y).re) y := by

    have H₁ :=
      ((hSecond y hy).1.comp y
        (vertical_hasDerivAt xstar y)
        ).mul_const I

    have H₂ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt
        y H₁

    have hI : κ y*I*I = -κ y := by
      rw [mul_assoc,← pow_two,
        Complex.I_sq]
      ring

    rw [hI] at H₂

    simpa only [
      g,w,Function.comp_def,
      Complex.reCLM_apply,
      Complex.neg_re] using H₂

  have hQuad :=
    c41_quadratic_of_jets
      f g (fun y => -(κ y).re)
      S.b (S.b+e^2*V) ystar (1/(8*K))
      hStar hstat hf hg
      (fun y hy =>
        neg_le_neg (hSecond y hy).2)

  intro y hy

  refine (hQuad y hy).trans_eq ?_

  ring

end
end Nuttall.DeficitII
