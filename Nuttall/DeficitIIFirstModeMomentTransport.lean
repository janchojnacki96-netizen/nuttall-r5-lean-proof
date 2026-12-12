import Nuttall.DeficitIIFirstModeFiniteDeformation
import Nuttall.DeficitIIFirstModeD7FarField
import Nuttall.DeficitIIFirstModeD10
import Nuttall.DeficitIICorrectionWholeLine
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.HomogeneousRow
open scoped Interval Topology

noncomputable section

set_option autoImplicit false

/-- The monomial density in B11 is literally
    the polynomial-weighted density in B12
    with the constant polynomial one. -/
theorem firstModeMonomial_integrable_signed
    {q : ℕ} (hq : 0 < q)
    {d ε a b L : ℝ} {χ : ℝ → ℝ}
    (hd : 144 ≤ d)
    (he : 0 < ε)
    (hb : 0 < b)
    (heM : ε*(|a|+1) ≤ 2)
    (hL : 0 ≤ L)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b)=a ∧ χ b=a)
    (hSlope : ∀ y ∈ Ioo (-b) b,
      |deriv χ y| ≤ L)
    (hCut : curvedCut b χ ⊆ Complex.slitPlane)
    (j : ℕ) :
    Integrable
      (firstModeMonomialDensity q j a b d ε χ) := by

  let c : Fin 1 → ℂ := fun _ => 1

  have hP (w : ℂ) :
      (kernelPolynomial c).eval w = 1 := by
    simp [kernelPolynomial_eval,c]

  have H :=
    firstMode_weightedSource_integrable
      hq hd he hb heM hL hχ hends
      hSlope hCut c j

  change Integrable (fun y =>
    (physicalMomentPoint a b χ y)^j *
      physicalMomentDensity a b χ (deriv χ)
        (kernelPolynomial c)
        (firstModeWeight q d ε) y) at H

  convert H using 1

  funext y

  simp [firstModeMonomialDensity,
    physicalMomentDensity,hP] <;> ring

/-- The same integrability theorem also covers
    the initial straight positive line. -/
theorem firstModeStraight_integrable
    {q : ℕ} (hq : 0 < q)
    {d ε x₀ b : ℝ}
    (hd : 144 ≤ d)
    (he : 0 < ε)
    (hb : 0 < b)
    (hx₀ : 0 < x₀)
    (heM : ε*(|x₀|+1) ≤ 2)
    (j : ℕ) :
    Integrable (fun y =>
      firstModeWeighted q j d ε
        (1 : Polynomial ℂ) (cartPoint x₀ y)*I) := by

  have hCut :
      curvedCut b (fun _ : ℝ => x₀) ⊆
        Complex.slitPlane := by

    intro z hz

    change z.im ∈ Icc (-b) b ∧ z.re=x₀ at hz

    exact Complex.mem_slitPlane_iff.mpr
      (Or.inl (hz.2.symm ▸ hx₀))

  have H :=
    firstModeMonomial_integrable_signed
      (a := x₀) (χ := fun _ : ℝ => x₀)
      (L := 0)
      hq hd he hb heM le_rfl continuousOn_const
      ⟨rfl,rfl⟩
      (by intro y hy; simp)
      hCut j

  convert H using 1

  funext y

  by_cases hy : y ∈ Ioo (-b) b <;>
    simp [firstModeWeighted,
      firstModeMonomialDensity,
      physicalMomentPoint,
      physicalMomentTangent,hy] <;> ring

/-- Extend the B12 high-strip estimate to the
    finite additional strip with |Im w| >= 1.

    This does NOT assert analyticity on the
    intervening part of the real axis. -/
theorem firstModeWeighted_halfStrip_cap
    {q : ℕ} (hq : 0 < q)
    {d ε M : ℝ}
    (hd : 144 ≤ d)
    (he : 0 < ε)
    (hM : 0 ≤ M)
    (heM : ε*M ≤ 2)
    (j : ℕ) (Q : Polynomial ℂ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ w : ℂ, |w.re| ≤ M →
        1 ≤ |w.im| →
        ‖firstModeWeighted q j d ε Q w‖
          ≤ A/|w.im|^2 := by

  let G := firstModeWeighted q j d ε Q
  let H := max (1:ℝ) (2*M)

  obtain ⟨A,hA,hHigh⟩ :=
    firstModeWeighted_highStrip
      hq hd he hM heM j Q

  have hd0 : 0 < d := by linarith

  have hAnal :=
    firstModeWeighted_analyticOnNhd hd0 q j ε Q

  let SPlus : Set ℂ :=
    Icc (-M) M ×ℂ Icc 1 H

  let SMinus : Set ℂ :=
    Icc (-M) M ×ℂ Icc (-H) (-1)

  let S := SPlus ∪ SMinus

  have hSc : IsCompact S :=
    (isCompact_Icc.reProdIm isCompact_Icc).union
      (isCompact_Icc.reProdIm isCompact_Icc)

  have hSub : S ⊆ Complex.slitPlane := by

    intro w hw

    apply Complex.mem_slitPlane_iff.mpr
    right

    rcases hw with h | h

    · change
        w.re ∈ Icc (-M) M ∧
        w.im ∈ Icc 1 H at h
      linarith [h.2.1]

    · change
        w.re ∈ Icc (-M) M ∧
        w.im ∈ Icc (-H) (-1) at h
      linarith [h.2.2]

  obtain ⟨B,hB⟩ :=
    hSc.exists_bound_of_continuousOn
      (hAnal.continuousOn.mono hSub)

  let A' := max A (max B 0*H^2)

  refine ⟨A',hA.trans (le_max_left _ _),?_⟩

  intro w hx hy

  by_cases hlarge : H ≤ |w.im|

  · exact
      (hHigh w hx hy
        ((le_max_right (1:ℝ) (2*M)).trans hlarge)).trans
            (div_le_div_of_nonneg_right
              (le_max_left _ _) (sq_nonneg _))

  · have hsmall : |w.im| ≤ H :=
      (lt_of_not_ge hlarge).le

    have hwS : w ∈ S := by

      by_cases hsign : 0 ≤ w.im

      · left
        change w.re ∈ Icc (-M) M ∧
          w.im ∈ Icc 1 H

        rw [abs_of_nonneg hsign] at hy hsmall

        exact ⟨abs_le.mp hx,⟨hy,hsmall⟩⟩

      · right
        change w.re ∈ Icc (-M) M ∧
          w.im ∈ Icc (-H) (-1)

        rw [abs_of_neg (lt_of_not_ge hsign)]
          at hy hsmall

        exact ⟨abs_le.mp hx,
          ⟨by linarith,by linarith⟩⟩

    have hBn :
        ‖G w‖ ≤ max B 0 :=
      (hB w hwS).trans (le_max_left _ _)

    change ‖G w‖ ≤ A'/|w.im|^2

    apply (le_div_iff₀
      (show 0 < |w.im|^2 by
        have : 0 < |w.im| :=
          zero_lt_one.trans_le hy
        positivity)).2

    calc
      _ ≤ max B 0*H^2 :=
        mul_le_mul hBn
          (pow_le_pow_left₀
            (abs_nonneg _) hsmall 2)
          (sq_nonneg _) (le_max_right _ _)
      _ ≤ A' := le_max_right _ _

/-- Exact transport of the literal F moment
    from its initial positive line to the
    actual signed physical contour.

    The final normalization is exactly the
    one required by B11. -/
theorem firstModeMonomial_transport
    {q : ℕ} (hq : 0 < q)
    {d ε a b x₀ L : ℝ}
    {χ : ℝ → ℝ}
    (hd : 144 ≤ d)
    (he : 0 < ε)
    (hb : 0 < b)
    (hdom : 1 < d*x₀)
    (heM : ε*(max |a| |x₀|+1) ≤ 2)
    (hL : 0 ≤ L)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hends : χ (-b)=a ∧ χ b=a)
    (hder : ∀ y ∈ Ioo (-b) b,
      HasDerivAt χ (deriv χ y) y)
    (hSlope : ∀ y ∈ Ioo (-b) b,
      |deriv χ y| ≤ L)
    (hCut : curvedCut b χ ⊆ Complex.slitPlane)
    (j : ℕ) :
    Integrable
      (firstModeMonomialDensity q j a b d ε χ) ∧
    (∫ y,
      firstModeMonomialDensity q j a b d ε χ y) =
      (2*(Real.pi:ℂ)*I) *
        normalizedStraightMoment
          (firstModeWeight q d ε) x₀ j := by

  let G := firstModeWeighted q j d ε
    (1 : Polynomial ℂ)

  let γ := physicalMomentPoint a b χ

  let M := max |a| |x₀|+1

  have hd0 : 0 < d := by linarith

  have hx₀ : 0 < x₀ := by
    by_contra! H
    have := mul_nonpos_of_nonneg_of_nonpos hd0.le H
    linarith only [hdom,this]

  have hM : 0 ≤ M := by
    unfold M
    have H := (abs_nonneg a).trans
      (le_max_left |a| |x₀|)
    linarith

  have heMa : ε*(|a|+1) ≤ 2 :=
    (mul_le_mul_of_nonneg_left
      (show |a|+1 ≤ M by
        dsimp [M]
        linarith [le_max_left |a| |x₀|])
      he.le).trans heM

  have heMx : ε*(|x₀|+1) ≤ 2 :=
    (mul_le_mul_of_nonneg_left
      (show |x₀|+1 ≤ M by
        dsimp [M]
        linarith [le_max_right |a| |x₀|])
      he.le).trans heM

  have hI :=
    firstModeMonomial_integrable_signed
      hq hd he hb heMa hL hχ hends
      hSlope hCut j

  have hDensity :
      (fun y =>
        G (γ y)*physicalMomentTangent b (deriv χ) y) =
        firstModeMonomialDensity q j a b d ε χ := by

    funext y

    simp [G,γ,firstModeWeighted,
      firstModeMonomialDensity] <;> ring

  have hBase :
      Integrable (fun y =>
        G (γ y)*physicalMomentTangent b (deriv χ) y) := by

    rw [hDensity]
    exact hI

  have hLine :
      Integrable (fun y => G (cartPoint x₀ y)*I) :=
    firstModeStraight_integrable
      hq hd he hb hx₀ heMx j

  have hAnal :=
    firstModeWeighted_analyticOnNhd
      hd0 q j ε (1 : Polynomial ℂ)

  obtain ⟨A,hA,hBound⟩ :=
    firstModeWeighted_halfStrip_cap
      hq hd he hM heM j (1 : Polynomial ℂ)

  have hcap
      (Y : ℝ) (hY : 1 ≤ |Y|)
      (x : ℝ) (hx : x ∈ uIcc x₀ a) :
      ‖G (cartPoint x Y)‖ ≤ A/|Y|^2 := by

    change
      min x₀ a ≤ x ∧ x ≤ max x₀ a at hx

    have hx₁ : |x₀| ≤ M := by
      dsimp [M]
      linarith [le_max_right |a| |x₀|]

    have ha₁ : |a| ≤ M := by
      dsimp [M]
      linarith [le_max_left |a| |x₀|]

    have hxM : |x| ≤ M := by

      apply abs_le.mpr

      exact
        ⟨(le_min
            (abs_le.mp hx₁).1
            (abs_le.mp ha₁).1).trans hx.1,
          hx.2.trans
            (max_le
              (abs_le.mp hx₁).2
              (abs_le.mp ha₁).2)⟩

    have H := hBound (cartPoint x Y)
      (by simpa only [cartPoint_re] using hxM)
      (by simpa only [cartPoint_im] using hY)

    simpa only [cartPoint_im] using H

  have hEq :=
    correction_wholeLine_eq_of_caps
      (G := G)
      (x₀ := x₀) (xstar := a) (b := b)
      hBase hLine hA
      (fun T hT =>
        firstMode_base_rectangle_eq
          hAnal hb hx₀ hT hχ hends
          hder hCut hBase hLine)
      hcap

  rw [hDensity] at hEq

  refine ⟨hI,?_⟩

  rw [hEq,integral_mul_const]

  unfold normalizedStraightMoment

  simp only [G,firstModeWeighted,
    Polynomial.eval_one,mul_one,Algebra.smul_def]

  have hπ : (Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

  push_cast

  field_simp [hπ] <;> first | rfl | ring

end
end Nuttall.DeficitII
