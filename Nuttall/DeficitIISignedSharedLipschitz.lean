import Nuttall.DeficitIISignedLowerJoinContinuity
import Nuttall.DeficitIISignedLowerJoinLipschitz
import Nuttall.DeficitIISignedUpperJoinLipschitz
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI
open Nuttall.DeficitI.EndpointPositivity

noncomputable section

set_option autoImplicit false

/-- Compose the two actual physical joins.

    A26 covers [-b,jU].
    A27 extends that SAME selector to [-b,b].

    The central derivative is needed only on
    [jL,jU]. Both cards have the common A22
    constants. No global regularity is assumed. -/
theorem a29_shared_selector_lipschitz
    {a b θ η T mx my V B C : ℝ}
    {γlo vlo wlo γhi vhi whi : ℝ → ℂ}

    (Glo : PhysicalInwardGraphCertificate
      γlo vlo wlo (endpointPoint a b (-1))
      (-1) T mx my V B)

    (Ghi : PhysicalInwardGraphCertificate
      γhi vhi whi (endpointPoint a b 1)
      1 T mx my V B)

    (hb : 0 < b)
    (hmx : 0 ≤ mx)
    (hmy : 0 < my)
    (hV : 0 < V)

    (hηb : η ≤ b)
    (hηG : η ≤ my*(T/2))
    (hbθ : 0 ≤ b*θ)
    (hOverlap : b*θ < η)

    (χ χ₁ : ℝ → ℝ)

    (hAgreeLo : ∀ t ∈ Ioo (b*θ) η,
      Glo.X t = χ (-b+t))

    (hAgreeHi : ∀ t ∈ Ioo (b*θ) η,
      Ghi.X t = χ (b-t))

    (hCentral : ∀ y ∈
        Icc (-b+(b*θ+η)/2)
            (b-(b*θ+η)/2),
      HasDerivAt χ (χ₁ y) y ∧
      |χ₁ y| ≤ C) :

    let d := (b*θ+η)/2
    let jL := -b+d
    let jU := b-d

    let fL := a25LowerJoin b d Glo.X χ

    let f := fun y : ℝ =>
      if y ≤ jU then fL y
      else Ghi.X (b-y)

    let K := max (V/my) C

    jL < 0 ∧ 0 < jU ∧
    0 < K ∧

    (∀ x ∈ Icc (-b) jU,
      ∀ y ∈ Icc (-b) jU,
        |fL y-fL x| ≤ K*|y-x|) ∧

    ∀ x ∈ Icc (-b) b,
      ∀ y ∈ Icc (-b) b,
        |f y-f x| ≤ K*|y-x| := by

  intro d jL jU fL f K

  have hd : d ∈ Ioo (b*θ) η := by
    dsimp [d]
    exact ⟨by linarith only [hOverlap],
      by linarith only [hOverlap]⟩

  have hdb : d < b :=
    hd.2.trans_le hηb

  have hjL : jL < 0 := by
    change -b+d < 0
    linarith only [hdb]

  have hjU : 0 < jU := by
    change 0 < b-d
    exact sub_pos.mpr hdb

  have hLU : jL ≤ jU :=
    (hjL.trans hjU).le

  have hStart : -b ≤ jU :=
    (neg_lt_zero.mpr hb).le.trans hjU.le

  -- A26 ends EXACTLY at the upper switch.

  have hLower :=
    a26_lower_join_lipschitz
      (θ:=θ) (η:=η)
      (Y:=jU) (C:=C)
      Glo hmx hmy hV
      hηG hbθ hOverlap
      χ χ₁ hAgreeLo hLU hCentral

  have hPrior :
      ∀ x ∈ Icc (-b) jU,
        ∀ y ∈ Icc (-b) jU,
          |fL y-fL x| ≤ K*|y-x| :=
    hLower.2

  -- A28: on the upper overlap, the
  -- lower-joined selector is still χ.

  have hUpperAgree :
      ∀ t ∈ Ioo (b*θ) η,
        Ghi.X t = fL (b-t) := by

    intro t ht

    have hy : 0 ≤ b-t :=
      sub_nonneg.mpr (ht.2.le.trans hηb)

    have hNot : ¬ b-t ≤ -b+d := by
      intro H
      have J : b-t ≤ jL := H
      exact (not_le_of_gt hjL)
        (hy.trans J)

    simpa only [
      fL,a25LowerJoin,if_neg hNot]
      using hAgreeHi t ht

  -- A27 uses the same lower-joined function,
  -- with the very same constant K.

  have hUpper :=
    a27_upper_join_lipschitz
      (θ:=θ) (η:=η)
      (Y:= -b) (C:=C)
      Ghi hmx hmy hV
      hηG hbθ hOverlap
      fL hUpperAgree hStart hPrior

  exact ⟨hjL,hjU,hUpper.1,
    hPrior,hUpper.2⟩

end
end Nuttall.DeficitII
