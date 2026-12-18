import Nuttall.DeficitIISignedLowerEndOverlap
import Nuttall.DeficitIISignedUpperEndOverlap
import Nuttall.DeficitIISignedLowerJoinContinuity
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set
open Nuttall.DeficitI.RightStripBoundary

noncomputable section

set_option autoImplicit false

/-- The actual lower join extended by the
    actual upper physical collar. -/
def a28SharedSelector
    (b d : ℝ)
    (glo ghi χ : ℝ → ℝ)
    (y : ℝ) : ℝ :=
  if y ≤ b-d
    then a25LowerJoin b d glo χ y
    else ghi (b-y)

/-- One literal signed zero selector.

    Both overlap identities are derived from
    A23/A24 and the SAME central uniqueness.

    No global graph, continuity or Lipschitz
    hypothesis is imposed. -/
theorem a28_shared_selector_receipt
    {a b u h R lam e η ℓ X θ m L : ℝ}
    {glo ghi χ : ℝ → ℝ}

    (hb : 0 < b)
    (hθ : 0 < θ)
    (hθ1 : θ < 1)
    (hηb : η ≤ b)
    (hOverlap : b*θ < η)
    (hm : 0 < m)
    (hL : 0 < L)
    (haℓ : a ≤ ℓ)
    (hℓ : ℓ ≤ a+m*(b*θ))
    (hX : a+L*η ≤ X)

    (hEndLo : ∀ t ∈ Icc 0 η,
      a+m*t ≤ glo t ∧
      glo t ≤ a+L*t ∧
      boundaryRePhase
        a b u h R lam e (glo t) (-b+t) = 0)

    (hEndHi : ∀ t ∈ Icc 0 η,
      a+m*t ≤ ghi t ∧
      ghi t ≤ a+L*t ∧
      boundaryRePhase
        a b u h R lam e (ghi t) (b-t) = 0)

    (hUnique : ∀ y ∈
        Ioo (-(b*(1-θ))) (b*(1-θ)),
      ∃! x : ℝ,
        x ∈ Ioo ℓ X ∧
        boundaryRePhase
          a b u h R lam e x y = 0)

    (hχ : ∀ y ∈
        Ioo (-(b*(1-θ))) (b*(1-θ)),
      χ y ∈ Ioo ℓ X ∧
      boundaryRePhase
        a b u h R lam e (χ y) y = 0) :

    let d := (b*θ+η)/2
    let jL := -b+d
    let jU := b-d

    let fL := a25LowerJoin b d glo χ
    let f := a28SharedSelector b d glo ghi χ

    jL < 0 ∧ 0 < jU ∧

    -- Exact interface for A26.
    (∀ t ∈ Ioo (b*θ) η,
      glo t = χ (-b+t)) ∧

    -- Exact interface for A27, with the
    -- already joined LOWER selector.
    (∀ t ∈ Ioo (b*θ) η,
      ghi t = fL (b-t)) ∧

    (∀ y ≤ jU, f y = fL y) ∧

    (∀ t ∈ Ico 0 η,
      f (-b+t) = glo t ∧
      f (b-t) = ghi t) ∧

    EqOn f χ
      (Ioo (-(b*(1-θ))) (b*(1-θ))) ∧

    f (-b) = a ∧ f b = a ∧

    ∀ y ∈ Icc (-b) b,
      f y ∈ Icc a X ∧
      boundaryRePhase
        a b u h R lam e (f y) y = 0 := by

  intro d jL jU fL f

  -- Both genuine overlap receipts.

  have hLo :=
    (a24_lower_overlap
      hb hθ hθ1 hηb hOverlap hm hL
      hℓ hX hEndLo hUnique hχ).2

  have hHi :=
    (a23_upper_overlap
      hb hθ hθ1 hηb hOverlap hm hL
      hℓ hX hEndHi hUnique hχ).2

  have hbθ : 0 < b*θ :=
    mul_pos hb hθ

  have hη : 0 < η :=
    hbθ.trans hOverlap

  have hd : d ∈ Ioo (b*θ) η := by
    dsimp [d]
    exact ⟨by linarith only [hOverlap],
      by linarith only [hOverlap]⟩

  have hd₀ : 0 < d :=
    hbθ.trans hd.1

  have hdb : d < b :=
    hd.2.trans_le hηb

  have hjL : jL < 0 := by
    change -b+d < 0
    linarith only [hdb]

  have hjU : 0 < jU := by
    change 0 < b-d
    exact sub_pos.mpr hdb

  -- Definitional identities of the two joins.

  have hLBranch (y : ℝ) (hy : y ≤ jL) :
      fL y = glo (y+b) := by
    have hy' : y ≤ -b+d := hy
    simp only [fL,a25LowerJoin,if_pos hy']

  have hMBranch (y : ℝ) (hy : jL < y) :
      fL y = χ y := by
    have H : ¬ y ≤ jL := not_le.mpr hy
    have H' : ¬ y ≤ -b+d := H
    simp only [fL,a25LowerJoin,if_neg H']

  have hBefore (y : ℝ) (hy : y ≤ jU) :
      f y = fL y := by
    have hy' : y ≤ b-d := hy
    simp only [f,fL,a28SharedSelector,if_pos hy']

  have hAfter (y : ℝ) (hy : jU < y) :
      f y = ghi (b-y) := by
    have H : ¬ y ≤ jU := not_le.mpr hy
    have H' : ¬ y ≤ b-d := H
    simp only [f,a28SharedSelector,if_neg H']

  -- A27 uses fL, not a separately
  -- chosen central selector.

  have hUpperAgree :
      ∀ t ∈ Ioo (b*θ) η,
        ghi t = fL (b-t) := by

    intro t ht

    have hy : 0 ≤ b-t :=
      sub_nonneg.mpr (ht.2.le.trans hηb)

    rw [hMBranch _ (hjL.trans_le hy)]

    exact (hHi t ht).2

  -- Recover both original collars on
  -- their entire half-open depth intervals.

  have hCards :
      ∀ t ∈ Ico 0 η,
        f (-b+t) = glo t ∧
        f (b-t) = ghi t := by

    intro t ht

    have hyLo : -b+t ≤ 0 := by
      linarith only [ht.2,hηb]

    have hyHi : 0 ≤ b-t :=
      sub_nonneg.mpr (ht.2.le.trans hηb)

    constructor

    · rw [hBefore _ (hyLo.trans hjU.le)]

      by_cases H : t ≤ d

      · have J : -b+t ≤ jL := by
          change -b+t ≤ -b+d
          linarith only [H]

        rw [hLBranch _ J,
          show -b+t+b = t by ring]

      · have H' : d < t :=
          lt_of_not_ge H

        have J : jL < -b+t := by
          change -b+d < -b+t
          linarith only [H']

        rw [hMBranch _ J]

        exact
          (hLo t ⟨hd.1.trans H',ht.2⟩).2.symm

    · by_cases H : d ≤ t

      · have J : b-t ≤ jU := by
          change b-t ≤ b-d
          linarith only [H]

        rw [hBefore _ J,
          hMBranch _ (hjL.trans_le hyHi)]

        exact
          (hHi t ⟨hd.1.trans_le H,ht.2⟩).2.symm

      · have H' : t < d :=
          lt_of_not_ge H

        have J : jU < b-t := by
          change b-d < b-t
          linarith only [H']

        rw [hAfter _ J,
          show b-(b-t) = t by ring]

  -- The joined function retains the
  -- original central selector everywhere
  -- on its open physical band.

  have hCentral :
      EqOn f χ
        (Ioo (-(b*(1-θ))) (b*(1-θ))) := by

    intro y hy

    have hyL : -b+b*θ < y := by
      calc
        _ = -(b*(1-θ)) := by ring
        _ < y := hy.1

    have hyU : y < b-b*θ := by
      calc
        y < b*(1-θ) := hy.2
        _ = _ := by ring

    by_cases H : y ≤ jU

    · rw [hBefore _ H]

      by_cases J : y ≤ jL

      · rw [hLBranch _ J]

        have J' : y ≤ -b+d := J

        have ht : y+b ∈ Ioo (b*θ) η :=
          ⟨by linarith only [hyL],
           by linarith only [J',hd.2]⟩

        simpa only [show -b+(y+b) = y by ring]
          using (hLo (y+b) ht).2

      · exact hMBranch _ (lt_of_not_ge J)

    · have H' : jU < y :=
        lt_of_not_ge H

      rw [hAfter _ H']

      have J' : b-d < y := H'

      have ht : b-y ∈ Ioo (b*θ) η :=
        ⟨by linarith only [hyU],
         by linarith only [J',hd.2]⟩

      simpa only [show b-(b-y) = y by ring]
        using (hHi (b-y) ht).2

  -- Exact physical endpoint values.

  have h0 : (0:ℝ) ∈ Ico 0 η :=
    ⟨le_rfl,hη⟩

  have h0c : (0:ℝ) ∈ Icc 0 η :=
    ⟨le_rfl,hη.le⟩

  have hLo0 : glo 0 = a := by
    have E := hEndLo 0 h0c
    apply le_antisymm
    · simpa only [mul_zero,add_zero] using E.2.1
    · simpa only [mul_zero,add_zero] using E.1

  have hHi0 : ghi 0 = a := by
    have E := hEndHi 0 h0c
    apply le_antisymm
    · simpa only [mul_zero,add_zero] using E.2.1
    · simpa only [mul_zero,add_zero] using E.1

  have hEnds :
      f (-b) = a ∧ f b = a := by

    have E := hCards 0 h0

    simpa only [add_zero,sub_zero,hLo0,hHi0]
      using E

  -- Common horizontal range from the
  -- actual end estimates.

  have hRange (t x : ℝ)
      (ht : t ∈ Icc 0 η)
      (hlo : a+m*t ≤ x)
      (hhi : x ≤ a+L*t) :
      x ∈ Icc a X := by

    have H₁ := mul_nonneg hm.le ht.1
    have H₂ := mul_le_mul_of_nonneg_left
      ht.2 hL.le

    exact ⟨by linarith only [H₁,hlo],
      by linarith only [H₂,hhi,hX]⟩

  have hjLC :
      -(b*(1-θ)) < jL := by
    change -(b*(1-θ)) < -b+d
    rw [show -(b*(1-θ)) = -b+b*θ by ring]
    linarith only [hd.1]

  have hjUC :
      jU < b*(1-θ) := by
    change b-d < b*(1-θ)
    rw [show b*(1-θ) = b-b*θ by ring]
    linarith only [hd.1]

  refine ⟨hjL,hjU,
    fun t ht => (hLo t ht).2,
    hUpperAgree,hBefore,hCards,
    hCentral,hEnds.1,hEnds.2,?_⟩

  -- Exhaust the physical closed height interval.
  -- Each branch retains its own literal zero.

  intro y hy

  by_cases H : y ≤ jL

  · have H' : y ≤ -b+d := H

    have ht : y+b ∈ Ico 0 η :=
      ⟨by linarith only [hy.1],
       by linarith only [H',hd.2]⟩

    have E :=
      hEndLo (y+b) ⟨ht.1,ht.2.le⟩

    have hf : f y = glo (y+b) := by
      simpa only [show -b+(y+b) = y by ring]
        using (hCards (y+b) ht).1

    rw [hf]

    exact ⟨hRange (y+b) _
      ⟨ht.1,ht.2.le⟩ E.1 E.2.1,
      by simpa only [show -b+(y+b) = y by ring]
        using E.2.2⟩

  by_cases J : jU ≤ y

  · have J' : b-d ≤ y := J

    have ht : b-y ∈ Ico 0 η :=
      ⟨sub_nonneg.mpr hy.2,
       by linarith only [J',hd.2]⟩

    have E :=
      hEndHi (b-y) ⟨ht.1,ht.2.le⟩

    have hf : f y = ghi (b-y) := by
      simpa only [show b-(b-y) = y by ring]
        using (hCards (b-y) ht).2

    rw [hf]

    exact ⟨hRange (b-y) _
      ⟨ht.1,ht.2.le⟩ E.1 E.2.1,
      by simpa only [show b-(b-y) = y by ring]
        using E.2.2⟩

  · have hyC :
        y ∈ Ioo (-(b*(1-θ))) (b*(1-θ)) :=
      ⟨hjLC.trans (lt_of_not_ge H),
       (lt_of_not_ge J).trans hjUC⟩

    rw [hCentral hyC]

    have E := hχ y hyC

    exact ⟨⟨haℓ.trans E.1.1.le,E.1.2.le⟩,
      E.2⟩

end
end Nuttall.DeficitII
