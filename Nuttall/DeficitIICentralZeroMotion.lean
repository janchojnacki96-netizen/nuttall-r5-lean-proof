import Nuttall.DeficitIICentralAmplitudeZero
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set

noncomputable section

/-- Quantitative motion of two zeros of the SAME
amplitude on a common physical rectangle. -/
theorem d48_zero_motion
    (H DE DL : ℝ → ℝ → ℝ)
    {B q e₀ l e₁ e₂ lam₁ lam₂ K N : ℝ}
    (hB : 0 < B)
    (hq : 0 < q)
    (he₀ : 0 < e₀)
    (hK : 0 ≤ K)
    (hN : 0 ≤ N)
    (hhalf : e₀/2 ≤ l)
    (he₁ : e₁ ∈ Icc l e₀)
    (he₂ : e₂ ∈ Icc l e₀)
    (hlam : lam₁ < lam₂)

    (hzero₁ : H e₁ lam₁ = 0)
    (hzero₂ : H e₂ lam₂ = 0)

    (hE : ∀ e ∈ Icc l e₀,
      ∀ lam ∈ Icc lam₁ lam₂,

      HasDerivAt (fun t => H t lam)
        (DE e lam) e ∧

      |DE e lam+2*B*q*e| ≤
        K*q*e^2+(N+2)/e ∧

      DE e lam ≤ -B*q*e)

    (hL : ∀ e ∈ Icc l e₀,
      ∀ lam ∈ Icc lam₁ lam₂,

      HasDerivAt (fun t => H e t)
        (DL e lam) lam ∧

      |DL e lam-2*B*q*e| ≤
        K*q*e^2+N ∧

      B*q*e ≤ DL e lam) :

    let R :=
      2*K*q*e₀^2+2*(N+2)/e₀+N+
        2*B*q*(e₀-l)

    e₁ < e₂ ∧

    |(e₂-e₁)-(lam₂-lam₁)| ≤
      (R/(B*q*e₀/2))*(lam₂-lam₁) := by

  intro R

  have hlpos : 0 < l :=
    (by positivity : 0 < e₀/2).trans_le hhalf

  have hl₂ : lam₂ ∈ Icc lam₁ lam₂ :=
    right_mem_Icc.mpr hlam.le

  -- Horizontal MVT on any subinterval
  -- of the same physical rectangle.
  have hSecE (x y : ℝ)
      (hx : x ∈ Icc l e₀)
      (hy : y ∈ Icc l e₀)
      (hxy : x < y) :

      ∃ u ∈ Ioo x y,
        DE u lam₂*(y-x) =
          H y lam₂-H x lam₂ := by

    have hmem (t : ℝ) (ht : t ∈ Icc x y) :
        t ∈ Icc l e₀ :=
      ⟨hx.1.trans ht.1,ht.2.trans hy.2⟩

    obtain ⟨u,hu,huEq⟩ :=
      exists_hasDerivAt_eq_slope
        (fun t => H t lam₂)
        (fun t => DE t lam₂)
        hxy
        (fun t ht =>
          ((hE t (hmem t ht) lam₂ hl₂).1).continuousAt.continuousWithinAt)
        (fun t ht =>
          (hE t
            (hmem t ⟨ht.1.le,ht.2.le⟩)
            lam₂ hl₂).1)

    exact ⟨u,hu,
      (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp
        huEq⟩

  -- Vertical MVT at the first actual zero.
  obtain ⟨v,hv,hvEq⟩ :=
    exists_hasDerivAt_eq_slope
      (fun t => H e₁ t)
      (fun t => DL e₁ t)
      hlam
      (fun t ht =>
        ((hL e₁ he₁ t ht).1).continuousAt.continuousWithinAt)
      (fun t ht =>
        (hL e₁ he₁ t
          ⟨ht.1.le,ht.2.le⟩).1)

  have hvMem : v ∈ Icc lam₁ lam₂ :=
    ⟨hv.1.le,hv.2.le⟩

  have hvProd :=
    (eq_div_iff (sub_ne_zero.mpr hlam.ne')).mp
      hvEq

  rw [hzero₁,sub_zero] at hvProd

  have hvPos : 0 < DL e₁ v :=
    (mul_pos (mul_pos hB hq) (hlpos.trans_le he₁.1)).trans_le (hL e₁ he₁ v hvMem).2.2

  have hAbove : 0 < H e₁ lam₂ := by
    rw [← hvProd]
    exact mul_pos hvPos (sub_pos.mpr hlam)

  -- The second zero must be to the right.
  have hMove : e₁ < e₂ := by

    by_contra! hle

    rcases lt_or_eq_of_le hle with hlt | heq

    · obtain ⟨u,hu,huEq⟩ :=
        hSecE e₂ e₁ he₂ he₁ hlt

      have huMem : u ∈ Icc l e₀ :=
        ⟨he₂.1.trans hu.1.le,
          hu.2.le.trans he₁.2⟩

      have huNeg : DE u lam₂ < 0 :=
        ((hE u huMem lam₂ hl₂).2.2).trans_lt
          (by
            have huPos := hlpos.trans_le huMem.1
            simpa only [neg_mul] using neg_neg_of_pos (mul_pos (mul_pos hB hq) huPos))

      rw [hzero₂,sub_zero] at huEq

      have J :=
        mul_neg_of_neg_of_pos huNeg
          (sub_pos.mpr hlt)

      linarith only [J,huEq,hAbove]

    · rw [← heq,hzero₂] at hAbove
      exact (lt_irrefl (0:ℝ)) hAbove

  obtain ⟨u,hu,huEq⟩ :=
    hSecE e₁ e₂ he₁ he₂ hMove

  have huMem : u ∈ Icc l e₀ :=
    ⟨he₁.1.trans hu.1.le,
      hu.2.le.trans he₂.2⟩

  have huPos : 0 < u :=
    hlpos.trans_le huMem.1

  have he₁pos : 0 < e₁ :=
    hlpos.trans_le he₁.1

  have hBalance :
      (-DE u lam₂)*(e₂-e₁) =
        DL e₁ v*(lam₂-lam₁) := by

    rw [hzero₂] at huEq
    linarith only [huEq,hvProd]

  have hDen :
      B*q*e₀/2 ≤ -DE u lam₂ := by

    have J :=
      mul_le_mul_of_nonneg_left
        (hhalf.trans huMem.1)
        (show 0 ≤ B*q by positivity)

    nlinarith only [
      J,(hE u huMem lam₂ hl₂).2.2]

  have hDenPos : 0 < B*q*e₀/2 := by
    positivity

  -- Bound the mismatch of the two slopes,
  -- using the quantitative D47 errors.
  have huSq : u^2 ≤ e₀^2 :=
    pow_le_pow_left₀ huPos.le huMem.2 2

  have heSq : e₁^2 ≤ e₀^2 :=
    pow_le_pow_left₀ he₁pos.le he₁.2 2

  have hInv : 1/u ≤ 2/e₀ := by

    apply (div_le_div_iff₀ huPos he₀).mpr

    nlinarith only [hhalf.trans huMem.1]

  have hPenalty :
      (N+2)/u ≤ 2*(N+2)/e₀ := by

    calc
      _ = (N+2)*(1/u) := by ring
      _ ≤ (N+2)*(2/e₀) :=
        mul_le_mul_of_nonneg_left hInv
          (by positivity)
      _ = _ := by ring

  have hErrE :
      |DE u lam₂+2*B*q*u| ≤
        K*q*e₀^2+2*(N+2)/e₀ :=

    ((hE u huMem lam₂ hl₂).2.1).trans
      (add_le_add
        (mul_le_mul_of_nonneg_left huSq
          (mul_nonneg hK hq.le))
        hPenalty)

  have hErrL :
      |DL e₁ v-2*B*q*e₁| ≤
        K*q*e₀^2+N :=

    ((hL e₁ he₁ v hvMem).2.1).trans
      (add_le_add_left
        (mul_le_mul_of_nonneg_left heSq
          (mul_nonneg hK hq.le)) N)

  have hDiff : |e₁-u| ≤ e₀-l := by
    exact abs_le.mpr
      ⟨by linarith only [he₁.1,huMem.2],
       by linarith only [he₁.2,huMem.1]⟩

  have hShift :
      |(2*B*q)*(e₁-u)| ≤
        2*B*q*(e₀-l) := by

    rw [abs_mul,abs_of_nonneg
      (show 0 ≤ 2*B*q by positivity)]

    exact mul_le_mul_of_nonneg_left hDiff
      (by positivity)

  have hMismatch :
      |DL e₁ v+DE u lam₂| ≤ R := by

    rw [show DL e₁ v+DE u lam₂ =
      (DL e₁ v-2*B*q*e₁)+
      (DE u lam₂+2*B*q*u)+
      (2*B*q)*(e₁-u) by ring]

    have J₁ :=
      abs_add_le
        (DL e₁ v-2*B*q*e₁)
        (DE u lam₂+2*B*q*u)

    have J₂ :=
      abs_add_le
        ((DL e₁ v-2*B*q*e₁)+
          (DE u lam₂+2*B*q*u))
        ((2*B*q)*(e₁-u))

    dsimp only [R]

    linarith only [J₁,J₂,hErrE,hErrL,hShift]

  -- Exact difference identity: no derivative
  -- of a zero-selection function is required.
  have hMotion :
      (-DE u lam₂)*
        ((e₂-e₁)-(lam₂-lam₁)) =
      (DL e₁ v+DE u lam₂)*
        (lam₂-lam₁) := by

    linarith only [hBalance,
      show (-DE u lam₂)*
          ((e₂-e₁)-(lam₂-lam₁)) =
        (-DE u lam₂)*(e₂-e₁)+
          DE u lam₂*(lam₂-lam₁) by ring,
      show (DL e₁ v+DE u lam₂)*
          (lam₂-lam₁) =
        DL e₁ v*(lam₂-lam₁)+
          DE u lam₂*(lam₂-lam₁) by ring]

  have hAbs := congrArg abs hMotion

  rw [abs_mul,abs_mul,
    abs_of_nonneg (hDenPos.le.trans hDen),
    abs_of_pos (sub_pos.mpr hlam)] at hAbs

  have hFinal :
      (B*q*e₀/2)*
        |(e₂-e₁)-(lam₂-lam₁)| ≤
          R*(lam₂-lam₁) := by

    calc
      _ ≤ (-DE u lam₂)*
          |(e₂-e₁)-(lam₂-lam₁)| :=
        mul_le_mul_of_nonneg_right hDen
          (abs_nonneg _)

      _ = _ := hAbs

      _ ≤ _ :=
        mul_le_mul_of_nonneg_right hMismatch
          (sub_nonneg.mpr hlam.le)

  refine ⟨hMove,?_⟩

  calc
    _ ≤ (R*(lam₂-lam₁))/(B*q*e₀/2) :=
      (le_div_iff₀ hDenPos).mpr
        (by simpa only [mul_comm] using hFinal)

    _ = _ := by ring

end
end Nuttall.DeficitII
