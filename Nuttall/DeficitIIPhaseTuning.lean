import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Tempo §9: quantitative tuning of a real phase lift at a fixed order.

Only continuity on the closed interval, differentiability on its interior,
 and a uniform one-sided derivative bound are required. No complex argument
 or branch of a logarithm is constructed in this module.
-/

namespace Nuttall.DeficitII

open Set

/-- Signed secant estimates from the real mean value theorem. -/
private theorem phaseTuning_secant_bounds
    (phase phase' : ℝ → ℝ) (a b k : ℝ)
    (hcont : ContinuousOn phase (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt phase (phase' t) t)
    (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hxy : x ≤ y) :
    ((∀ t ∈ Ioo a b, k ≤ phase' t) →
      k * (y - x) ≤ phase y - phase x) ∧
    ((∀ t ∈ Ioo a b, phase' t ≤ -k) →
      phase y - phase x ≤ -k * (y - x)) := by
  rcases eq_or_lt_of_le hxy with heq | hlt
  · subst y
    simp
  have hsub : Icc x y ⊆ Icc a b := by
    intro t ht
    exact ⟨le_trans hx.1 ht.1, le_trans ht.2 hy.2⟩
  have hsub' : Ioo x y ⊆ Ioo a b := by
    intro t ht
    exact ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩
  obtain ⟨z, hz, hz'⟩ :=
    exists_hasDerivAt_eq_slope phase phase' hlt (hcont.mono hsub)
      (fun t ht => hderiv t (hsub' ht))
  have hpos : 0 < y - x := sub_pos.mpr hlt
  have heq' : phase' z * (y - x) = phase y - phase x :=
    (eq_div_iff (ne_of_gt hpos)).mp hz'
  constructor
  · intro hup
    calc
      k * (y - x) ≤ phase' z * (y - x) :=
        mul_le_mul_of_nonneg_right (hup z (hsub' hz)) hpos.le
      _ = phase y - phase x := heq'
  · intro hdown
    calc
      phase y - phase x = phase' z * (y - x) := heq'.symm
      _ ≤ -k * (y - x) :=
        mul_le_mul_of_nonneg_right (hdown z (hsub' hz)) hpos.le

/-- Hit any target in the guaranteed phase range. The same real lift is
used for both derivative directions. The displacement bound is quantitative
and includes the case where the target is already reached at the center. -/
theorem phaseTuning_hit_of_deriv
    (phase phase' : ℝ → ℝ) (center R k target : ℝ)
    (hR : 0 ≤ R) (hk : 0 < k)
    (hcont : ContinuousOn phase (Icc (center - R) (center + R)))
    (hderiv : ∀ t ∈ Ioo (center - R) (center + R),
      HasDerivAt phase (phase' t) t)
    (hsign :
      (∀ t ∈ Ioo (center - R) (center + R), k ≤ phase' t) ∨
      (∀ t ∈ Ioo (center - R) (center + R), phase' t ≤ -k))
    (htarget : |target - phase center| ≤ k * R) :
    ∃ t ∈ Icc (center - R) (center + R),
      phase t = target ∧ |t - center| ≤ |target - phase center| / k := by
  let s : ℝ := |target - phase center| / k
  have hs0 : 0 ≤ s := div_nonneg (abs_nonneg _) hk.le
  have hsR : s ≤ R := by
    change |target - phase center| / k ≤ R
    apply (div_le_iff₀ hk).2
    rw [mul_comm R k]
    exact htarget
  have hmul : k * s = |target - phase center| := by
    dsimp [s]
    rw [mul_comm k, div_mul_cancel₀ _ (ne_of_gt hk)]
  have hnegmul : -k * s = -|target - phase center| := by
    rw [neg_mul, hmul]
  have hcenter : center ∈ Icc (center - R) (center + R) :=
    ⟨by linarith, by linarith⟩
  have hsub : Icc (center - s) (center + s) ⊆
      Icc (center - R) (center + R) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have horder : center - s ≤ center + s := by linarith
  have hleft : center - s ∈ Icc (center - R) (center + R) :=
    hsub (left_mem_Icc.mpr horder)
  have hright : center + s ∈ Icc (center - R) (center + R) :=
    hsub (right_mem_Icc.mpr horder)
  have hL := phaseTuning_secant_bounds phase phase' (center - R)
    (center + R) k hcont hderiv (center - s) center hleft hcenter
    (by linarith)
  have hU := phaseTuning_secant_bounds phase phase' (center - R)
    (center + R) k hcont hderiv center (center + s) hcenter hright
    (by linarith)
  have heqL : center - (center - s) = s := by ring
  have heqU : center + s - center = s := by ring
  rw [heqL] at hL
  rw [heqU] at hU
  have htargetU : target - phase center ≤ |target - phase center| :=
    le_abs_self _
  have htargetL : -|target - phase center| ≤ target - phase center :=
    (abs_le.mp (le_refl |target - phase center|)).1
  have hhit : target ∈ phase '' Icc (center - s) (center + s) := by
    rcases hsign with hup | hdown
    · have hL' := hL.1 hup
      have hU' := hU.1 hup
      rw [hmul] at hL' hU'
      have ht : target ∈ Icc (phase (center - s)) (phase (center + s)) :=
        ⟨by linarith, by linarith⟩
      exact intermediate_value_Icc horder (hcont.mono hsub) ht
    · have hL' := hL.2 hdown
      have hU' := hU.2 hdown
      rw [hnegmul] at hL' hU'
      have ht : target ∈ Icc (phase (center + s)) (phase (center - s)) :=
        ⟨by linarith, by linarith⟩
      exact intermediate_value_Icc' horder (hcont.mono hsub) ht
  obtain ⟨t, ht, htval⟩ := hhit
  refine ⟨t, hsub ht, htval, ?_⟩
  change |t - center| ≤ s
  exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Tempo §9 window of radius `10/q`, for an explicit derivative margin
`κ*q`. In particular one may instantiate the same theorem twice at the
same fixed phase function, once at an odd and once at an even multiple of π. -/
theorem phaseTuning_hit_window
    (phase phase' : ℝ → ℝ) (epsc q κ target : ℝ)
    (hq : 0 < q) (hκ : 0 < κ)
    (hcont : ContinuousOn phase (Icc (epsc - 10 / q) (epsc + 10 / q)))
    (hderiv : ∀ t ∈ Ioo (epsc - 10 / q) (epsc + 10 / q),
      HasDerivAt phase (phase' t) t)
    (hsign :
      (∀ t ∈ Ioo (epsc - 10 / q) (epsc + 10 / q), κ * q ≤ phase' t) ∨
      (∀ t ∈ Ioo (epsc - 10 / q) (epsc + 10 / q), phase' t ≤ -(κ * q)))
    (htarget : |target - phase epsc| ≤ 10 * κ) :
    ∃ t ∈ Icc (epsc - 10 / q) (epsc + 10 / q),
      phase t = target ∧ |t - epsc| ≤ |target - phase epsc| / (κ * q) := by
  have hR : 0 ≤ (10 : ℝ) / q := div_nonneg (by norm_num) hq.le
  have hprod : κ * q * (10 / q) = 10 * κ := by
    field_simp [ne_of_gt hq] <;> ring
  apply phaseTuning_hit_of_deriv phase phase' epsc (10 / q) (κ * q)
    target hR (mul_pos hκ hq) hcont hderiv hsign
  rw [hprod]
  exact htarget

end Nuttall.DeficitII
