import Nuttall.DeficitIIFiveRankGeometry
import Nuttall.DeficitIICentralScale
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set Filter
open scoped Topology

noncomputable section

open private tempoA16_rank_near
  from Nuttall.DeficitIIFiveRankGeometry

theorem eventually_a56_five_rank_indices
    (t₀ : ℝ)
    (W : ℕ → ℝ)
    (hW : ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,
        W q = tempoPhysicalW q hq t₀) :

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (j : Fin 5),

        let e₀ := tempoPhysicalEps q hq t₀
        let p := tempoCandidateRank W
          (tempoA16U W) q j.val
        let lam₀ := 1+e₀*tempoA16CentralU e₀

        2 ≤ p ∧

        |(p:ℝ)/(q:ℝ)-lam₀| ≤ 4/(q:ℝ) ∧

        |((p-1:ℕ):ℝ)/(q:ℝ)-lam₀|
          ≤ 5/(q:ℝ) := by

  have hL : 0 < tempoA16L := by
    unfold tempoA16L
    positivity

  filter_upwards [
    hW,
    eventually_ge_atTop (2:ℕ),
    eventually_tempo_physicalEps_small t₀
      (show 0 < 1/(4*tempoA16L) by positivity)
    ] with q HW hq₂ HSmall

  intro hq j e₀ p lam₀

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have he₀ := tempo_physicalEps_pos q hq t₀

  have heL : e₀*tempoA16L ≤ 1/4 := by
    have H := (lt_div_iff₀
      (show 0 < 4*tempoA16L by positivity)).mp
        (HSmall hq)
    nlinarith only [H]

  let v := tempoA16CentralU e₀

  have hv := tempoA16_central_spec he₀.le heL

  have hvp : 0 < v := by
    linarith only [hv.1.1]

  have hU : tempoA16U W q = v := by
    unfold tempoA16U
    rw [HW hq] <;> rfl

  have hWq : 0 < W q := by
    rw [HW hq]
    exact tempo_physicalW_pos q hq t₀

  have heq : e₀ = 1/W q := by
    rw [HW hq] <;> rfl

  have hsol :
      2/(2*v) =
        1+e₀*(Real.log v+1-tempoSaddleC) := by
    calc
      2/(2*v) = 1/v := by field_simp [hvp.ne']
      _ = _ := hv.2

  have hh : v = lam₀*(2*v)/(2+e₀*(2*v)) := by
    apply (eq_div_iff
      (show 0 < 2+e₀*(2*v) by positivity).ne').2
    change v*(2+e₀*(2*v)) =
      (1+e₀*v)*(2*v)
    ring

  obtain ⟨_,hLam⟩ :=
    tempo_central_scale
      hWq (show 0 < 2*v by positivity)
      heq (show v = 2*v-v by ring)
      rfl hh hsol

  have hp :
      p = ⌊(q:ℝ)*lam₀⌋₊+j.val := by
    unfold p tempoCandidateRank tempoScaleDenom
    rw [hU,← hLam]

  have hlam₀ : 1 ≤ lam₀ := by
    change 1 ≤ 1+e₀*v
    linarith only [mul_nonneg he₀.le hvp.le]

  have hj : j.val ≤ 4 := by
    have := j.isLt
    omega

  have hpq : q ≤ p := by
    have H : q ≤ ⌊(q:ℝ)*lam₀⌋₊ :=
      (Nat.le_floor_iff' hq.ne').2 (by
        nlinarith only [
          mul_le_mul_of_nonneg_left hlam₀ hqR.le])
    omega

  have hp₂ := hq₂.trans hpq

  have hNear :=
    tempoA16_rank_near hq
      (show 0 ≤ lam₀ by linarith)
      hj hp

  have hcast :
      ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by
    rw [Nat.cast_sub (show 1 ≤ p by omega),
      Nat.cast_one]

  have hPrev :
      |((p-1:ℕ):ℝ)/(q:ℝ)-(p:ℝ)/(q:ℝ)|
        = 1/(q:ℝ) := by
    rw [hcast,← sub_div,
      show (p:ℝ)-1-(p:ℝ) = -1 by ring,
      neg_div,abs_neg,
      abs_of_nonneg (by positivity)]

  refine ⟨hp₂,hNear,?_⟩

  calc
    _ = |(((p-1:ℕ):ℝ)/(q:ℝ)-(p:ℝ)/(q:ℝ))+
          ((p:ℝ)/(q:ℝ)-lam₀)| := by
            congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 1/(q:ℝ)+4/(q:ℝ) := by
      rw [hPrev]
      exact add_le_add (le_refl _) hNear
    _ = _ := by ring

end
end Nuttall.DeficitII
