import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace Nuttall

/-- All upward bounds are absolute quantities in units of 1/D. The
Legendre sum is the sole signed lower bound. -/
structure SchurScoreUnits where
  scale : ℕ
  firstError : ℕ
  correction : ℕ
  opposite : ℕ
  sameOther : ℕ
  coupling : ℕ
  firstCoupling : ℕ
  uOverN : ℕ
  lowerLegendre : ℤ

def SchurScoreUnits.gapUnits (s : SchurScoreUnits) : ℤ :=
  (s.scale:ℤ)-s.firstError-s.correction-s.sameOther

def SchurScoreUnits.check (s : SchurScoreUnits) : Bool :=
  decide (0 < s.scale ∧
    s.firstError+s.correction+s.opposite < s.scale ∧
    s.firstError+s.correction+s.sameOther < s.scale ∧
    ((s.uOverN:ℤ)+s.correction-s.lowerLegendre)*s.gapUnits+
      ((s.coupling:ℤ)+s.firstCoupling)^2 < (s.scale:ℤ)*s.gapUnits)

/-- The three real Schur tests follow from an integer comparison. In
particular, the gap is checked for strict positivity before clearing it. -/
theorem SchurScoreUnits.thresholds_of_check (s : SchurScoreUnits) (hc : s.check = true) :
    let D : ℝ := s.scale
    let e := ((s.firstError:ℝ)+s.correction)/D
    let O := (s.opposite:ℝ)/D
    let P := (s.sameOther:ℝ)/D
    let F := ((s.coupling:ℝ)+s.firstCoupling)/D
    e+O < 1 ∧ 0 < 1-e-P ∧
      (s.uOverN:ℝ)/D+(s.correction:ℝ)/D-(s.lowerLegendre:ℝ)/D+F^2/(1-e-P) < 1 := by
  simp only [SchurScoreUnits.check,decide_eq_true_eq] at hc
  obtain ⟨hD,hO,hP,hF⟩ := hc
  let D : ℝ := s.scale
  let Δ : ℝ := s.gapUnits
  have hD' : 0 < D := by change 0 < (s.scale:ℝ); exact_mod_cast hD
  have hO' : (s.firstError:ℝ)+s.correction+s.opposite < D := by
    change (s.firstError:ℝ)+s.correction+s.opposite < (s.scale:ℝ)
    exact_mod_cast hO
  have hP' : (s.firstError:ℝ)+s.correction+s.sameOther < D := by
    change (s.firstError:ℝ)+s.correction+s.sameOther < (s.scale:ℝ)
    exact_mod_cast hP
  have hΔeq : Δ = D-s.firstError-s.correction-s.sameOther := by
    simp [Δ,D,SchurScoreUnits.gapUnits]
  have hΔ : 0 < Δ := by rw [hΔeq]; linarith only [hP']
  have hgap : 1-((s.firstError:ℝ)+s.correction)/D-(s.sameOther:ℝ)/D = Δ/D := by
    rw [hΔeq]
    field_simp [hD'.ne']
    ring
  have hF' : ((s.uOverN:ℝ)+s.correction-s.lowerLegendre)*Δ+
      ((s.coupling:ℝ)+s.firstCoupling)^2 < D*Δ := by
    change ((s.uOverN:ℝ)+s.correction-s.lowerLegendre)*(s.gapUnits:ℝ)+
      ((s.coupling:ℝ)+s.firstCoupling)^2 < (s.scale:ℝ)*(s.gapUnits:ℝ)
    exact_mod_cast hF
  change ((s.firstError:ℝ)+s.correction)/D+(s.opposite:ℝ)/D < 1 ∧
    0 < 1-((s.firstError:ℝ)+s.correction)/D-(s.sameOther:ℝ)/D ∧
    (s.uOverN:ℝ)/D+(s.correction:ℝ)/D-(s.lowerLegendre:ℝ)/D+
      ((((s.coupling:ℝ)+s.firstCoupling)/D)^2)/
        (1-((s.firstError:ℝ)+s.correction)/D-(s.sameOther:ℝ)/D) < 1
  refine ⟨?_,?_,?_⟩
  · rw [← add_div]
    exact (div_lt_one hD').2 hO'
  · rw [hgap]
    exact div_pos hΔ hD'
  · rw [hgap]
    calc
      _ = (((s.uOverN:ℝ)+s.correction-s.lowerLegendre)*Δ+
          ((s.coupling:ℝ)+s.firstCoupling)^2)/(D*Δ) := by
        field_simp [hD'.ne',hΔ.ne'] <;> ring
      _ < D*Δ/(D*Δ) := div_lt_div_of_pos_right hF' (mul_pos hD' hΔ)
      _ = _ := div_self (mul_ne_zero hD'.ne' hΔ.ne')

#print axioms SchurScoreUnits.thresholds_of_check

end Nuttall
