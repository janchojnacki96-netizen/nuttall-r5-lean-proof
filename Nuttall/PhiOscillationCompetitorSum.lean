import Nuttall.PhiOscillationBandCoordinate
import Nuttall.PhiOscillationCompetitorGap
import Nuttall.PhiOscillationNonlocalBound
import Nuttall.PhiOscillationThetaSumBound

namespace Nuttall

open Complex

/-- Assemble the three parameter ranges on a band. The two explicit
inequalities involving γ state that the band center is sufficiently far
from the fixed-contour phase losses. -/
theorem phiOscillation_competitor_sum_le {H : ℝ → ℝ} {τ h b₁ b₂ B : ℝ}
    (hτ : 0 < τ) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hB : 0 ≤ B)
    (hgap : 0 < b₁-b₂*h^2)
    (hzero : H 0 = -Real.log (Real.pi/2))
    (hquad : ∀ x : ℝ, |x| ≤ τ → b₁*x^2 ≤ H 0-H x ∧ H 0-H x ≤ b₂*x^2) :
    let a (x : ℝ) := (1/(Real.pi/2))*Real.exp x
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ {k n : ℕ} {x : ℝ}, 0 < k → 0 < n →
        (∀ y : ℝ, |y| ≤ τ →
          ‖phiOscillationCoefficient k ((k:ℂ)*(a y:ℂ))‖ ≤
            B*(k:ℝ)^2*Real.exp ((k:ℝ)*H y)) →
        |x| ≤ τ → |x| ≤ h/(n:ℝ) → 1+h ≤ 2*(n:ℝ)/((n:ℝ)+1) →
        H 0-H x ≤ γ/2 → (b₁-b₂*h^2)/(n:ℝ)^2 ≤ γ/2 →
        let s := Real.log ((k:ℝ)*(1/(Real.pi/2))/(Real.pi*(n:ℝ)^2))
        (∑' j : ℕ, if j = n then 0 else
          ‖phiOscillationCoefficient k (phiComplexCoordinate j (((s+x)/4:ℝ):ℂ))‖) ≤
          C*(n:ℝ)*(k:ℝ)^2*Real.exp ((k:ℝ)*(H x-(b₁-b₂*h^2)/(n:ℝ)^2)) := by
  let a (x : ℝ) := (1/(Real.pi/2))*Real.exp x
  let lo := a (-τ)
  let hi := a τ
  have ha0 (y : ℝ) : 0 < a y := by unfold a; positivity
  have ha (u v : ℝ) (huv : u ≤ v) : a u ≤ a v := by
    unfold a
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huv) (by positivity)
  have hlo : lo < 1/(Real.pi/2) := by
    change (1/(Real.pi/2))*Real.exp (-τ) < _
    simpa only [mul_one] using mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hτ))
      (show 0 < 1/(Real.pi/2) by positivity)
  have hhi : 1/(Real.pi/2) < hi := by
    change _ < (1/(Real.pi/2))*Real.exp τ
    simpa only [mul_one] using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr hτ)
      (show 0 < 1/(Real.pi/2) by positivity)
  obtain ⟨D,γ,β,hD,hγ,hβ,hlow,hhigh⟩ := exists_phiOscillation_nonlocal_bounds hlo hhi
  obtain ⟨S,hS,hsum⟩ := exists_phiOscillation_theta_sum_le (aHi := hi)
    (ha0 (-τ)) (ha (-τ) τ (by linarith)) hβ
  let E := max B (D*(1+lo)^2)
  have hE : 0 ≤ E := hB.trans (le_max_left _ _)
  refine ⟨S*(E+D),γ,by positivity,hγ,?_⟩
  intro k n x hk hn hlocal hx hband hsep hnear hsmall
  let c := (b₁-b₂*h^2)/(n:ℝ)^2
  let T := (k:ℝ)^2*Real.exp ((k:ℝ)*(H x-c))
  let Aj (j : ℕ) := a x*((j:ℝ)/(n:ℝ))^2
  let g (j : ℕ) := if j = n then 0 else
    ‖phiOscillationCoefficient k ((k:ℂ)*(Aj j:ℂ))‖
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk' : 0 ≤ (k:ℝ) := by positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hnot : -Real.log (Real.pi/2)-γ ≤ H x-c := by
    change c ≤ γ/2 at hsmall
    linarith only [hzero,hnear,hsmall]
  have hexp : (k:ℝ)^2*Real.exp ((k:ℝ)*(-Real.log (Real.pi/2)-γ)) ≤ T :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hnot hk'))
      (sq_nonneg _)
  have hg0 (j : ℕ) : 0 ≤ g j := by unfold g; split <;> positivity
  have hjpos (j : ℕ) (hj : 0 < j) : 0 < Aj j := by
    have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
    unfold Aj
    exact mul_pos (ha0 x) (sq_pos_of_pos (div_pos hj' hn'))
  have hjzero : g 0 = 0 := by
    simp [g, Aj, phiOscillationCoefficient_zero_parameter]
  have hloBound (j : ℕ) (hj : Aj j ≤ hi) : g j ≤ E*T := by
    by_cases hEq : j = n
    · simpa [g,hEq] using mul_nonneg hE hT
    by_cases hPos : 0 < j
    · rw [show g j = ‖phiOscillationCoefficient k ((k:ℂ)*(Aj j:ℂ))‖ by simp [g,hEq]]
      by_cases hbelow : Aj j ≤ lo
      · have hb := hlow k hk.ne' (Aj j) (hjpos j hPos) hbelow
        have hpoly : (1+Aj j)^2 ≤ (1+lo)^2 :=
          pow_le_pow_left₀ (by linarith [hjpos j hPos]) (by linarith) 2
        calc
          _ ≤ D*(k:ℝ)^2*(1+lo)^2*Real.exp ((k:ℝ)*(-Real.log (Real.pi/2)-γ)) :=
            hb.trans (by gcongr)
          _ = (D*(1+lo)^2)*((k:ℝ)^2*Real.exp ((k:ℝ)*(-Real.log (Real.pi/2)-γ))) := by ring
          _ ≤ E*T := mul_le_mul (le_max_right _ _) hexp (by positivity) hE
      · let y := x+2*Real.log ((j:ℝ)/(n:ℝ))
        have hyEq : a y = Aj j := phiOscillation_shifted_parameter_eq hn hPos
        have hyl : -τ ≤ y := by
          by_contra! hy
          have : a y ≤ lo := ha y (-τ) hy.le
          exact hbelow (hyEq ▸ this)
        have hyu : y ≤ τ := by
          by_contra! hy
          have hstrict : hi < a y :=
            mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hy) (by positivity)
          exact (not_lt_of_ge hj) (hyEq ▸ hstrict)
        have hy : |y| ≤ τ := abs_le.mpr ⟨hyl,hyu⟩
        have hm := phiOscillation_local_competitor_height_gap hn hPos hEq
          (α := 1) zero_le_one hb₁ hb₂ hsep hband hx hy hquad
        have hyH : H y ≤ H x-c := by
          change (b₁*1^2-b₂*h^2)/(n:ℝ)^2 ≤ H x-H y at hm
          norm_num at hm
          change (b₁-b₂*h^2)/(n:ℝ)^2 ≤ H x-H y at hm
          unfold c
          linarith only [hm]
        rw [← hyEq]
        have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hyH hk')
        have hm := mul_le_mul (le_max_left B (D*(1+lo)^2)) he (Real.exp_nonneg _) hE
        exact (hlocal y hy).trans (by
          unfold T
          simpa only [mul_assoc, mul_left_comm, mul_comm] using
            mul_le_mul_of_nonneg_left hm (sq_nonneg (k:ℝ)))
    · have hz : j = 0 := by omega
      simpa [hz,hjzero] using mul_nonneg hE hT
  have hhiBound (j : ℕ) (hj : hi < Aj j) :
      g j ≤ (D*T)*((1+Aj j)^2*Real.exp (-(k:ℝ)*β*(Aj j-hi))) := by
    by_cases hEq : j = n
    · simpa [g,hEq] using (show 0 ≤ (D*T)*((1+Aj j)^2*
        Real.exp (-(k:ℝ)*β*(Aj j-hi))) by positivity)
    rw [show g j = ‖phiOscillationCoefficient k ((k:ℂ)*(Aj j:ℂ))‖ by simp [g,hEq]]
    have hh := hhigh k hk.ne' (Aj j) ((ha0 τ).trans hj) hj.le
    rw [mul_sub, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg] at hh
    calc
      _ ≤ D*((k:ℝ)^2*Real.exp ((k:ℝ)*(-Real.log (Real.pi/2)-γ)))*
            ((1+Aj j)^2*Real.exp (-(k:ℝ)*β*(Aj j-hi))) := by
        refine hh.trans_eq ?_
        rw [show -((k:ℝ)*(β*(Aj j-hi))) = -(k:ℝ)*β*(Aj j-hi) by ring]
        ring
      _ ≤ _ := by gcongr
  obtain ⟨_,hb⟩ := hsum hn1 (ha (-τ) x (abs_le.mp hx).1) (ha x τ (abs_le.mp hx).2)
    (mul_nonneg hE hT) (mul_nonneg hD.le hT) hk.ne' g hg0 hloBound hhiBound
  have hcoord (j : ℕ) := phiComplexCoordinate_at_band (j := j) (x := x) hk hn
    (show 0 < 1/(Real.pi/2) by positivity)
  change (∑' j : ℕ, if j = n then 0 else ‖phiOscillationCoefficient k
    (phiComplexCoordinate j (((Real.log ((k:ℝ)*(1/(Real.pi/2))/(Real.pi*(n:ℝ)^2))+x)/4:ℝ):ℂ))‖) ≤ _
  simp_rw [hcoord]
  change (∑' j : ℕ, g j) ≤ _
  exact hb.trans_eq (by unfold T c; ring)

#print axioms phiOscillation_competitor_sum_le

end Nuttall
