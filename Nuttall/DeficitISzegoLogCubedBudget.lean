import Nuttall.DeficitISzegoPhysicalTube

/-! Numerical bridge from a genuine log-squared saddle reserve to a
log-cubed Cauchy radius. This is not the physical saddle producer or
the §10 sign theorem. The old log-squared first-order construction is
not changed. -/

noncomputable section

namespace Nuttall.DeficitI
namespace SzegoPhysicalTube
open Set PhysicalCutClearance OuterLog

set_option maxHeartbeats 700000 in
theorem scaledCorrectionBudget_at_log_cubed_radius {q μ : ℝ}
    (hq : 0 < q) (hμ : 0 < μ)
    (h₁ : 1 ≤ Real.log q) (hlarge : 1290240/μ ≤ Real.log q) :
    let ρ := 1/(Real.log q)^3
    let Λ := μ*q/(Real.log q)^3
    0 < ρ ∧ ρ ≤ 1 ∧ 128 < Λ ∧ physicalCorrectionBudget Λ ≤ ρ := by
  intro ρ Λ
  let ℓ := Real.log q
  have hℓ : 0 < ℓ := zero_lt_one.trans_le h₁
  have H := Real.pow_div_factorial_le_exp ℓ hℓ.le 7
  norm_num at H
  rw [show Real.exp ℓ = q from Real.exp_log hq] at H
  have hμℓ : 1290240 ≤ ℓ*μ := (div_le_iff₀ hμ).mp hlarge
  have hlarge' : 256*ℓ^3 ≤ Λ := by
    change 256*ℓ^3 ≤ μ*q/ℓ^3
    apply (le_div_iff₀ (by positivity)).mpr
    have Hq := mul_le_mul_of_nonneg_left H hμ.le
    have Hℓ := mul_le_mul_of_nonneg_left hμℓ (by positivity : 0 ≤ ℓ^6)
    nlinarith only [Hq,Hℓ]
  have hℓsq : 1 ≤ ℓ^2 := by nlinarith only [h₁,sq_nonneg (ℓ-1)]
  have hℓcube : 1 ≤ ℓ^3 := hℓsq.trans (by
    calc
      ℓ^2 = ℓ^2*1 := by ring
      _ ≤ ℓ^2*ℓ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg ℓ)
      _ = ℓ^3 := by ring)
  have hΛ : 128 < Λ := by linarith only [hlarge',hℓcube]
  have hρ : 0 < ρ := by change 0 < 1/ℓ^3; positivity
  have hρ₁ : ρ ≤ 1 := (div_le_one (by positivity : 0 < ℓ^3)).mpr hℓcube
  refine ⟨hρ,hρ₁,hΛ,(physicalCorrectionBudget_le_div hΛ.le).trans ?_⟩
  change 73/Λ ≤ 1/ℓ^3
  apply (div_le_div_iff₀ (by linarith only [hΛ]) (by positivity)).mpr
  nlinarith only [hlarge',hℓcube]

set_option maxHeartbeats 1000000 in
theorem log_cubed_radius_of_log_squared_saddle_reserve
    {q a d c κ M : ℝ} (hq : 0 < q) (hc : 0 < c) (hκ : 0 < κ) (hM : 0 < M)
    (h₁ : 1 ≤ Real.log q) (h₄ : 4/c ≤ Real.log q)
    (hMℓ : 2*M/c ≤ Real.log q)
    (hlarge : 1290240/(κ*c/4) ≤ Real.log q)
    (ha : c/(Real.log q)^2 ≤ a) (hd : κ*q ≤ d) :
    let ρ := 1/(Real.log q)^3
    let Λ := (κ*c/4)*q/(Real.log q)^3
    0 < ρ ∧ ρ ≤ 1 ∧ 128 < Λ ∧ physicalCorrectionBudget Λ ≤ ρ ∧
      M*ρ ≤ a/2 ∧ Λ ≤ d*(a/2-ρ) := by
  intro ρ Λ
  let ℓ := Real.log q
  have hℓ : 0 < ℓ := zero_lt_one.trans_le h₁
  have b₂ : 0 < ℓ^2 := by positivity
  have b₃ : 0 < ℓ^3 := by positivity
  have hsr : ρ ≤ c/(4*ℓ^2) := by
    change 1/ℓ^3 ≤ c/(4*ℓ^2)
    apply (div_le_div_iff₀ b₃ (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp h₄) b₂.le
    nlinarith only [hh]
  have hroom' : M*ρ ≤ c/(2*ℓ^2) := by
    change M*(1/ℓ^3) ≤ c/(2*ℓ^2)
    rw [mul_one_div]
    apply (div_le_div_iff₀ b₃ (by positivity)).mpr
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hc).mp hMℓ) b₂.le
    nlinarith only [hh]
  have hquarter : 0 < c/(4*ℓ^2) := by positivity
  have h1a : c/(4*ℓ^2) + c/(4*ℓ^2) ≤ a/2 := by
    have hdiv : c/(4*ℓ^2) + c/(4*ℓ^2) = (c/ℓ^2)/2 := by
      field_simp <;> ring
    rw [hdiv]
    exact div_le_div_of_nonneg_right ha (by norm_num)
  have haρ : c/(4*ℓ^2) ≤ a/2-ρ := by linarith only [h1a,hsr]
  have hdpos : 0 < d := (mul_pos hκ hq).trans_le hd
  have hΛd : Λ ≤ d*(a/2-ρ) := by
    calc
      Λ = (κ*q)*(c/(4*ℓ^3)) := by
        change (κ*c/4)*q/ℓ^3 = _
        field_simp <;> ring
      _ ≤ (κ*q)*(c/(4*ℓ^2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hκ.le hq.le)
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have hh := mul_le_mul_of_nonneg_left h₁
          (show 0 ≤ 4*c*ℓ^2 by positivity)
        nlinarith only [hh]
      _ ≤ d*(c/(4*ℓ^2)) := mul_le_mul_of_nonneg_right hd hquarter.le
      _ ≤ d*(a/2-ρ) := mul_le_mul_of_nonneg_left haρ hdpos.le
  obtain ⟨hr,hunit,hbig,hsmall⟩ :=
    scaledCorrectionBudget_at_log_cubed_radius hq (show 0 < κ*c/4 by positivity) h₁ hlarge
  refine ⟨hr,hunit,hbig,hsmall,hroom'.trans ?_,hΛd⟩
  calc
    c/(2*ℓ^2) = (c/ℓ^2)/2 := by field_simp <;> ring
    _ ≤ a/2 := div_le_div_of_nonneg_right ha (by norm_num)

end SzegoPhysicalTube
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.SzegoPhysicalTube.scaledCorrectionBudget_at_log_cubed_radius
#print axioms Nuttall.DeficitI.SzegoPhysicalTube.log_cubed_radius_of_log_squared_saddle_reserve
