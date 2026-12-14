import Nuttall.DeficitIISaddleRemainderScaleAsymptotic

namespace Nuttall.DeficitII

open Filter

noncomputable section

/-- At the physical scale of D101 one may choose the Taylor tolerance
before passing to large q; the amplitude/outer Gaussian term and the
scaled Taylor term then fit one prescribed absolute tolerance. -/
theorem d102_physical_absolute_budget_small
    (t₀ X Y δ : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hδ : 0 < δ) :
    ∃ η > 0, ∀ᶠ q : ℕ in atTop, ∀ hq : 0 < q,
      let e₀ := tempoPhysicalEps q hq t₀
      ∀ e : ℝ, e₀/2 ≤ e → e ≤ 1 →
      η*e₀^2 ≤ 1 ∧
      X*c13Scale (q:ℝ) + Y*(η*e₀^2) ≤ δ*e₀^2 := by
  let τ := δ/(2*(X+1))
  let η := min (1/4:ℝ) (δ/(2*(Y+1)))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_d85_physical_saddle_scale_small t₀ hτ] with q Hq
  intro hq e₀ e heLo heHi
  have he₀ : 0 < e₀ := by
    change 0 < 1 / tempoPhysicalW q hq t₀
    exact one_div_pos.mpr (tempo_physicalW_pos q hq t₀)
  have he : 0 < e := (half_pos he₀).trans_le heLo
  have hE2 : e₀^2 ≤ 4 := by
    have H : e₀^2 ≤ (2:ℝ)^2 :=
      pow_le_pow_left₀ he₀.le (by linarith only [heLo,heHi]) 2
    norm_num at H
    exact H
  have hTail' := (div_lt_iff₀ (show 0 < e^3*e₀^2 by positivity)).mp
    (Hq hq e heLo)
  have hE3 : e^3 ≤ 1 := by
    simpa using pow_le_pow_left₀ he.le heHi 3
  have hTail : c13Scale (q:ℝ) ≤ τ*e₀^2 := hTail'.le.trans (by
    calc
      _ = e^3*(τ*e₀^2) := by ring
      _ ≤ 1*(τ*e₀^2) := mul_le_mul_of_nonneg_right hE3 (by positivity)
      _ = _ := one_mul _)
  have htX : X*τ ≤ δ/2 := by
    dsimp [τ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 2*(X+1) by positivity)).mpr
    nlinarith only [hδ]
  have htY : Y*η ≤ δ/2 := by
    calc
      _ ≤ Y*(δ/(2*(Y+1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hY
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (show 0 < 2*(Y+1) by positivity)).mpr
        nlinarith only [hδ]
  constructor
  · calc
      _ ≤ (1/4:ℝ)*e₀^2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ ≤ 1 := by linarith only [hE2]
  · have H := mul_le_mul_of_nonneg_left hTail hX
    have Hx := mul_le_mul_of_nonneg_right htX (sq_nonneg e₀)
    have Hy := mul_le_mul_of_nonneg_right htY (sq_nonneg e₀)
    nlinarith only [H,Hx,Hy]

end
end Nuttall.DeficitII
