import Nuttall.DeficitICauchyRayPhysicalMellin
import Nuttall.DeficitIMellinMoments

/-! Exact identification of the expanded physical Mellin row, separate
from the actual strip estimate so D3 is not a dependency of that proof. -/
namespace Nuttall.DeficitI

open Complex Set
noncomputable section

theorem cauchyRay_scaledMellinWeight_weighted_strip (P : Polynomial ℂ)
    (p q : ℕ) (τ : ℝ) {o : ℂ} {d r : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hc : 1 < d*(o.re-r)) :
    let F (w : ℂ) := w^p * P.eval w * scaledMellinWeight q τ d w
    AnalyticOnNhd ℂ F {z : ℂ | |z.re-o.re| ≤ r} ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, |z.re-o.re| ≤ r → 1 ≤ |z.im| → ‖F z‖ ≤ A/|z.im|^2 := by
  let k : ℂ := ((d / mellinNormalizer q d : ℝ) : ℂ)
  let D (z : ℂ) := ∑' n : ℕ, ((n+1:ℕ):ℂ)^(-(1+z)/2)
  let R (w : ℂ) := k*(w^p*P.eval w) * (((d:ℂ)*w-1)/8 *
    Complex.Gamma (((d:ℂ)*w+5)/4) * (Real.pi:ℂ)^(-((d:ℂ)*w+1)/4) *
    D ((d:ℂ)*w) * (((d:ℂ)*w)⁻¹)^(2*q)) * Complex.exp (-((d:ℂ)*w)*(τ:ℂ))
  let F (w : ℂ) := w^p * P.eval w * scaledMellinWeight q τ d w
  have H : AnalyticOnNhd ℂ R {z : ℂ | |z.re-o.re| ≤ r} ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ z : ℂ, |z.re-o.re| ≤ r → 1 ≤ |z.im| → ‖R z‖ ≤ A/|z.im|^2 :=
    cauchyRay_mellinRaw_weighted_strip P p q k τ hd hr hc
  have hEq : R = F := by
    funext w
    unfold R F k D scaledMellinWeight mellinWeight mellinZ dirichletTerm
    ring
  rw [hEq] at H
  exact H

end
end Nuttall.DeficitI
