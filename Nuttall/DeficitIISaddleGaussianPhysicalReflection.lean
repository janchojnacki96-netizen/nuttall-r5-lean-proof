import Nuttall.DeficitIISaddleGaussianUpperPhysicalMass
import Nuttall.DeficitIOuterReflection
import Nuttall.DeficitIILiteralDensityReflection

namespace Nuttall.DeficitII

open Complex Set
open Nuttall.DeficitI TruncatedDeformation CurvedRoot LowerEndpointGraph
open Nuttall.DeficitI.PhysicalPhaseAdapter Nuttall.DeficitI.OuterWeight
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.RightStripPhase Nuttall.DeficitI.VerticalRoot
open scoped ComplexConjugate

noncomputable section

set_option autoImplicit false

/-- Schwarz symmetry for the literal curved G, not for an independently
selected branch, on a symmetric physical cut. -/
theorem d95_literal_G_conj
    {a b u h R lam e : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hu : 0 < u) (hb : 0 < b) (hw : w.im ≠ 0)
    (hχ : ∀ y ∈ Icc (-b) b, χ (-y) = χ y)
    (hA : w ≠ cartPoint a b) (hB : w ≠ cartPoint a (-b)) :
    c18LiteralG a b u h R lam e χ (conj w) =
      conj (c18LiteralG a b u h R lam e χ w) := by
  let T := curvedRoot a b χ w
  have hT : T^2 = radicand a b w := by
    change curvedRoot a b χ w ^ 2 = _
    rw [curvedRoot_square hA hB]
    unfold cartPoint radicand
    rw [Complex.ofReal_neg]
    linear_combination -(b:ℂ)^2 * Complex.I_sq
  have hS : rootSheet a u (conj w) (conj T) = conj (rootSheet a u w T) := by
    simp [rootSheet, Complex.conj_ofNat]
  unfold c18LiteralG
  rw [OuterReflection.curvedRoot_conj hχ hA hB]
  change localG u h R lam e (conj w) (rootSheet a u (conj w) (conj T)) = _
  rw [hS, localG_conj (rootSheet_im_ne_zero hu hb hw hT)]

/-- The calibrated level preserves reflection after exponentiating at
integer rank; no Schwarz symmetry of the unexponentiated phase is used. -/
theorem d95_literal_C13_weight_conj
    (q p : ℕ) {a b u h R lam e : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hq : 0 < q) (he : 0 < e) (hu : 0 < u) (hb : 0 < b)
    (hw : w.im ≠ 0) (hRe : 0 < w.re) (hp : (q:ℝ)*lam = (p:ℝ))
    (hχ : ∀ y ∈ Icc (-b) b, χ (-y) = χ y)
    (hA : w ≠ cartPoint a b) (hB : w ≠ cartPoint a (-b)) :
    c13RHWeight q e (c18LiteralPhi a b u h R lam e χ) (conj w) =
      conj (c13RHWeight q e (c18LiteralPhi a b u h R lam e χ) w) := by
  let d : ℝ := 4*(q:ℝ)*e
  let ell₀ := orientedMellinLevel a u h R lam e
  let G := c18LiteralG a b u h R lam e χ
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have hd : 0 < d := by unfold d; positivity
  have hRank : (q:ℂ)*(lam:ℂ)=(p:ℂ) := by exact_mod_cast hp
  have hFactor (v : ℂ) :
      c13RHWeight q e (c18LiteralPhi a b u h R lam e χ) v =
        (firstModeWeight q d e v * dirichletTail d v) * c13Gauge q p ell₀ (G v) := by
    unfold c13RHWeight c18LiteralPhi c14Phase calibratedMellinLevel
    have hIntrinsic : firstModeWeight q d e v = firstModePrefactor d v *
        Complex.exp (-(q:ℂ)*physicalMellinPotential e v) := by
      unfold firstModeWeight
      congr 2 <;> ring
    rw [hIntrinsic]
    unfold c13Gauge
    have hexp : (q:ℂ)*(2*G v - physicalMellinPotential e v -
        ((ell₀:ℂ)-(lam:ℂ)*(Real.pi:ℂ)*I)) =
        -(q:ℂ)*physicalMellinPotential e v +
        (2*(q:ℂ)*G v-(q:ℂ)*(ell₀:ℂ)+(p:ℂ)*(Real.pi:ℂ)*I) := by
      linear_combination ((Real.pi:ℂ)*I)*hRank
    change firstModePrefactor d v * Complex.exp
       ((q:ℂ)*(2*G v - physicalMellinPotential e v -
         ((ell₀:ℂ)-(lam:ℂ)*(Real.pi:ℂ)*I))) * dirichletTail d v = _
    rw [hexp, Complex.exp_add]
    ring
  rw [hFactor, hFactor, show G (conj w) = conj (G w) from d95_literal_G_conj hu hb hw hχ hA hB]
  exact c13_normalized_FJ_conj q p ell₀ (G w) hd hRe

end
end Nuttall.DeficitII
