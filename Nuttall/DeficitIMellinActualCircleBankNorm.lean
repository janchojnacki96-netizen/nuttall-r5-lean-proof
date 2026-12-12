import Nuttall.DeficitIMellinActualLensRowIdentity
import Nuttall.DeficitIAiryCircleCommonRowNorm

/-! Actual same-coefficient source bounds propagate to both
ordinary H circle banks under the verified Mellin gauge. No
new convergence, normal sequence or row reflection is used. -/
namespace Nuttall.DeficitI

open Complex Set
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhysicalPhaseAdapter Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle Nuttall.DeficitI.JumpAlgebra
open scoped Matrix Matrix.Norms.Operator BigOperators

noncomputable section

set_option autoImplicit false

/-- The fixed actual polynomial and same actual Y₂ bound give
simultaneous outside and inside trace envelopes. The only
sign-varying factor is the actual lens coefficient, and the
checked B estimate handles both signs and the exterior label.
The factors P and N are the point values certified by T. -/
theorem actual_mellin_circle_bank_norm_bounds_of_sameY₂
    {n p : ℕ} (hn : 0<n) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam ρ κ c₀ K W M B₁ B₂ Aminus Aplus Bφ : ℝ}
    {χ : ℝ→ℝ} (c : Fin p→ℂ) (ell w : ℂ)
    (hRight : ∀ y∈Ioo (-b) b, a≤χ y) (region : Option Bool) (lower : Bool) :
    let ε := (mellinW n (Real.pi*Real.exp (4*t)) hn hX)⁻¹
    let d := 4*(n:ℝ)*ε
    let G := localG u h R lam ε w (rootSheet a u w (curvedRoot a b χ w))
    let φ := phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
    let f := Complex.exp (weightLog d w)
    let S := physicalMellinLensRow region n p a b u h R lam d ε χ c ell w
    let L := (B₁*Aminus+B₂*Aplus*(Bφ+1))*(K/ρ^(1/4:ℝ))
    128≤d*a →
    ‖(kernelPolynomial c).eval w‖≤B₁ →
    ‖physicalMellinY₂ n p a b d ε χ c w‖≤B₂ →
    ‖Complex.exp (-((n:ℂ)*(G-ell/2)))‖≤Aminus →
    ‖Complex.exp ((n:ℂ)*(G-ell/2))‖≤Aplus →
    ‖f⁻¹*Complex.exp (-((n:ℂ)*φ))‖≤Bφ →
    ∀ (T : D7CircleTrace (n:ℝ) ρ κ ε c₀ K W M)
      (B : D7CircleBudget (n:ℝ) ρ κ ε c₀ K W M),
      let P : Mat := if lower then T.Pl else d7CircleUpper T
      let N : Matˣ := if lower then T.Nl else T.Nu
      (∑ j, ‖(S ᵥ* (↑N⁻¹ : Mat)) j‖)≤ L ∧
        (∑ j, ‖(S ᵥ* P⁻¹) j‖)≤2*L := by
  intro ε d G φ f S L hClear hPoly hY₂ hAm hAp hφ T B P N
  have hS := actualMellin_lensRow_eq_rawYUSRow hn t hX (u:=u) (h:=h) (R:=R) (lam:=lam)
    (χ:=χ) c hRight hClear region ell w
  have hY₁ : physicalHomogeneousY c a b χ n t d w 0=(kernelPolynomial c).eval w :=
    physicalHomogeneousY_first c a b χ n t d w
  have hy₂ : physicalHomogeneousY c a b χ n t d w 1=physicalMellinY₂ n p a b d ε χ c w :=
    actualMellin_rawY₂_eq_physicalY₂ hn t hX c hRight hClear w
  change S=physicalYUSRow region n ell G f φ
    (physicalHomogeneousY c a b χ n t d w 0) (physicalHomogeneousY c a b χ n t d w 1) at hS
  have hRow := physicalYUSRow_norm_sum_le (region:=region)
    (by rwa [hY₁] : ‖physicalHomogeneousY c a b χ n t d w 0‖≤B₁)
    (by rwa [hy₂] : ‖physicalHomogeneousY c a b χ n t d w 1‖≤B₂) hAm hAp hφ
  have hNorm : (∑ j, ‖S j‖)≤B₁*Aminus+B₂*Aplus*(Bφ+1) := by
    rw [Fin.sum_univ_two,hS]
    exact hRow
  have hK : 0≤K/ρ^(1/4:ℝ) := (norm_nonneg _).trans T.hNui
  have hL : (∑ j, ‖S j‖)*(K/ρ^(1/4:ℝ))≤L := mul_le_mul_of_nonneg_right hNorm hK
  obtain ⟨hOut,hIn⟩ := d7Circle_common_row_sum_norm_bounds T B lower S
  exact ⟨hOut.trans hL,hIn.trans (mul_le_mul_of_nonneg_left hL (by norm_num))⟩

end

#print axioms Nuttall.DeficitI.actual_mellin_circle_bank_norm_bounds_of_sameY₂

end Nuttall.DeficitI
