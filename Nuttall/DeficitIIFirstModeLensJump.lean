import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitIOuterPhysicalPrefactor
import Nuttall.DeficitID9QuantitativeGate
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.OuterPhysicalPrefactor
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.SzegoInfinity
open scoped Matrix Matrix.Norms.Operator BigOperators

noncomputable section

set_option autoImplicit false

/-- Literal first-mode lens jump.
    Every weight-dependent field is from F. -/
def firstModeLensDelta
    (q a b d : ℝ)
    (χ : ℝ → ℝ) (w φ : ℂ) : Mat2 :=
  outerLensDelta
    (szegoInfinity a b χ (deriv χ)
      (firstModeLog d))
    (curvedGamma a b χ w)
    (szegoFunction a b χ (deriv χ)
      (firstModeLog d) w)
    (firstModePrefactor d w)
    φ q

/-- The two genuine B14 lens branches satisfy
    the exact conjugated jump algebra.

    No invertibility of a moment matrix is used. -/
theorem firstMode_lipRawRow_jump
    (q p : ℕ)
    (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (ell w : ℂ) :
    let φ := phaseWithRoot a u h R lam ε w
      (curvedRoot a b χ w)
    let Δ := firstModeLensDelta (q:ℝ) a b d χ w φ
    let H := fun region =>
      firstModeLipRawRow
        q p a b u h R lam d ε χ c ell region w
    H none =
      d8RowMul (H (some true)) (1+Δ) ∧
    H (some false) =
      d8RowMul (H none) (1+Δ) := by

  intro φ Δ H

  let U :=
    firstModeNormalizedRow
      q p a b u h R lam d ε χ c ell w

  let dinf :=
    szegoInfinity a b χ (deriv χ)
      (firstModeLog d)

  let γ := curvedGamma a b χ w

  let Dw :=
    szegoFunction a b χ (deriv χ)
      (firstModeLog d) w

  let N := outerModel dinf γ Dw

  let Ni := firstModeOuterModelInv a b d χ w

  let z :=
    (firstModePrefactor d w)⁻¹ *
      Complex.exp (-(((q:ℝ):ℂ)*φ))

  let S := fun region =>
    firstModeLensRow
      region q p a b u h R lam d ε χ c ell w

  have hi : dinf ≠ 0 :=
    szegoInfinity_ne_zero _ _ _ _ _

  have hg : γ ≠ 0 :=
    curvedGamma_ne_zero _ _ _ _

  have hd : Dw ≠ 0 :=
    Complex.exp_ne_zero _

  have hNiN : Ni*N = 1 :=
    (outerModel_inverse dinf γ Dw hi hg hd).2

  have hΔ :
      Δ = N*lower z*Ni-1 :=
    by
      simpa only [Δ, firstModeLensDelta, N, Ni, z, firstModeOuterModelInv, dinf, γ, Dw, neg_mul] using
        (outerLensDelta_eq_conjugated_lower_sub_one
          (f := firstModePrefactor d w) (φ := φ) (q := (q : ℝ)) hi hg hd)

  have hJump : 1+Δ = N*lower z*Ni := by
    rw [hΔ]
    abel

  have hMat :
      Ni*(1+Δ) = lower z*Ni := by

    rw [hJump]

    calc
      _ = (Ni*N)*lower z*Ni := by
        simp only [mul_assoc]
      _ = _ := by rw [hNiN,one_mul]

  have hConj (v : Fin 2 → ℂ) :
      (v ᵥ* lower z) ᵥ* Ni =
        (v ᵥ* Ni) ᵥ* (1+Δ) := by

    rw [Matrix.vecMul_vecMul,
      Matrix.vecMul_vecMul,hMat]

  have hS₁ :
      S (some true) ᵥ* lower z = S none := by

    funext i

    fin_cases i <;>
      simp [S,firstModeLensRow,
        physicalSLensCoefficient,
        U,z,φ,lower,
        Matrix.vecMul_apply_eq_sum,
        Fin.sum_univ_two] <;> ring

  have hS₂ :
      S none ᵥ* lower z = S (some false) := by

    funext i

    fin_cases i <;>
      simp [S,firstModeLensRow,
        physicalSLensCoefficient,
        U,z,φ,lower,
        Matrix.vecMul_apply_eq_sum,
        Fin.sum_univ_two] <;> ring

  constructor

  · simp only [H,firstModeLipRawRow,
      d8RowMul,WithLp.ofLp_toLp]

    change
      WithLp.toLp 2 (S none ᵥ* Ni) =
        WithLp.toLp 2
          ((S (some true) ᵥ* Ni) ᵥ* (1+Δ))

    rw [← hS₁,hConj]

  · simp only [H,firstModeLipRawRow,
      d8RowMul,WithLp.ofLp_toLp]

    change
      WithLp.toLp 2 (S (some false) ᵥ* Ni) =
        WithLp.toLp 2
          ((S none ᵥ* Ni) ᵥ* (1+Δ))

    rw [← hS₂,hConj]

/-- Uniform scalar exponent cap for the actual
    Szego factor, using local B14 data. -/
def firstModeSzegoExponentCapB15
    (η B G L R₀ : ℝ) : ℝ :=
  G/2+R₀*(max B (2*G/η)*(L+1)/2)

/-- The actual I lens constant, specialized
    to the first-mode Szego bounds. -/
def firstModeLensJumpConstant
    (η B G L m R₀ : ℝ) : ℝ :=
  lensJumpPrefactor
    (Real.exp (szegoInfinityExponentCap G L))
    (Real.exp
      (firstModeSzegoExponentCapB15
        η B G L R₀))
    (Real.exp G) m R₀

/-- Quantitative first-mode lens estimate.

    The scalar Szego bounds, root bound and
    upper endpoint distances are DERIVED.
    Only the actual lens phase damping and
    lower tip distances remain geometric inputs. -/
theorem firstModeLensDelta_norm_le_signed
    {a b Xr L η B G δ Kmax d r ρ q aL m : ℝ}
    {χ : ℝ → ℝ} {w φ : ℂ} {W : Set ℂ}
    (H : PhysicalCutGeometry
      a δ Kmax (curvedCut b χ))
    (HS : SzegoLocalTubeData
      a b Xr L η B G χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hL : 0 ≤ L)
    (hq : 0 ≤ q)
    (hρ : 0 < ρ)
    (hm : 0 < m)
    (hr : r ≤ 1)
    (hw : w ∈ physicalCutTube (curvedCut b χ) r)
    (hoff : w ∉ curvedCut b χ)
    (hAlo : m*ρ ≤ ‖w-cartPoint a b‖)
    (hBlo : m*ρ ≤ ‖w-cartPoint a (-b)‖)
    (hφ : aL*ρ^(3/2:ℝ) ≤ φ.re) :
    ‖firstModeLensDelta q a b d χ w φ‖ ≤
      (firstModeLensJumpConstant
        η B G L m (2*Kmax+1)/Real.sqrt ρ) *
        Real.exp (-(q*aL*ρ^(3/2:ℝ))) := by

  let R₀ := 2*Kmax+1

  have hb : 0 < b := HS.graph.height_pos

  have hA : cartPoint a b ∈ curvedCut b χ := by

    change (cartPoint a b).im ∈ Icc (-b) b ∧
      (cartPoint a b).re = χ (cartPoint a b).im

    rw [cartPoint_re,cartPoint_im,
      HS.graph.right_end]

    exact ⟨⟨by linarith,le_rfl⟩,rfl⟩

  have hB : cartPoint a (-b) ∈ curvedCut b χ := by

    change
      (cartPoint a (-b)).im ∈ Icc (-b) b ∧
      (cartPoint a (-b)).re =
        χ (cartPoint a (-b)).im

    rw [cartPoint_re,cartPoint_im,
      HS.graph.left_end]

    exact ⟨⟨le_rfl,by linarith⟩,rfl⟩

  have hKmax : 0 ≤ Kmax :=
    (norm_nonneg _).trans
      (H.pointwise _ hA).2.2

  have hR : 0 < R₀ := by
    unfold R₀
    linarith

  have hwNorm : ‖w‖ ≤ Kmax+1 :=
    (H.tube_pointwise hw).2.2.trans
      (add_le_add_right hr Kmax)

  have hDist {s : ℂ}
      (hs : s ∈ curvedCut b χ) :
      ‖w-s‖ ≤ R₀ := by

    have H₀ := norm_sub_le w s

    unfold R₀

    linarith only
      [H₀,hwNorm,(H.pointwise s hs).2.2]

  have hAhi := hDist hA
  have hBhi := hDist hB

  have hneA : w ≠ cartPoint a b :=
    fun h => hoff (h.symm ▸ hA)

  have hneB : w ≠ cartPoint a (-b) :=
    fun h => hoff (h.symm ▸ hB)

  have hRootSq :
      ‖curvedRoot a b χ w‖^2 ≤ R₀^2 := by

    rw [curvedRoot_norm_sq hneA hneB,pow_two]

    exact mul_le_mul hAhi hBhi
      (norm_nonneg _) hR.le

  have hRoot :
      ‖curvedRoot a b χ w‖ ≤ R₀ :=
    (sq_le_sq₀ (norm_nonneg _) hR.le).mp
      hRootSq

  have hMax :
      0 ≤ max B (2*G/η) :=
    (div_nonneg
      (mul_nonneg (by norm_num)
        HS.value_nonneg)
      HS.radius_pos.le).trans
        (le_max_right _ _)

  have hCoef :
      0 ≤ max B (2*G/η)*(L+1)/2 :=
    by positivity

  have hExp :
      ‖szegoExponent a b χ (deriv χ)
        (firstModeLog d) w‖ ≤
      firstModeSzegoExponentCapB15
        η B G L R₀ := by

    unfold firstModeSzegoExponentCapB15

    exact
      (HS.szegoExponent_norm_le hw hoff).trans
        (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right
            hRoot hCoef))

  obtain ⟨hi,hii⟩ :=
    szegoInfinity_norm_and_inv_norm_le_of_local_data
      HS

  obtain ⟨hD,hDi⟩ :=
    norm_exp_and_inverse_le hExp

  have hf :
      ‖(firstModePrefactor d w)⁻¹‖ ≤
        Real.exp G := by

    rw [← exp_firstModeLog
      (HS.tube_subset hw)]

    exact
      (norm_exp_and_inverse_le
        (HS.value_bound w hw)).2

  unfold firstModeLensDelta
    firstModeLensJumpConstant

  exact
    outerLensDelta_norm_le
      hq hm hR hρ
      hAlo hBlo hAhi hBhi
      hi hii
      (by simpa only [szegoFunction] using hD)
      (by simpa only [szegoFunction] using hDi)
      hf hφ

end
end Nuttall.DeficitII
