import Nuttall.DeficitIILiteralMomentSplit
import Nuttall.DeficitIICorrectionWholeLine
import Nuttall.DeficitIIFirstModeD10
import Nuttall.DeficitIICDGaugeFredholm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! A11: glue the actual first-mode D10 moments, B10 correction
transport and the CD/C4 formula. No nonsingularity is used in the
matrix receipt; it is required only when forming the ratios. -/
namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory Polynomial
open Nuttall.DeficitI Nuttall.DeficitI.TruncatedDeformation
open scoped Topology NNReal BigOperators Polynomial

noncomputable section

/-- B10 uses deriv γ, whereas A10 uses X' + i. They agree a.e.,
not necessarily at a corner. Include 1/(2πi) exactly once. -/
theorem tempo_B10_normalized
    {q : ℕ} (hq : 0 < q) (t : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t))
    {b xstar x₀ xmax : ℝ} {χ : ℝ → ℝ} {L : ℝ≥0}
    (hb : 0 ≤ b) (h₀ : x₀ ≤ xstar) (hmax : xstar ≤ xmax) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128 ≤ d*x₀ →
    (∀ y ∈ Icc (-b) b, χ y+ε^6 ≤ xmax) →
    (∀ u ∈ Icc (-b) b, ∀ v ∈ Icc (-b) b,
      |χ u-χ v| ≤ (L:ℝ)*|u-v|) →
    χ (-b)+ε^6 ≤ xstar → χ b+ε^6 ≤ xstar →
    ∀ j : ℕ,
      let γ := correctionPoint b xstar ε χ
      let τ : ℝ → ℂ := fun y =>
        ((deriv (correctionX b xstar ε χ) y : ℝ) : ℂ)+I
      Integrable (fun y : ℝ => (γ y)^j *
        tempoContourDensity γ τ (tempoB9Weight q d ε) y) ∧
      tempoB9Moment q j d ε γ τ =
        tempoB9Moment q j d ε (cartPoint x₀) (fun _ => I) := by
  intro ε d hguard hcap hlip hlo hhi j γ τ
  let G := correctionMomentIntegrand q j d ε
  obtain ⟨hI, _, hEq⟩ := correctionMoment_wholeLine_eq
    hq t j hX (χ := χ) (L := L) (x₀ := x₀)
    (xstar := xstar) (xmax := xmax) hb h₀ hmax
    hguard hcap hlip hlo hhi
  have hτ : ∀ᵐ y ∂volume, deriv γ y = τ y :=
    correctionPoint_deriv_ae (b := b) (xstar := xstar)
      (ε := ε) (χ := χ) (L := L) hb hlip
  have hae : (fun y : ℝ => correctionPathDensity G γ y / tempoContourDen)
      =ᵐ[volume] (fun y : ℝ => G (γ y)*τ y/tempoContourDen) := by
    filter_upwards [hτ] with y hy
    change G (γ y)*deriv γ y/tempoContourDen = _
    rw [hy]
  have hI' : Integrable (fun y : ℝ =>
      correctionPathDensity G γ y/tempoContourDen) := by
    simpa only [div_eq_mul_inv] using hI.mul_const tempoContourDen⁻¹
  have hρ : (fun y : ℝ => G (γ y)*τ y/tempoContourDen) =
      (fun y : ℝ => (γ y)^j *
        tempoContourDensity γ τ (tempoB9Weight q d ε) y) := by
    funext y
    simp only [G, correctionMomentIntegrand, tempoContourDensity,
      tempoB9Weight, div_eq_mul_inv]
    ring
  refine ⟨?_, ?_⟩
  · rw [← hρ]
    exact hI'.congr hae
  · change (∫ y : ℝ, G (γ y)*τ y/tempoContourDen) =
      ∫ y : ℝ, G (cartPoint x₀ y)*I/tempoContourDen
    calc
      _ = ∫ y : ℝ, correctionPathDensity G γ y/tempoContourDen :=
        integral_congr_ae hae.symm
      _ = (∫ y : ℝ, correctionPathDensity G γ y)/tempoContourDen := by
        rw [integral_div]
      _ = (∫ y : ℝ, G (cartPoint x₀ y)*I)/tempoContourDen := by
        exact congrArg (fun z : ℂ => z/tempoContourDen) hEq
      _ = _ := by rw [integral_div]

/-- Transfer the existing D10 first-mode L¹ receipts to A10. -/
theorem tempo_d10F_integrable (q : ℕ) (d ε a b : ℝ) (χ : ℝ → ℝ)
    (hI : ∀ j : ℕ, Integrable (firstModeMonomialDensity q j a b d ε χ)) :
    ∀ j : ℕ, Integrable (fun y : ℝ =>
      (physicalMomentPoint a b χ y)^j *
        tempoContourDensity (physicalMomentPoint a b χ)
          (physicalMomentTangent b (deriv χ)) (firstModeWeight q d ε) y) := by
  intro j
  refine ((hI j).mul_const tempoContourDen⁻¹).congr ?_
  exact Eventually.of_forall (fun y => by
    simp only [firstModeMonomialDensity, tempoContourDensity, div_eq_mul_inv]
    ring)

def tempoD10Functional (q : ℕ) (d ε a b : ℝ) (χ : ℝ → ℝ)
    (hI : ∀ j : ℕ, Integrable (firstModeMonomialDensity q j a b d ε χ)) :
    CDFunctional :=
  tempoContourFunctional (physicalMomentPoint a b χ)
    (physicalMomentTangent b (deriv χ)) (firstModeWeight q d ε)
    (tempo_d10F_integrable q d ε a b χ hI)

private theorem tempoContourDen_ne_zero_A11 : tempoContourDen ≠ 0 := by
  unfold tempoContourDen
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

/-- D10 states its transport before division by 2πi. -/
theorem tempo_d10F_moment_eq (q j : ℕ) (d ε a b x₀ : ℝ) (χ : ℝ → ℝ)
    (hTransport : (∫ y : ℝ, firstModeMonomialDensity q j a b d ε χ y) =
      (2*(Real.pi:ℂ)*I)*normalizedStraightMoment (firstModeWeight q d ε) x₀ j) :
    tempoContourMoment (physicalMomentPoint a b χ)
      (physicalMomentTangent b (deriv χ)) (firstModeWeight q d ε) j =
      normalizedStraightMoment (firstModeWeight q d ε) x₀ j := by
  calc
    _ = (∫ y : ℝ, firstModeMonomialDensity q j a b d ε χ y)/tempoContourDen := by
      rw [← integral_div]
      unfold tempoContourMoment
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by
        simp only [firstModeMonomialDensity, tempoContourDensity, div_eq_mul_inv]
        ring)
    _ = _ := by
      rw [hTransport]
      change (tempoContourDen * normalizedStraightMoment
        (firstModeWeight q d ε) x₀ j)/tempoContourDen = _
      field_simp [tempoContourDen_ne_zero_A11] <;> ring

/-- The single matrix receipt shared by both ratios, at every rank.
The base matrix is B's firstModeMomentMatrix, not an arbitrary surrogate. -/
structure TempoLiteralMatrixReceipt (q : ℕ) (d ε x₀ : ℝ)
    (ℓ : CDFunctional) (γ τ : ℝ → ℂ) : Prop where
  base_eq : ∀ p : ℕ, cdMoment ℓ p = firstModeMomentMatrix q p d ε x₀
  full_eq : ∀ p : ℕ,
    (Matrix.of fun i j : Fin p => physicalVerticalMellinMoment q
      (i.val+j.val) x₀ d ε) = cdMoment ℓ p + tempoB9Matrix q p d ε γ τ
  correction_integrable : ∀ j : ℕ, Integrable (fun y : ℝ =>
    (γ y)^j * tempoContourDensity γ τ (tempoB9Weight q d ε) y)

/-- A10 + B10, with the exact first-mode D10 transport as the only
remaining first-mode moment input. No determinant assumptions. -/
theorem tempo_literal_matrix_B10
    {q : ℕ} (hq : 0 < q) (t : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t))
    {a b xstar x₀ xmax : ℝ} {χ : ℝ → ℝ} {L : ℝ≥0}
    (hb : 0 ≤ b) (h₀ : x₀ ≤ xstar) (hmax : xstar ≤ xmax) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128 ≤ d*x₀ →
    (∀ y ∈ Icc (-b) b, χ y+ε^6 ≤ xmax) →
    (∀ u ∈ Icc (-b) b, ∀ v ∈ Icc (-b) b,
      |χ u-χ v| ≤ (L:ℝ)*|u-v|) →
    χ (-b)+ε^6 ≤ xstar → χ b+ε^6 ≤ xstar →
    ∀ (hI : ∀ j : ℕ, Integrable (firstModeMonomialDensity q j a b d ε χ)),
    (∀ j : ℕ, (∫ y : ℝ, firstModeMonomialDensity q j a b d ε χ y) =
      (2*(Real.pi:ℂ)*I)*normalizedStraightMoment (firstModeWeight q d ε) x₀ j) →
    TempoLiteralMatrixReceipt q d ε x₀
      (tempoD10Functional q d ε a b χ hI)
      (correctionPoint b xstar ε χ)
      (fun y => ((deriv (correctionX b xstar ε χ) y : ℝ) : ℂ)+I) := by
  intro ε d hguard hcap hlip hlo hhi hI hTransport
  let γ := correctionPoint b xstar ε χ
  let τ : ℝ → ℂ := fun y => ((deriv (correctionX b xstar ε χ) y : ℝ) : ℂ)+I
  have B (j : ℕ) : Integrable (fun y : ℝ => (γ y)^j *
      tempoContourDensity γ τ (tempoB9Weight q d ε) y) ∧
      tempoB9Moment q j d ε γ τ = tempoB9Moment q j d ε
        (cartPoint x₀) (fun _ => I) :=
    tempo_B10_normalized hq t hX (χ := χ) (L := L)
      (x₀ := x₀) (xstar := xstar) (xmax := xmax)
      hb h₀ hmax hguard hcap hlip hlo hhi j
  have F (j : ℕ) := tempo_d10F_moment_eq q j d ε a b x₀ χ (hTransport j)
  refine ⟨?_, ?_, fun j => (B j).1⟩
  · intro p
    unfold tempoD10Functional
    rw [tempo_cdMoment_eq_contour]
    ext i j
    exact F (i.val+j.val)
  · intro p
    exact tempo_full_vertical_eq_geometry_add_B9 hq p t x₀ hX
      (physicalMomentPoint a b χ) (physicalMomentTangent b (deriv χ))
      γ τ hguard (tempo_d10F_integrable q d ε a b χ hI)
      (fun j _ => F j) (fun j _ => (B j).2)

/-- Identification with the original full Mellin matrix of Part I.
This is the matrix in the derivative formula, with c=d*x₀. -/
theorem tempo_full_mellin_matrix_eq
    {q : ℕ} (hq : 0 < q) (p : ℕ) (t x₀ : ℝ)
    (hX : 0 < Real.pi*Real.exp (4*t)) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    128 ≤ d*x₀ →
      (Matrix.of fun i j : Fin p => mellinMoment q (i.val+j.val) t (d*x₀) d) =
      Matrix.of (fun i j : Fin p => physicalVerticalMellinMoment q
        (i.val+j.val) x₀ d ε) := by
  intro ε d hguard
  ext i j
  exact mellinMoment_eq_physical_vertical hq (i.val+j.val) t x₀ hX hguard

/-- Reproducing-kernel version: only the literal denominator at rank p
needs to be nonzero. No hypothesis about the numerator. -/
theorem tempo_literal_ratio_reproducing
    {q : ℕ} {d ε x₀ : ℝ} {ℓ : CDFunctional} {γ τ : ℝ → ℂ}
    (H : TempoLiteralMatrixReceipt q d ε x₀ ℓ γ τ)
    (p : ℕ) (hM : (firstModeMomentMatrix q p d ε x₀).det ≠ 0) :
    let v (i : Fin p) (y : ℝ) := (γ y)^i.val
    let ρ := tempoContourDensity γ τ (tempoB9Weight q d ε)
    (Matrix.of fun i j : Fin p => physicalVerticalMellinMoment q
      (i.val+j.val) x₀ d ε).det / (firstModeMomentMatrix q p d ε x₀).det =
      ∑ k ∈ Finset.range (p+1),
        (∫ x : Fin k → ℝ,
          (c4KernelMatrix v (c4Contract (cdMoment ℓ p)⁻¹ v) x).det *
          (∏ j, ρ (x j)) ∂Measure.pi (fun _ : Fin k => volume)) /
          (k.factorial : ℂ) := by
  intro v ρ
  have hM' : (cdMoment ℓ p).det ≠ 0 := by rw [H.base_eq p]; exact hM
  rw [H.full_eq p, ← H.base_eq p]
  exact tempo_B9_ratio ℓ q p d ε γ τ hM'
    (fun j _ => H.correction_integrable j)

/-- The actual scalar of the first column and the exact density in (7). -/
def tempoPhaseScalar (q : ℕ) (G : ℂ → ℂ) (ell : ℂ) (w : ℂ) : ℂ :=
  Complex.exp (-(q:ℂ)*(G w-ell/2))

def tempoFredholmWeight (q : ℕ) (d ε : ℝ) (G : ℂ → ℂ) (ell w : ℂ) : ℂ :=
  firstModePrefactor d w * dirichletTail d w *
    Complex.exp ((q:ℂ)*(2*G w-physicalMellinPotential ε w-ell))

theorem tempo_phase_density_eq (q : ℕ) (d ε : ℝ) (G : ℂ → ℂ) (ell : ℂ)
    (γ τ : ℝ → ℂ) (y : ℝ) :
    tempoContourDensity γ τ (tempoB9Weight q d ε) y =
      (tempoPhaseScalar q G ell (γ y))^2 *
        tempoContourDensity γ τ (tempoFredholmWeight q d ε G ell) y := by
  have H : (tempoPhaseScalar q G ell (γ y))^2 *
      tempoFredholmWeight q d ε G ell (γ y) = tempoB9Weight q d ε (γ y) := by
    simpa only [tempoPhaseScalar, tempoFredholmWeight, tempoB9Weight,
      firstModeWeight, neg_mul] using cd_tempo_phase_weight (q:ℂ)
        (G (γ y)) ell (physicalMellinPotential ε (γ y))
        (firstModePrefactor d (γ y)) (dirichletTail d (γ y))
  unfold tempoContourDensity
  rw [← H]
  ring

/-- Tempo (7), at p=n+1, on precisely the B10 contour.
The additional adjacent nonzero determinant is needed for the CD column
P_n/h_n; it is not assumed for the full numerator. -/
theorem tempo_literal_ratio_U1
    {q : ℕ} {d ε x₀ : ℝ} {ℓ : CDFunctional} {γ τ : ℝ → ℂ}
    (H : TempoLiteralMatrixReceipt q d ε x₀ ℓ γ τ)
    (n : ℕ) (h0 : (firstModeMomentMatrix q n d ε x₀).det ≠ 0)
    (h1 : (firstModeMomentMatrix q (n+1) d ε x₀).det ≠ 0)
    (G : ℂ → ℂ) (ell : ℂ) (U : ℂ → Fin 2 → ℂ)
    (hG : ∀ y : ℝ, DifferentiableAt ℂ G (γ y))
    (hU : ∀ y : ℝ, U =ᶠ[𝓝 (γ y)] cdGaugeY ℓ n
      (cdTempoLeftGauge ((q:ℂ)*ell/2)) (tempoPhaseScalar q G ell)) :
    (Matrix.of fun i j : Fin (n+1) => physicalVerticalMellinMoment q
      (i.val+j.val) x₀ d ε).det /
      (firstModeMomentMatrix q (n+1) d ε x₀).det =
      ∑ k ∈ Finset.range ((n+1)+1),
        (∫ x : Fin k → ℝ,
          (Matrix.of fun i j : Fin k => cdColumnKernel U
            (γ (x i)) (γ (x j))).det *
          (∏ j : Fin k, tempoContourDensity γ τ
            (tempoFredholmWeight q d ε G ell) (x j))
          ∂Measure.pi (fun _ : Fin k => volume)) / (k.factorial : ℂ) := by
  let A := cdTempoLeftGauge ((q:ℂ)*ell/2)
  let s := tempoPhaseScalar q G ell
  let ρ := tempoContourDensity γ τ (tempoB9Weight q d ε)
  let ν := tempoContourDensity γ τ (tempoFredholmWeight q d ε G ell)
  have h0' : (cdMoment ℓ n).det ≠ 0 := by rw [H.base_eq n]; exact h0
  have h1' : (cdMoment ℓ (n+1)).det ≠ 0 := by rw [H.base_eq (n+1)]; exact h1
  have hs (y : ℝ) : DifferentiableAt ℂ s (γ y) := by
    change DifferentiableAt ℂ (fun w => Complex.exp (-(q:ℂ)*(G w-ell/2))) (γ y)
    exact (((hG y).sub_const (ell/2)).const_mul (-(q:ℂ))).cexp
  have hw (y : ℝ) : ρ y = (s (γ y))^2*ν y :=
    tempo_phase_density_eq q d ε G ell γ τ y
  have hint (i j : Fin (n+1)) : Integrable (fun y : ℝ =>
      (ρ y*cdPowerFamily (n+1) γ i y)*cdPowerFamily (n+1) γ j y) := by
    refine (H.correction_integrable (i.val+j.val)).congr ?_
    exact Eventually.of_forall (fun y => by
      change (γ y)^(i.val+j.val)*ρ y = (ρ y*(γ y)^i.val)*(γ y)^j.val
      rw [pow_add]
      ring)
  rw [H.full_eq (n+1), ← H.base_eq (n+1), tempo_B9Matrix_eq_c3]
  exact cd_ratio_gauged_weighted volume ℓ n h0' h1' A
    (cd_tempo_leftGauge_det ((q:ℂ)*ell/2)) s γ ρ ν U hU hs hw hint

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.tempo_B10_normalized
#print axioms Nuttall.DeficitII.tempo_d10F_moment_eq
#print axioms Nuttall.DeficitII.tempo_literal_matrix_B10
#print axioms Nuttall.DeficitII.tempo_full_mellin_matrix_eq
#print axioms Nuttall.DeficitII.tempo_literal_ratio_reproducing
#print axioms Nuttall.DeficitII.tempo_phase_density_eq
#print axioms Nuttall.DeficitII.tempo_literal_ratio_U1
