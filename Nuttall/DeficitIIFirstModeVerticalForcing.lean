import Nuttall.DeficitIIFirstModeVerticalJump
import Nuttall.DeficitICauchyNativeJumpDensityMeasurable
import Nuttall.DeficitID10NativeBoundaryData
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalVerticalJumpBound
open scoped Matrix Matrix.Norms.Operator
open scoped InnerProductSpace ENNReal

noncomputable section

/-- Literal forcing on the native infinite
vertical ray, in its ORIGINAL arclength
parameter s, with t = s + rho.

Hinf is the constant normalization row.
Only Hinf * Delta is placed in L². -/
theorem c57_native_vertical_forcing
    (E : Bool → CauchyLensEndpointAssemblyData)
    (N : D10NativeParentFamily)
    (Rnative : D8StoppedArcRefinement N)
    (tip : Bool)

    {q a b u h R lam d ε ρ Xr L r B G : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}

    (HS : SzegoLocalTubeData
      a b Xr L r B G χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)

    (Δ :
      D8StoppedArcIndex E N Rnative →
        ℝ → D8JumpMatrix)

    (Hinf : D8Row)

    (hL : 0 ≤ L)
    (hu : 1/2 ≤ u)
    (hu' : u ≤ 2)
    (hh : 0 ≤ h)
    (hh' : h ≤ 2)
    (hR : 1 ≤ R)
    (hb : 1 ≤ b)
    (hb3 : b ≤ 3)
    (he : 0 ≤ ε)
    (hemax : ε ≤ 1/100)
    (ha : a = u-h)
    (hab : |a| ≤ 20*ε^3)
    (hb₂ : b^2 = 4*u*h)
    (hs : R = u+h)
    (hl : lam = h*(2/R+ε))
    (hq : 0 ≤ q)
    (hd : 144 ≤ d)
    (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1)
    (hRate : 1920 ≤ q*ε) :

    let i : D8StoppedArcIndex E N Rnative :=
      ⟨.inl (tip,.inr none), ⟨0, by change 0 < 1; decide⟩⟩

    let A := d10StoppedSource E N Rnative i

    let σ : ℝ := if tip then 1 else -1

    let Bv :=
      (firstModeVerticalJumpConstant
        r B G L / Real.sqrt ρ) *
      Real.exp (-(q*(ε/960)*ρ^(3/2:ℝ)))

    -- The supplied jump is the actual
    -- first-mode jump on this native ray.
    (∀ s ∈ A.support,
      Δ i s =
        firstModeVerticalDelta
          q a b u h R lam d ε σ χ
          (s+ρ)) →

    AEStronglyMeasurable
      (Δ i) (volume.restrict A.support) →

    ∃ g₀ : Lp D8Row 2 (volume : Measure ℝ),

      (g₀ : ℝ → D8Row) =ᵐ[volume]
        A.support.indicator
          (fun s => d8RowMul Hinf (Δ i s)) ∧

      ‖g₀‖ ≤ ‖Hinf‖*Bv*Real.exp (-ρ) := by

  intro i A σ Bv hLiteral hMeas

  -- The native frame ray is not subdivided
  -- and keeps its original support.
  have hSupport : A.support = Ioi (0:ℝ) := by

    change
      ((E tip).analyticSource
        (.inr none)).support = _

    rw [(E tip).analyticSource_support]

    rfl

  have hSign : σ = 1 ∨ σ = -1 := by

    unfold σ
    cases tip <;>
      simp

  have hBv : 0 ≤ Bv := by

    unfold Bv

    exact mul_nonneg
      (div_nonneg
        (firstModeVerticalJumpConstant_nonneg
          r B G L)
        (Real.sqrt_nonneg ρ))
      (Real.exp_pos _).le

  let f (s : ℝ) :=
    d8RowMul Hinf (Δ i s)

  let C :=
    Real.sqrt 2*‖Hinf‖*Bv*Real.exp (-ρ)

  have hC : 0 ≤ C := by
    unfold C
    positivity

  -- Measurability of the product,
  -- not L² of the constant row.
  have hfMeas :
      AEStronglyMeasurable f
        (volume.restrict (Ioi (0:ℝ))) := by

    rw [← hSupport]

    exact d8RowMul_aestronglyMeasurable
      aestronglyMeasurable_const hMeas

  -- Physical B16 envelope, evaluated
  -- at the actual native offset s + rho.
  have hPoint :
      ∀ s ∈ Ioi (0:ℝ),
        ‖f s‖ ≤ C*Real.exp (-s) := by

    intro s hs'

    have hsA : s ∈ A.support := by
      rwa [hSupport]

    have hOffset : ρ ≤ s+ρ := by
      linarith only [show 0<s from hs']

    have hΔ :
        ‖Δ i s‖ ≤
          Bv*Real.exp (-(s+ρ)) := by

      rw [hLiteral s hsA]

      exact firstModeVerticalDelta_envelope_signed
        HS hL hu hu' hh hh'
        hR hb hb3 he hemax ha hab
        hb₂ hs hl hq hd hρ hρ₁ hRate
        hSign hOffset

    calc
      ‖f s‖ ≤
          (Real.sqrt 2*
            (Bv*Real.exp (-(s+ρ))))*
              ‖Hinf‖ :=

        d8_row_mul_norm_le_of_bound
          Hinf (Δ i s) _ hΔ

      _ = C*Real.exp (-s) := by

        rw [show -(s+ρ) = -ρ + -s by ring,
          Real.exp_add]

        unfold C

        ring

  -- Existing D8 vertical L² integration.
  -- No integration of Hinf alone.
  obtain ⟨_,_,hfL2,hEnergy⟩ :=
    vertical_exp_envelope_Linfty_L2
      (j := f) (A := C) (ρ := 0)
      hC le_rfl hfMeas hPoint

  -- Pad on the EXACT native support.
  let fp := A.support.indicator f

  have hfPad :
      MemLp fp 2 (volume : Measure ℝ) := by

    apply
      (memLp_indicator_iff_restrict
        A.support_measurable.nullMeasurableSet
        ).mpr

    rw [hSupport]

    exact hfL2

  let g₀ := hfPad.toLp fp

  have hg :
      (g₀ : ℝ → D8Row) =ᵐ[volume] fp :=
    hfPad.coeFn_toLp

  -- Exact Hilbert-space norm of the
  -- padded forcing density.
  have hNormSq :
      ‖g₀‖^2 =
        ∫ s : ℝ, ‖g₀ s‖^2 := by

    calc
      ‖g₀‖^2 =
          (inner ℂ g₀ g₀).re :=

        InnerProductSpace.norm_sq_eq_re_inner
          (𝕜 := ℂ) g₀

      _ = _ := by

        rw [MeasureTheory.L2.inner_def]

        have H :=
          Complex.reCLM.integral_comp_comm
            (MeasureTheory.L2.integrable_inner
              (𝕜 := ℂ) g₀ g₀)

        calc
          _ = ∫ s : ℝ, (inner ℂ (g₀ s) (g₀ s)).re := by
            simpa only [Function.comp_def, Complex.reCLM_apply] using H.symm
          _ = _ := by
            apply integral_congr_ae
            filter_upwards with s
            exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (g₀ s)).symm

  have hPadEnergy :
      (∫ s : ℝ, ‖g₀ s‖^2) =
        ∫ s in Ioi (0:ℝ), ‖f s‖^2 := by

    calc
      _ = ∫ s : ℝ, ‖fp s‖^2 :=
        integral_congr_ae
          (hg.mono
            (fun s H => by rw [H]))

      _ = ∫ s in A.support, ‖f s‖^2 := by

        rw [← integral_indicator
          A.support_measurable]

        apply integral_congr_ae

        exact Eventually.of_forall
          (fun s => by
            by_cases H : s ∈ A.support <;>
              simp [fp,H])

      _ = _ := by rw [hSupport]

  have hSq :
      ‖g₀‖^2 ≤
        (‖Hinf‖*Bv*Real.exp (-ρ))^2 := by

    calc
      _ = ∫ s in Ioi (0:ℝ), ‖f s‖^2 :=
        hNormSq.trans hPadEnergy

      _ ≤ C^2/2 := hEnergy

      _ = _ := by

        unfold C

        simp only [mul_pow]

        rw [Real.sq_sqrt
          (by norm_num : (0:ℝ) ≤ 2)]

        ring

  refine ⟨g₀,hg,?_⟩

  exact
    (sq_le_sq₀
      (norm_nonneg _)
      (by positivity)).mp hSq

end
end Nuttall.DeficitII
