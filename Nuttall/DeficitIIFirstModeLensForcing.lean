import Nuttall.DeficitIIFirstModeLensJump
import Nuttall.DeficitICauchyNativeJumpDensityMeasurable
import Nuttall.DeficitICauchyNativeRowSmallNorm
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.OuterPhysicalPrefactor
open scoped Matrix Matrix.Norms.Operator
open scoped BigOperators ENNReal

noncomputable section

set_option maxRecDepth 8192

/-- Only the original finite lip cells:
four frame collars and all continuation cells.
Circle and infinite-ray fibres are empty. -/
def c59LipSupport
    (stop : D10ActualStoppedContour)
    (i : D8StoppedArcIndex stop.E stop.N stop.R) :
    Set ℝ :=
  match i.1 with
  | .inl (_, .inr (some _)) =>
      (d10StoppedSource stop.E stop.N stop.R i).support
  | .inr _ =>
      (d10StoppedSource stop.E stop.N stop.R i).support
  | _ => ∅

/-- Actual native arclength, not a bound
obtained by counting cells. -/
def c59LipLength
    (stop : D10ActualStoppedContour)
    (i : D8StoppedArcIndex stop.E stop.N stop.R) :
    ℝ :=
  match i.1 with
  | .inl (tip,.inr (some j)) =>
      ((stop.E tip).collar j).len
  | .inr (bank,j) =>
      (stop.R bank j).length
  | _ => 0

theorem c59_lip_support_receipt
    (stop : D10ActualStoppedContour)
    (i : D8StoppedArcIndex stop.E stop.N stop.R) :

    MeasurableSet (c59LipSupport stop i) ∧
    volume (c59LipSupport stop i) ≠ ∞ ∧
    (volume : Measure ℝ).real
      (c59LipSupport stop i) =
        c59LipLength stop i ∧
    0 ≤ c59LipLength stop i := by

  have hShape :
      (c59LipSupport stop i = ∅ ∧
        c59LipLength stop i = 0) ∨

      (0 ≤ c59LipLength stop i ∧
        c59LipSupport stop i =
          Icc 0 (c59LipLength stop i)) := by

    rcases i with ⟨⟨tip,piece⟩|⟨bank,j⟩,k⟩

    · rcases piece with j|(_|j)

      · exact Or.inl ⟨rfl,rfl⟩

      · exact Or.inl ⟨rfl,rfl⟩

      · refine Or.inr
          ⟨((stop.E tip).collar j
            ).finiteData.length_nonneg,?_⟩

        change
          ((stop.E tip).analyticSource
            (.inr (some j))).support =
          Icc 0 ((stop.E tip).collar j).len

        rw [(stop.E tip).analyticSource_support]
        rfl

    · exact Or.inr
        ⟨((stop.R bank j).chart k
          ).shortData.length_nonneg,
          ((stop.R bank j).chart k).support⟩

  rcases hShape with ⟨hS,hℓ⟩|⟨hℓ,hS⟩

  · simp [hS,hℓ]

  · rw [hS]
    refine ⟨measurableSet_Icc,?_,?_,hℓ⟩

    · rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top.ne

    · rw [Real.volume_real_Icc_of_le hℓ,
        sub_zero]

/-- Native subdivision preserves total
parent length whenever its existing literal
parent certificate has been retained. -/
theorem c59_literal_parent_length_sum
    {A : CauchyAnalyticSource}
    (R : CauchyPhysicalNativeArcRefinement A)
    {γ v : ℝ → ℂ} {κ L : ℝ}
    (h : R.LiteralParent γ v κ L) :

    (∑ _ : Fin R.cells.count, R.length) = L := by

  calc
    _ = (R.cells.count:ℝ)*R.length := by
      simp [nsmul_eq_mul]

    _ = L := by
      rw [h.count,h.length,
        cauchyArcSubdivision_length_total]

/-- Actual finite-lip forcing from B15.

The full D8 index type is retained.
No representation of H is assumed. -/
theorem c59_native_lip_forcing
    (stop : D10ActualStoppedContour)
    {q a b u h R lam d ε Xr L η B G δ Kmax r aL m : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}

    (H : PhysicalCutGeometry
      a δ Kmax (curvedCut b χ))

    (HS : SzegoLocalTubeData
      a b Xr L η B G χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)

    (Δ :
      D8StoppedArcIndex stop.E stop.N stop.R →
        ℝ → D8JumpMatrix)

    (Hinf : D8Row)

    (hq : 0 ≤ q)
    (he : 0 < ε)
    (hL : 0 ≤ L)
    (hm : 0 < m)
    (hr : r ≤ 1) :

    let A := d10StoppedSource stop.E stop.N stop.R
    let S := c59LipSupport stop
    let φ := fun w : ℂ =>
      phaseWithRoot a u h R lam ε w
        (curvedRoot a b χ w)

    let BL :=
      firstModeLensJumpConstant
        η B G L m (2*Kmax+1)

    let Λ := ∑ i, c59LipLength stop i

    -- Exact same native jump, with the
    -- already oriented B15 lens convention.
    (∀ i, ∀ᵐ s ∂volume.restrict (S i),
      Δ i s =
        firstModeLensDelta q a b d χ
          ((A i).point s) (φ ((A i).point s))) →

    -- Local physical inputs of B15.
    (∀ i, ∀ᵐ s ∂volume.restrict (S i),
      let w := (A i).point s

      w ∈ physicalCutTube (curvedCut b χ) r ∧
      w ∉ curvedCut b χ ∧
      m*ε^8 ≤ ‖w-cartPoint a b‖ ∧
      m*ε^8 ≤ ‖w-cartPoint a (-b)‖ ∧
      aL*(ε^8)^(3/2:ℝ) ≤ (φ w).re) →

    (∀ i, AEStronglyMeasurable
      (Δ i) (volume.restrict (S i))) →

    ∃ g₀ : D8TraceRows
        (D8StoppedArcIndex stop.E stop.N stop.R)
        (Fin 2),

      (∀ i, (g₀.ofLp i : ℝ → D8Row) =ᵐ[volume]
        (S i).indicator
          (fun s => d8RowMul Hinf (Δ i s))) ∧

      ‖g₀‖ ≤
        Real.sqrt 2*‖Hinf‖*Real.sqrt Λ*
          (BL/ε^4)*Real.exp (-(q*aL*ε^12)) := by

  intro A S φ BL Λ hLiteral hGeom hMeas

  let J :=
    (BL/Real.sqrt (ε^8))*
      Real.exp (-(q*aL*(ε^8)^(3/2:ℝ)))

  have hJ : 0 ≤ J := by
    unfold J BL firstModeLensJumpConstant
      lensJumpPrefactor
    positivity

  have hS (i) : MeasurableSet (S i) :=
    (c59_lip_support_receipt stop i).1

  have hFin (i) : volume (S i) ≠ ∞ :=
    (c59_lip_support_receipt stop i).2.1

  have hVol (i) :
      (volume : Measure ℝ).real (S i) =
        c59LipLength stop i :=
    (c59_lip_support_receipt stop i).2.2.1

  have hLen (i) : 0 ≤ c59LipLength stop i :=
    (c59_lip_support_receipt stop i).2.2.2

  -- B15 on every original selected cell.
  have hCap (i) :
      ∀ᵐ s ∂volume.restrict (S i),
        ‖Δ i s‖ ≤ J := by

    filter_upwards [hLiteral i,hGeom i]
      with s hEq hData

    rcases hData with
      ⟨hw,hoff,hUpper,hLower,hPhase⟩

    rw [hEq]

    exact firstModeLensDelta_norm_le_signed
      H HS hL hq (pow_pos he 8) hm hr
      hw hoff hUpper hLower hPhase

  -- The constant row is restricted ONLY
  -- to the actual finite lip supports.
  have hH (i) :
      MemLp (fun _ : ℝ => Hinf)
        2 (volume.restrict (S i)) := by

    letI : IsFiniteMeasure
        (volume.restrict (S i)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_top_iff_ne_top.mpr (hFin i)⟩

    exact memLp_const _

  obtain ⟨g₀,hg,_,_⟩ :=
    d8Exists_nativePaddedJumpDensity_of_factors
      S hS (fun _ _ => Hinf) Δ
      hH hCap hMeas

  -- Padded normalization on finite lips.
  let F : D8TraceRows
      (D8StoppedArcIndex stop.E stop.N stop.R)
      (Fin 2) :=
    WithLp.toLp 2
      (fun i =>
        indicatorConstLp (μ := volume)
          2 (hS i) (hFin i) Hinf)

  have hF (i) :
      (F.ofLp i : ℝ → D8Row) =ᵐ[volume]
        (S i).indicator (fun _ => Hinf) :=
    indicatorConstLp_coeFn (hs := hS i) (hμs := hFin i)

  -- Existing row-multiplier estimate.
  have hgNorm :
      ‖g₀‖ ≤ (Real.sqrt 2*J)*‖F‖ := by

    apply d8TraceRows_norm_le_mul_of_ae
      (by positivity)

    intro i

    have hAE :=
      (ae_restrict_iff' (hS i)).mp (hCap i)

    filter_upwards [hg i,hF i,hAE]
      with s hg' hF' hΔ

    rw [hg',hF']

    by_cases hs : s ∈ S i

    · simp only [indicator_of_mem hs]

      exact d8_row_mul_norm_le_of_bound
        Hinf (Δ i s) J (hΔ hs)

    · simp [indicator_of_notMem hs]

  -- Exact finite-support normalization norm.
  have hFcell (i) :
      ‖F.ofLp i‖ =
        ‖Hinf‖*Real.sqrt (c59LipLength stop i) := by

    change
      ‖indicatorConstLp (μ := volume)
        2 (hS i) (hFin i) Hinf‖ = _

    rw [norm_indicatorConstLp
      (by norm_num) (by simp),
      hVol i,Real.sqrt_eq_rpow] <;> norm_num

  have hΛ : 0 ≤ Λ :=
    Finset.sum_nonneg (fun i _ => hLen i)

  have hEnergy :
      ‖F‖^2 = ‖Hinf‖^2*Λ := by

    rw [cauchyContourL2_norm_sq]

    calc
      _ = ∑ i, ‖Hinf‖^2*c59LipLength stop i := by

        apply Finset.sum_congr rfl
        intro i hi

        rw [hFcell,mul_pow,
          Real.sq_sqrt (hLen i)]

      _ = _ := by
        unfold Λ
        rw [Finset.mul_sum]

  have hFnorm :
      ‖F‖ ≤ ‖Hinf‖*Real.sqrt Λ := by

    apply (sq_le_sq₀
      (norm_nonneg _) (by positivity)).mp

    rw [hEnergy,mul_pow,Real.sq_sqrt hΛ]

  -- Literal physical radius epsilon^8.
  have hSqrt :
      Real.sqrt (ε^8) = ε^4 := by

    rw [show ε^8 = (ε^4)^2 by ring,
      Real.sqrt_sq (pow_nonneg he.le 4)]

  have hPower :
      (ε^8)^(3/2:ℝ) = ε^12 := by

    calc
      _ = ε^((8:ℝ)*(3/2:ℝ)) :=
        (Real.rpow_natCast_mul he.le 8
          (3/2:ℝ)).symm

      _ = ε^((12:ℕ):ℝ) := by
        congr 1 <;> norm_num

      _ = _ := Real.rpow_natCast _ _

  refine ⟨g₀,hg,?_⟩

  calc
    _ ≤ (Real.sqrt 2*J)*‖F‖ := hgNorm

    _ ≤ (Real.sqrt 2*J)*(‖Hinf‖*Real.sqrt Λ) :=
      mul_le_mul_of_nonneg_left hFnorm
        (by positivity)

    _ = _ := by
      unfold J
      rw [hSqrt,hPower]
      ring

end
end Nuttall.DeficitII
