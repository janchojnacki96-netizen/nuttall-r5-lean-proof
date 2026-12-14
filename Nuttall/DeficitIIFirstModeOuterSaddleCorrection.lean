import Nuttall.DeficitIIFirstModeSaddlePointCorrection
import Nuttall.DeficitIIFirstModeVerticalSzego
import Nuttall.DeficitIIFirstModeUpperParallelTestBudget
import Nuttall.DeficitIICentralParameterLimit
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.OuterPhysicalPrefactor
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance

open scoped Matrix Matrix.Norms.Operator

noncomputable section

/-- Uniform outer-model constant at the actual
    stationary scale, NOT the Airy circle scale. -/
def c78OuterConstant (B η J G L : ℝ) : ℝ :=
  2 * Real.exp (szegoInfinityExponentCap G L) *
    Real.exp
      (G/2+7*(max J (2*G/η)*(L+1)/2)) *
    Real.sqrt
      (Real.sqrt (7/min 1 (B^2/2)))

/-- Actual outer model at the upper stationary point.

    C65 gives the quadratic displacement.
    D32 gives the near-tip point in the original
    physical Szego tube.

    No matrix bound is assumed. -/
theorem c78_outer_saddle_norm
    {e lam B d Xr L η J G : ℝ}
    (S : TempoA16Saddle e lam)
    (z : ℂ)
    (χ : ℝ → ℝ)
    {W : Set ℂ}

    (HS : SzegoLocalTubeData
      S.a S.b Xr L η J G
      χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut S.b χ) η)
      (firstModeLogDomain d) W)

    (he : 0 < e) (he₁ : e ≤ 1)
    (hB : 0 < B) (hL : 0 ≤ L)
    (hbLo : (3/2:ℝ) ≤ S.b)

    -- Actual stationary displacement, C65.
    (hVertical :
      (B^2/2)*e^2 ≤
        (c18W S.a S.b z).im-S.b)

    -- D32, inside the fixed physical tube.
    (hNear :
      ‖c18W S.a S.b z-cartPoint S.a S.b‖
        < min η 1) :

    ‖firstModeOuterValueB16 S.a S.b d χ
      (c18W S.a S.b z)‖ ≤
        c78OuterConstant B η J G L /
          Real.sqrt e := by

  let w := c18W S.a S.b z
  let m := min 1 (B^2/2)
  let A := cartPoint S.a S.b
  let C := cartPoint S.a (-S.b)

  have hm : 0 < m :=
    lt_min zero_lt_one (by positivity)

  have hb3 : S.b ≤ 3 := by
    have H := a18_b_le_R S
    linarith only [H,S.R_box.2]

  have hTop : S.b < w.im := by
    have H : 0 < (B^2/2)*e^2 := by positivity
    linarith only [hVertical,H]

  have hAlo : m*e^2 ≤ ‖w-A‖ := by

    calc
      _ ≤ (B^2/2)*e^2 :=
        mul_le_mul_of_nonneg_right
          (min_le_right _ _) (sq_nonneg e)

      _ ≤ w.im-S.b := hVertical

      _ ≤ _ := by
        simpa only [A,Complex.sub_im,cartPoint_im]
          using Complex.im_le_norm (w-A)

  have hE₂ : e^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ he.le he₁ 2

  have hClo : m*e^2 ≤ ‖w-C‖ := by

    have H := Complex.im_le_norm (w-C)

    rw [Complex.sub_im] at H
    rw [show C.im = -S.b from cartPoint_im _ _] at H

    calc
      m*e^2 ≤ (1:ℝ)*1 :=
        mul_le_mul (min_le_left (1:ℝ) (B^2/2))
          hE₂ (sq_nonneg e) zero_le_one
      _ ≤ ‖w-C‖ := by linarith only [H,hTop,hbLo]

  have hAhi : ‖w-A‖ ≤ 1 :=
    hNear.le.trans (min_le_right _ _)

  have hAC : ‖A-C‖ = 2*S.b := by

    rw [show A-C = I*((2*S.b:ℝ):ℂ) by
      unfold A C cartPoint
      push_cast
      ring]

    rw [norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity [S.b_pos])]

  have hChi : ‖w-C‖ ≤ 7 := by

    calc
      _ = ‖(w-A)+(A-C)‖ := by congr 1 <;> ring
      _ ≤ ‖w-A‖+‖A-C‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [hAC]
        linarith only [hAhi,hb3]

  -- Actual fourth-root envelope at rho = e².
  have hGamma :=
    curvedGamma_and_inv_le_of_tip_distances
      (χ := χ) (ρ := e^2)
      hm (by norm_num : 0 < (7:ℝ))
      (pow_pos he 2)
      hAlo hClo (hAhi.trans (by norm_num))
      hChi

  have hQuarter :
      quarterLensBound m 7 (e^2) =
        Real.sqrt (Real.sqrt (7/m)) /
          Real.sqrt e := by

    rw [quarterLensBound_eq_ratio hm
      (by norm_num : 0 < (7:ℝ)),
      Real.sqrt_sq he.le]

  rw [hQuarter] at hGamma

  have hneA : w ≠ A :=
    sub_ne_zero.mp
      (norm_pos_iff.mp
        ((mul_pos hm (pow_pos he 2)).trans_le hAlo))

  have hneC : w ≠ C :=
    sub_ne_zero.mp
      (norm_pos_iff.mp
        ((mul_pos hm (pow_pos he 2)).trans_le hClo))

  have hRoot : ‖curvedRoot S.a S.b χ w‖ ≤ 7 := by

    apply (sq_le_sq₀
      (norm_nonneg _) (by norm_num)).mp

    rw [curvedRoot_norm_sq hneA hneC]

    exact
      (mul_le_mul hAhi hChi
        (norm_nonneg _) (by norm_num)).trans
          (by norm_num)

  -- The actual upper tip belongs to the cut.
  have hTip : A ∈ curvedCut S.b χ := by

    change A.im ∈ Icc (-S.b) S.b ∧
      A.re = χ A.im

    dsimp only [A]
    rw [cartPoint_re,cartPoint_im,HS.graph.right_end]

    exact ⟨⟨by linarith only [S.b_pos],le_rfl⟩,rfl⟩

  have hTube :
      w ∈ physicalCutTube (curvedCut S.b χ) η := by

    change infDist w (curvedCut S.b χ) < η

    apply (infDist_le_dist_of_mem hTip (x := w)).trans_lt

    rw [dist_eq_norm]

    exact hNear.trans_le (min_le_left _ _)

  have hOff : w ∉ curvedCut S.b χ := by

    intro H
    exact (not_le_of_gt hTop) H.1.2

  have hG := HS.value_nonneg
  have hη := HS.radius_pos

  have hMax : 0 ≤ max J (2*G/η) :=
    (show 0 ≤ 2*G/η by positivity).trans
      (le_max_right _ _)

  -- B40 regularized exponent: no inverse
  -- distance to the cut in this estimate.
  have hExp :
      ‖szegoExponent S.a S.b χ (deriv χ)
        (firstModeLog d) w‖ ≤
          G/2+7*(max J (2*G/η)*(L+1)/2) := by

    exact (HS.szegoExponent_norm_le hTube hOff).trans
      (add_le_add
        (le_refl (G/2))
        (mul_le_mul_of_nonneg_right hRoot
          (by positivity : 0 ≤ max J (2*G/η)*(L+1)/2)))

  have hD := norm_exp_and_inverse_le hExp

  have hInf :=
    szegoInfinity_norm_and_inv_norm_le_of_local_data HS

  have hN :=
    (outerModel_norms_le
      hInf.1 hInf.2 hD.1 hD.2
      hGamma.1 hGamma.2).1

  simpa only [firstModeOuterValueB16,
    c78OuterConstant,szegoFunction,m,w,mul_div_assoc] using hN

/-- Exact recovery of the original lens row.
    The inverse and forward matrices are the
    same literal first-mode outer pair. -/
theorem c78_restore_outer_row
    (q p : ℕ)
    (a b u h R lam d e : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (ell : ℂ) (region : Option Bool)
    (w : ℂ) :

    d8RowMul
      (firstModeLipRawRow
        q p a b u h R lam d e χ c ell region w)
      (firstModeOuterValueB16 a b d χ w)

    = WithLp.toLp 2
        (firstModeLensRow
          region q p a b u h R lam d e χ c ell w) := by

  have hInv :
      firstModeOuterModelInv a b d χ w *
        firstModeOuterValueB16 a b d χ w = 1 :=

    (outerModel_inverse
      (szegoInfinity a b χ (deriv χ) (firstModeLog d))
      (curvedGamma a b χ w)
      (szegoFunction a b χ (deriv χ)
        (firstModeLog d) w)
      (szegoInfinity_ne_zero _ _ _ _ _)
      (curvedGamma_ne_zero _ _ _ _)
      (Complex.exp_ne_zero _)).2

  unfold d8RowMul firstModeLipRawRow

  rw [WithLp.ofLp_toLp,Matrix.vecMul_vecMul,
    hInv,Matrix.vecMul_one]

/-- C78: restore the literal row at either
    of the two actual adjacent-rank saddles.

    The selected region is kept exactly.
    In the raw-none region this is the
    unsheared normalized source row. -/
theorem c78_adjacent_saddle_outer_correction
    (q p r : ℕ)
    (_hr : r=p ∨ r=p-1)
    (hq : 0 < q)
    (stop : D10ActualStoppedContour)
    {e B CT CF Xr L η J G : ℝ}
    (S : TempoA16Saddle e ((r:ℝ)/(q:ℝ)))
    (z : ℂ)
    (χ : ℝ → ℝ)
    (c : Fin r → ℂ)
    (ell : ℂ)
    (Hinf : D8Row)
    {W : Set ℂ}

    (he : 0 < e) (he₁ : e ≤ 1)
    (hB : 0 < B) (hL : 0 ≤ L)
    (hCT : 0 ≤ CT) (hCF : 0 ≤ CF)

    (hbLo : (3/2:ℝ) ≤ S.b)

    (hVertical :
      (B^2/2)*e^2 ≤
        (c18W S.a S.b z).im-S.b)

    (hNear :
      ‖c18W S.a S.b z-cartPoint S.a S.b‖ <
        min η 1) :

    let w := c18W S.a S.b z
    let d := 4*(q:ℝ)*e
    let lam := (r:ℝ)/(q:ℝ)

    let H := firstModeStoppedH
      stop q r S.a S.b S.u S.h S.R
      lam d e (e^8) χ c ell

    let N := firstModeOuterValueB16 S.a S.b d χ w

    let region := d8ActualStoppedOuterLensLabel
      stop.E stop.Q (e^8) stop.F χ w

    let U : D8Row := WithLp.toLp 2
      (firstModeLensRow region q r
        S.a S.b S.u S.h S.R lam d e χ c ell w)

    SzegoLocalTubeData S.a S.b Xr L η J G
      χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut S.b χ) η)
      (firstModeLogDomain d) W →

    -- Exterior disk receipt from the same
    -- physical endpoint clearance.
    (∀ tip, (stop.E tip).ρ ≤
      ‖w-(stop.E tip).chart.tip‖) →

    -- Exact output of C76.
    ‖H w-Hinf‖ ≤
      2*Real.sqrt (CT*CF)*‖Hinf‖ /
        ((q:ℝ)*e^12*Real.sqrt (e^3)) →

    ‖U-d8RowMul Hinf N‖ ≤

      (2*Real.sqrt 2 *
        c78OuterConstant B η J G L *
        Real.sqrt (CT*CF))*‖Hinf‖ /
          ((q:ℝ)*e^14)

    ∧

    -- Exact unsheared row when B supplies
    -- the literal exterior selector.
    (region = none →
      U = WithLp.toLp 2
        ![
          (firstModeNormalizedRow q r
            S.a S.b S.u S.h S.R
            lam d e χ c ell w).1,
          (firstModeNormalizedRow q r
            S.a S.b S.u S.h S.R
            lam d e χ c ell w).2
        ]) := by

  intro w d lam H N region U HS hDisk hCorr

  let CN := c78OuterConstant B η J G L

  have hN : ‖N‖ ≤ CN/Real.sqrt e :=
    c78_outer_saddle_norm
      S z χ HS he he₁ hB hL hbLo hVertical hNear

  have hCN : 0 ≤ CN := by
    unfold CN c78OuterConstant
    positivity

  have hRestore : d8RowMul (H w) N = U := by

    change d8RowMul
      (firstModeStoppedH stop q r
        S.a S.b S.u S.h S.R lam d e (e^8)
        χ c ell w) N = U

    rw [firstModeStoppedH_outer
      stop q r S.a S.b S.u S.h S.R
      lam d e (e^8) χ c ell hDisk]

    exact c78_restore_outer_row
      q r S.a S.b S.u S.h S.R
      lam d e χ c ell region w

  have hDiff :
      U-d8RowMul Hinf N =
        d8RowMul (H w-Hinf) N := by

    rw [← hRestore]

    apply WithLp.ofLp_injective

    change
      (H w).ofLp ᵥ* N-Hinf.ofLp ᵥ* N =
        ((H w).ofLp-Hinf.ofLp) ᵥ* N

    exact (Matrix.sub_vecMul N _ _).symm

  have hSqrt :
      Real.sqrt e*Real.sqrt (e^3) = e^2 := by

    rw [← Real.sqrt_mul he.le,
      show e*e^3 = (e^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg e)]

  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq

  refine ⟨?_,?_⟩

  · rw [hDiff]

    calc
      _ ≤ (Real.sqrt 2*(CN/Real.sqrt e))*
            ‖H w-Hinf‖ :=
        d8_row_mul_norm_le_of_bound _ _ _ hN

      _ ≤ (Real.sqrt 2*(CN/Real.sqrt e))*
            (2*Real.sqrt (CT*CF)*‖Hinf‖ /
              ((q:ℝ)*e^12*Real.sqrt (e^3))) :=

        mul_le_mul_of_nonneg_left
          hCorr (by positivity)

      _ =
        (2*Real.sqrt 2*CN*Real.sqrt (CT*CF)*
          ‖Hinf‖) /
          ((q:ℝ)*e^12*
            (Real.sqrt e*Real.sqrt (e^3))) := by

        field_simp [
          hqR.ne',he.ne',
          (Real.sqrt_pos.2 he).ne',
          (Real.sqrt_pos.2 (pow_pos he 3)).ne']
          <;> ring

      _ = _ := by
        rw [hSqrt]
        dsimp only [CN]
        ring

  · intro hRegion
    simp [U,hRegion,firstModeLensRow,
      physicalSLensCoefficient]

end
end Nuttall.DeficitII
