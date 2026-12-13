import Nuttall.DeficitIIFirstModeLowerPositiveAxisGerm
import Nuttall.DeficitIIFirstModeLowerObliqueGerm
import Nuttall.DeficitIIFirstModeAiryCircleValues
import Nuttall.DeficitIPhysicalCurvedRootOffCutReflection
import Nuttall.DeficitIActualInternalAiryInterfacesReflection

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensPhysicalOrientation
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.OuterReflection
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix BigOperators ComplexConjugate

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Reflect the actual matrix jump only.
    The lower numerator retains its own c and ell. -/
theorem firstMode_reflected_lowerOblique_samePoint
    (q p : ℕ)
    (a b u h R lam d ε : ℝ)
    (χ : ℝ → ℝ) (c : Fin p → ℂ)
    (ell w ζ : ℂ)
    (hd : 0 < d)
    (hDU : conj w ∈ firstModeLogDomain d)
    (hDL : w ∈ firstModeLogDomain d)
    (hζ : ζ ≠ 0)
    (hφ :
      phaseWithRoot a u h R lam ε w
        (curvedRoot a b χ w) =
      conj (phaseWithRoot a u h R lam ε (conj w)
        (curvedRoot a b χ (conj w))))
    (hPhase :
      -(4/3:ℂ)*d7PolarPower ‖ζ‖ ζ.arg (3/2) =
        (q:ℂ)*phaseWithRoot a u h R lam ε (conj w)
          (curvedRoot a b χ (conj w))) :
    let P := fun s : Sector =>
      d7Reflection false
        (d7PhysicalParametrix
          (firstModeOuterUnit a b d χ (conj w))
          (firstModeHalfWeightUnit d (conj w))
          s ζ ζ.arg)
    let S := fun region =>
      firstModeLensRow region
        q p a b u h R lam d ε χ c ell w
    (S (some false) ᵥ* (P .lowerLeft)⁻¹) =
      (S none ᵥ* (P .lowerRight)⁻¹) := by

  intro P S

  let fU := firstModePrefactor d (conj w)
  let fL := firstModePrefactor d w

  let φU := phaseWithRoot a u h R lam ε (conj w)
    (curvedRoot a b χ (conj w))

  let φL := phaseWithRoot a u h R lam ε w
    (curvedRoot a b χ w)

  let t := Complex.exp (firstModeLog d (conj w)/2)

  let N := firstModeOuterUnit a b d χ (conj w)
  let F := firstModeHalfWeightUnit d (conj w)

  let PU := fun s : Sector =>
    d7PhysicalParametrix N F s ζ ζ.arg

  let E := (N:Mat)*d7Weight t*d7B0Inverse ζ ζ.arg
  let T := d7Tail ζ ζ.arg t
  let Ti := d7TailInverse ζ ζ.arg t

  let kU := (fU*Complex.exp ((q:ℂ)*φU))⁻¹
  let kL := (fL*Complex.exp ((q:ℂ)*φL))⁻¹

  have ht : t ≠ 0 := Complex.exp_ne_zero _
  have hf : t^2=fU := firstModeHalfWeight_sq hDU

  have hfReflect : fL=conj fU := by
    have H := firstModeLog_conj_of_domain hd hDU
    rw [Complex.conj_conj] at H
    change firstModePrefactor d w =
      conj (firstModePrefactor d (conj w))
    rw [←exp_firstModeLog hDL,
      ←exp_firstModeLog hDU,H,Complex.exp_conj]

  have hφReflect : φL=conj φU := hφ

  have hk : conj kU=kL := by
    dsimp only [kU,kL]
    rw [hfReflect,hφReflect]
    simp [map_mul,←Complex.exp_conj]

  have hTail :
      Ti*Ray.lowerOblique.jump*T =
        d7WeightedRayJump Ray.lowerOblique kU :=
    physicalOblique_d7_tail_jump
      false ζ ζ.arg t fU φU q ht hf hPhase

  have hTT : T*Ti=1 :=
    (d7Tail_inverse_pair ζ ζ.arg t ht).1

  have hP (s : Sector) :
      PU s=E*physicalAiryMatrix ζ s*T := by
    change
      ((N:Mat)*d7Weight t*d7B0Inverse ζ ζ.arg*
        physicalAiryMatrix ζ s*
        d7RightInverse ζ ζ.arg*d7WeightInverse t) = _
    simp only [E,T,d7Tail,mul_assoc]

  have hPJ : PU .lowerLeft =
      PU .lowerRight *
        d7WeightedRayJump Ray.lowerOblique kU := by
    rw [hP .lowerLeft,hP .lowerRight,←hTail]
    change E*physicalAiryMatrix ζ
        Ray.lowerOblique.plusSide*T =
      E*physicalAiryMatrix ζ
        Ray.lowerOblique.minusSide*T*
          (Ti*Ray.lowerOblique.jump*T)
    rw [physicalAiryMatrix_jump ζ Ray.lowerOblique]
    calc
      _ = E*physicalAiryMatrix ζ
          Ray.lowerOblique.minusSide*
            (T*Ti)*Ray.lowerOblique.jump*T := by
              rw [hTT,mul_one]
              simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]

  -- Restore the physical labels as in B22.

  let J := JumpAlgebra.lower kL

  have hPLJ : P .lowerLeft=P .lowerRight*J := by
    have H := d7_lower_jump_same_labels
      (PU .lowerRight) (PU .lowerLeft)
      Ray.lowerOblique kU hPJ
    rw [hk] at H
    exact H

  -- Original LOWER S row, without reflection.

  let X (region : Option Bool) : Mat :=
    fun _ j => S region j

  have hK :
      kL=fL⁻¹*Complex.exp (-((q:ℂ)*φL)) := by
    dsimp only [kL]
    rw [mul_inv_rev,Complex.exp_neg,mul_comm]

  have hX : X (some false)=X none*J := by
    have hJ : J=JumpAlgebra.lower
        (fL⁻¹*Complex.exp (-((q:ℂ)*φL))) :=
      congrArg JumpAlgebra.lower hK
    rw [hJ]
    apply Matrix.ext
    intro i j
    fin_cases j <;>
      simp [X,S,fL,φL,firstModeLensRow,
        physicalSLensCoefficient,JumpAlgebra.lower,
        Matrix.mul_apply,Fin.sum_univ_two] <;> ring

  -- Reflect the genuine B19a units.

  obtain ⟨Um,hm⟩ :=
    b19_parametrix_isUnit N F .lowerRight hζ

  obtain ⟨Up,hp⟩ :=
    b19_parametrix_isUnit N F .lowerLeft hζ

  let Bm := d7ReflectionUnit false Um
  let Bp := d7ReflectionUnit false Up

  have hBm : (Bm:Mat)=P .lowerRight := by
    change d7Reflection false (Um:Mat)=_
    rw [hm]

  have hBp : (Bp:Mat)=P .lowerLeft := by
    change d7Reflection false (Up:Mat)=_
    rw [hp]

  have hBJ : (Bp:Mat)=(Bm:Mat)*J := by
    rw [hBm,hBp]
    exact hPLJ

  have H := d7_common_right_jump_cancel
    (X none) (X (some false)) Bm Bp J hX hBJ

  have hMat :
      X (some false)*(P .lowerLeft)⁻¹ =
        X none*(P .lowerRight)⁻¹ := by
    simpa only [Matrix.coe_units_inv,hBm,hBp] using H

  funext j
  have hEntry := congrArg (fun M : Mat => M 0 j) hMat
  change (X (some false)*(P .lowerLeft)⁻¹) 0 j =
    (X none*(P .lowerRight)⁻¹) 0 j at hEntry
  simpa only [X,Matrix.mul_apply,
    Matrix.vecMul_apply_eq_sum] using hEntry

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Local assembly of the reflected lowerRight germ.

    hPnear and hAngleNear are the regular geometric
    dispatch receipts, before division by P.

    No bank equality or nonsingularity of a
    moment matrix is an input. -/
theorem firstMode_reflected_oblique_germ_of_dispatch
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (c : Fin p → ℂ) (ell : ℂ)
    (hd : 0 < d) (hu : 0 < u)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (hEven : ∀ y ∈ Icc (-b) b, χ (-y)=χ y)
    {w : ℂ}
    (hSrc : w ∉ range (physicalMomentPoint a b χ))
    (hIm : w.im ≠ 0)
    (hIn : ‖w-(G.E false).chart.tip‖ < (G.E false).ρ) :
    let chart := G.F true
    let ζ := fun z : ℂ =>
      (((q:ℝ)^(2/3:ℝ):ℝ):ℂ)*chart z
    let φ := fun z => phaseWithRoot a u h R lam ε z
      (curvedRoot a b χ z)
    let P := fun (s : Sector) z =>
      d7PhysicalParametrix
        (firstModeOuterUnit a b d χ z)
        (firstModeHalfWeightUnit d z)
        s (ζ z) (ζ z).arg
    let PU := firstModeUpperCircleValue
      (q:ℝ) (ε^8) a b d χ chart φ
    let PL := fun s => lowerParametrixReflection (P s)
    let S := fun region =>
      firstModeLensRow region
        q p a b u h R lam d ε χ c ell
    (∀ i j : Fin 2, AnalyticAt ℂ
      (fun z => P .lowerRight z i j) (conj w)) →
    ζ (conj w) ≠ 0 →
    (∀ᶠ z in 𝓝 w,
      z ∈ firstModeLogDomain d ∧
      conj z ∈ firstModeLogDomain d ∧
      conj z ∉ curvedCut b χ ∧ z.im ≠ 0 ∧
      ζ (conj z) ≠ 0 ∧
      -(4/3:ℂ)*d7PolarPower ‖ζ (conj z)‖
        (ζ (conj z)).arg (3/2) =
          (q:ℂ)*φ (conj z)) →
    (∀ᶠ z in 𝓝 w,
      (G.F false z).arg = -(chart (conj z)).arg ∧
      (chart (conj z)).arg < 0) →
    (∀ᶠ z in 𝓝 w,
      PU (conj z) =
        P (d7CircleTableSector (chart (conj z)).arg)
          (conj z)) →
    ∀ j : Fin 2, AnalyticAt ℂ
      (fun z => (firstModeStoppedH
        G q p a b u h R lam d ε (ε^8)
        χ c ell z).ofLp j) w := by

  classical
  intro chart ζ φ P PU PL S
    hP hζ hLocal hAngleNear hPnear j

  have hUnit : IsUnit (P .lowerRight (conj w)) :=
    b19_parametrix_isUnit
      (firstModeOuterUnit a b d χ (conj w))
      (firstModeHalfWeightUnit d (conj w))
      .lowerRight hζ

  -- Exact B22 transport of the matrix germ.

  obtain ⟨hPL,hUL⟩ :=
    b22_reflected_P_analytic_unit
      (P .lowerRight) hP hUnit

  have hInv :=
    upper_nonsingular_matrix_inverse_entry_analyticAt
      hPL ((Matrix.isUnit_iff_isUnit_det _).1 hUL).ne_zero

  have hS (k : Fin 2) :
      AnalyticAt ℂ (fun z => S none z k) w :=
    firstMode_fixed_lensRow_analyticAt
      (q:=q) (h:=h) (R:=R) (lam:=lam) (ε:=ε)
      HS hd hu c ell none hI hSrc hIm
      (Or.inl rfl) k

  let A := fun z => S none z ᵥ* (PL .lowerRight z)⁻¹

  have hA : AnalyticAt ℂ (fun z => A z j) w := by
    simp only [A,Matrix.vecMul,dotProduct,
      Fin.sum_univ_two]
    exact ((hS 0).mul (hInv 0 j)).add
      ((hS 1).mul (hInv 1 j))

  have hInN : ∀ᶠ z in 𝓝 w,
      ‖z-(G.E false).chart.tip‖ < (G.E false).ρ :=
    ((show Continuous (fun z : ℂ =>
      ‖z-(G.E false).chart.tip‖) by fun_prop).continuousAt.tendsto).eventually
        (Iio_mem_nhds hIn)

  apply hA.congr

  filter_upwards [hLocal,hAngleNear,hPnear,hInN]
    with z hz hAng hPU hzIn

  obtain ⟨hDL,hDU,hCut,hImZ,hζZ,hPhase⟩ := hz

  have hImU : (conj z).im ≠ 0 := by
    simpa only [Complex.conj_im,neg_ne_zero] using hImZ

  -- Only the scalar phase is reflected.

  have hφReflect : φ z=conj (φ (conj z)) := by
    have H := physical_G_and_phase_off_cut_height_reflection
      (h:=h) (R:=R) (lam:=lam) (eps:=ε)
      hu HS.graph.height_pos HS.graph.graph_cont
      ⟨HS.graph.left_end,HS.graph.right_end⟩
      (fun y hy => (HS.graph.graph_value y hy).1)
      hEven hCut hImU
    simpa only [φ,Complex.conj_conj] using H.2

  have hRef (s : Sector) :
      PL s z=d7Reflection false (P s (conj z)) := by
    simp [PL,lowerParametrixReflection,
      d7Reflection,d7ReflectionGauge,d7EntryConj]

  have hCancel :
      S (some false) z ᵥ* (PL .lowerLeft z)⁻¹ =
        A z := by
    change _ = S none z ᵥ* (PL .lowerRight z)⁻¹
    rw [hRef .lowerLeft,hRef .lowerRight]
    exact firstMode_reflected_lowerOblique_samePoint
      q p a b u h R lam d ε χ c ell z (ζ (conj z))
      hd hDU hDL hζZ hφReflect hPhase

  have hOtherAngle :
      ¬ (G.F false z).arg < -(2*Real.pi/3) := by
    rw [hAng.1]
    linarith only [hAng.2,Real.pi_pos]

  simp only [firstModeStoppedH,if_pos hzIn,
    Bool.false_eq_true,if_false,WithLp.ofLp_toLp]

  change A z j =
    (S (endpointCircleLensRegion false (G.F false z)) z
      ᵥ* (lowerParametrixReflection PU z)⁻¹) j

  by_cases hs : (chart (conj z)).arg < -(2*Real.pi/3)

  · have hSector :
        d7CircleTableSector (chart (conj z)).arg =
          .lowerLeft := by
      simp only [d7CircleTableSector,if_pos hs]

    have hReg :
        endpointCircleLensRegion false (G.F false z) =
          some false := by
      have hh : 2*Real.pi/3 < (G.F false z).arg := by
        rw [hAng.1]
        linarith only [hs]
      simp [endpointCircleLensRegion,hh,endpointLensUpper]

    have hValue : lowerParametrixReflection PU z =
        PL .lowerLeft z := by
      simp only [lowerParametrixReflection,PL,hPU,hSector]

    rw [hReg,hValue,hCancel]

  · -- Includes the model oblique itself.

    have hSector :
        d7CircleTableSector (chart (conj z)).arg =
          .lowerRight := by
      simp only [d7CircleTableSector,if_neg hs,if_pos hAng.2]

    have hReg :
        endpointCircleLensRegion false (G.F false z) =
          none := by
      have hh : ¬ 2*Real.pi/3 < (G.F false z).arg := by
        rw [hAng.1]
        have H := le_of_not_gt hs
        linarith only [H]
      simp only [endpointCircleLensRegion,
        if_neg hh,if_neg hOtherAngle]

    have hValue : lowerParametrixReflection PU z =
        PL .lowerRight z := by
      simp only [lowerParametrixReflection,PL,hPU,hSector]

    rw [hReg,hValue]

end
end Nuttall.DeficitII
