import Nuttall.DeficitICauchyLensPhysicalTurn
import Nuttall.DeficitILensCommonCollar

/-! The two actual post-collar endpoint families remain separated
because their certified radial stops are below q.upper, strictly
inside the common inverse disk. This does not concern the old
D27 endpoint frames. -/

namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensEndpointAngles Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensPhysicalOrientation

noncomputable section

private theorem d8AddedLens_upper_lt_inverse (q : Scales) : q.upper < q.S := by
  unfold Scales.upper
  linarith only [q.t₁_lt_S]

/-- The actual model radius and the *common C44* upper distortion give
the distance from the same physical tip on both the turn and parallel
parts, not an estimate on an independently chosen physical disk. -/
theorem d8AddedLens_norm_sub_tip
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ ρ r : ℝ}
    (C : Chart q A F F₁ F₂ Z Z₁ σ) (hρ : 0 ≤ ρ) (side : Bool)
    (hr : r ∈ Icc (q.C₁*ρ) q.upper) :
    ‖Z (lensTransition ρ q.c₁ q.C₁ side r) - A‖ ≤ q.V*q.upper := by
  let p := lensTransition ρ q.c₁ q.C₁ side r
  have hr₀ : 0 ≤ r := (mul_nonneg q.C₁_nonneg hρ).trans hr.1
  have hpN : ‖p‖ = r := lensPoint_norm r side _ hr₀
  have hp : p ∈ closedBall (0 : ℂ) q.S := by
    simpa only [Metric.mem_closedBall,dist_zero_right,hpN] using
      hr.2.trans (d8AddedLens_upper_lt_inverse q).le
  have hS : 0 ≤ q.S := q.t₀_pos.le.trans (q.t₀_lt_t₁.le.trans q.t₁_lt_S.le)
  have h := C.distortion 0 (mem_closedBall_self hS) p hp
  rw [C.zero,sub_zero,hpN] at h
  exact h.trans (mul_le_mul_of_nonneg_left hr.2 q.V_pos.le)

/-- The remaining radius margin alone yields the physical cross-tip
gap for the added pieces. No condition of half-tip separation is
imposed on either of them. -/
theorem d8AddedOppositeTips_height_gap
    {q : Scales} {A B : ℂ} {F F₁ F₂ Z Z₁ G G₁ G₂ W W₁ : ℂ → ℂ}
    {b ρ r t : ℝ}
    (CU : Chart q A F F₁ F₂ Z Z₁ 1) (CL : Chart q B G G₁ G₂ W W₁ (-1))
    (hUA : A.im = b) (hLB : B.im = -b) (hdepth : q.V*q.S ≤ b)
    (hρ : 0 ≤ ρ) (bankU bankL : Bool)
    (hr : r ∈ Icc (q.C₁*ρ) q.upper) (ht : t ∈ Icc (q.C₁*ρ) q.upper) :
    0 < 2*q.V*(q.S-q.upper) ∧
      2*q.V*(q.S-q.upper) ≤
        ‖Z (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper true bankU) r) -
          W (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper false bankL) t)‖ := by
  let z := Z (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper true bankU) r)
  let w := W (lensTransition ρ q.c₁ q.C₁ (endpointLensUpper false bankL) t)
  have hU : ‖z-A‖ ≤ q.V*q.upper := d8AddedLens_norm_sub_tip CU hρ _ hr
  have hL : ‖w-B‖ ≤ q.V*q.upper := d8AddedLens_norm_sub_tip CL hρ _ ht
  have hzum := (Complex.abs_im_le_norm (z-A)).trans hU
  have hwum := (Complex.abs_im_le_norm (w-B)).trans hL
  rw [Complex.sub_im,hUA] at hzum
  rw [Complex.sub_im,hLB] at hwum
  have hpos : 0 < q.S-q.upper := sub_pos.mpr (d8AddedLens_upper_lt_inverse q)
  refine ⟨by positivity [q.V_pos],?_⟩
  have he : 2*q.V*(q.S-q.upper) ≤ (z-w).im := by
    rw [Complex.sub_im]
    linarith only [(abs_le.mp hzum).1,(abs_le.mp hwum).2,hdepth]
  exact he.trans (Complex.im_le_norm (z-w))

/-- Both actual finite Cauchy blocks across the opposite additions.
This uses the same generic finite-to-finite physical block as the
old D27 pair, without putting the added arcs into either old frame. -/
theorem d8AddedOppositeTips_crossOperators
    {q : Scales} {A B : ℂ}
    {FU FL F F₁ F₂ G G₁ G₂ : ℂ → ℂ}
    {RU RL dlU dhU KU dlL dhL KL b ρ aU eU aL eL : ℝ} {σ τ : ℂ}
    (DU : PhysicalEndpointInverseCertificate A FU RU q.S dlU dhU KU)
    (DL : PhysicalEndpointInverseCertificate B FL RL q.S dlL dhL KL)
    (CU : Chart q A F F₁ F₂ DU.Z DU.Z₁ 1)
    (CL : Chart q B G G₁ G₂ DL.Z DL.Z₁ (-1))
    (hUA : A.im = b) (hLB : B.im = -b) (hdepth : q.V*q.S ≤ b)
    (hρ : 0 ≤ ρ) (bankU bankL : Bool)
    (haU : q.C₁*ρ ≤ aU) (heU : eU ≤ q.upper)
    (haL : q.C₁*ρ ≤ aL) (heL : eL ≤ q.upper) :
    let d := q.C₁*ρ
    let ju := endpointLensUpper true bankU
    let jl := endpointLensUpper false bankL
    let wU := d8PhysicalLensTurnD DU.Z₁ ρ q.c₁ q.C₁ ju
    let wL := d8PhysicalLensTurnD DL.Z₁ ρ q.c₁ q.C₁ jl
    CauchyRegularCurveData (fun r => DU.Z (lensTransition ρ q.c₁ q.C₁ ju r)) wU
      (d8PhysicalLensTurnDD DU.Z₁ DU.Z₂ ρ q.c₁ q.C₁ ju) (d/2) aU eU q.S
      ((7/8 : ℝ)*dhU⁻¹) (d8LensTurnAccelCap dlU KU ρ q.C₁) (d8LensTurnSpeedCap dlU) →
    CauchyRegularCurveData (fun r => DL.Z (lensTransition ρ q.c₁ q.C₁ jl r)) wL
      (d8PhysicalLensTurnDD DL.Z₁ DL.Z₂ ρ q.c₁ q.C₁ jl) (d/2) aL eL q.S
      ((7/8 : ℝ)*dhL⁻¹) (d8LensTurnAccelCap dlL KL ρ q.C₁) (d8LensTurnSpeedCap dlL) →
    ‖σ‖ = 1 → ‖τ‖ = 1 →
    let LU := cauchyCurveArclength wU aU eU
    let LL := cauchyCurveArclength wL aL eL
    let γU := cauchyCurveArclengthParam (fun r => DU.Z (lensTransition ρ q.c₁ q.C₁ ju r))
      wU aU (d/2) q.S
    let γL := cauchyCurveArclengthParam (fun r => DL.Z (lensTransition ρ q.c₁ q.C₁ jl r))
      wL aL (d/2) q.S
    let vU := cauchyCurveArclengthTangent wU aU (d/2) q.S
    let vL := cauchyCurveArclengthTangent wL aL (d/2) q.S
    let δ := 2*q.V*(q.S-q.upper)
    let cap := √(LU*LL)/(2*Real.pi*δ)
    ∃ T V : CauchyArcOp, ‖T‖ ≤ cap ∧ ‖V‖ ≤ cap ∧
      CauchyEndpointBlockRep (Icc 0 LU) (Icc 0 LL) γU γL vL σ T ∧
      CauchyEndpointBlockRep (Icc 0 LL) (Icc 0 LU) γL γU vU τ V := by
  intro d ju jl wU wL HU HL hσ hτ LU LL γU γL vU vL δ cap
  have hU : CauchyFiniteArcData γU vU LU := HU.arclengthParam.toFiniteArcData
  have hL : CauchyFiniteArcData γL vL LL := HL.arclengthParam.toFiniteArcData
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact mul_pos (mul_pos (by norm_num) q.V_pos) (sub_pos.mpr (d8AddedLens_upper_lt_inverse q))
  have hsep (s : ℝ) (hs : s ∈ Icc 0 LU) (t : ℝ) (ht : t ∈ Icc 0 LL) :
      δ ≤ ‖γU s-γL t‖ := by
    let r := cauchyCurveArclengthInv wU aU (d/2) q.S s
    let v := cauchyCurveArclengthInv wL aL (d/2) q.S t
    have hr : r ∈ Icc aU eU := HU.inverse_mem hs
    have hv : v ∈ Icc aL eL := HL.inverse_mem ht
    change δ ≤ ‖DU.Z (lensTransition ρ q.c₁ q.C₁ ju r) -
      DL.Z (lensTransition ρ q.c₁ q.C₁ jl v)‖
    exact (d8AddedOppositeTips_height_gap CU CL hUA hLB hdepth hρ bankU bankL
      ⟨haU.trans hr.1,hr.2.trans heU⟩ ⟨haL.trans hv.1,hv.2.trans heL⟩).2
  exact cauchyEndpointSeparatedArcs_both hU hL hσ hτ hδ hsep

end
end Nuttall.DeficitI
