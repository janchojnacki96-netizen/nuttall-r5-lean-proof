import Nuttall.DeficitIActualStoppedHTipFactorization
import Nuttall.DeficitIActualTipConjugateSourceGuards
import Nuttall.DeficitIPhysicalTipCurvedSheetCommonCap
import Nuttall.DeficitIPhysicalTipWeightSzegoCaps
import Nuttall.DeficitILensCommonCollarPhysicalAiryTwoSided
import Nuttall.DeficitIAiryPhysicalInverseCompact
import Nuttall.DeficitIPhysicalTipHBoundedFactors

namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation CurvedRoot CurvedQuarterRoot
open HomogeneousRow OuterLog OuterModel SzegoRegularizedTrace SzegoInfinity
open SzegoLocalTubeBound SzegoPhysicalTube PhysicalCutClearance
open PhysicalPhaseAdapter LowerEndpointGraph Airy Airy.Saddle
open scoped Matrix Matrix.Norms.Operator ComplexConjugate
noncomputable section

set_option maxHeartbeats 6000000 in
/-- Fixed-q half-power envelope for the literal stopped H at the genuine
tip. The only row input is the common original-source Y cap, not a cap
on H, a conformal factor, or any normalized Cauchy row. -/
theorem actual_stopped_H_tip_halfPower_of_physical_Y_cap
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : LensCommonCollar.Scales)
    (F : Bool→ℂ→ℂ) {q p : ℕ} (hq : 0<q) (τ : ℝ)
    (hX : 0<Real.pi*Real.exp (4*τ)) (coef : Fin p→ℂ)
    {a b u h R lam ρ : ℝ} {χ : ℝ→ℝ} (ell : ℂ) (tip : Bool)
    (hb : 0<b) (hu : 0<u) (hρ : 0<ρ) (hρb : ρ ≤ b)
    (hTips : ∀ j, (E j).chart.tip = cartPoint a (if j then b else -b))
    (hSizes : ∀ j, (E j).ρ = ρ)
    (hends : χ (-b)=a ∧ χ b=a)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (hRight : ∀ y∈Ioo (-b) b, a≤χ y)
    {F₁ F₂ Z Z₁ : ℂ→ℂ} {σ : ℝ}
    (C : LensCommonCollar.Chart Q (cartPoint a b) (F true) F₁ F₂ Z Z₁ σ)
    (hBox : 0<Q.R) {Xr L δ Kmax M P₀ : ℝ}
    (hδ : 0<δ) (hL : 0≤L) (hP : 128≤P₀) (hSmall : physicalCorrectionBudget P₀ ≤ 1)
    {rY BY₁ BY₂ : ℝ} (hrY : 0<rY) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let A := cartPoint a (if tip then b else -b)
    let Aplus := cartPoint a b
    let Y := physicalHomogeneousY coef a b χ q τ d
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    PhysicalCutTubeClearance a δ Kmax d ρ M P₀ (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    0<d → 128≤d*a →
    (∀ w∈ball A rY, w∉range (physicalMomentPoint a b χ) →
      ‖Y w 0‖≤BY₁ ∧ ‖Y w 1‖≤BY₂) →
    ∃ r>0, ∃ K≥0, ∀ w∈ball A r, w∉range (physicalMomentPoint a b χ) →
      ∀ j : Fin 2, ‖(H w).ofLp j‖ ≤ K * ‖w-A‖^(-(1/2):ℝ) := by
  classical
  intro ε d A Aplus Y H HT HS hd hClear hY
  obtain ⟨rG,hrG,CG,hCG,hG⟩ := actual_curvedG_and_phase_common_tip_cap
    (a:=a) (χ:=χ) (h:=h) (R:=R) (lam:=lam) (ε:=ε) hb hu tip
  obtain ⟨rP,hrP,CP,hCP,hPplus⟩ := actual_curvedG_and_phase_common_tip_cap
    (a:=a) (χ:=χ) (h:=h) (R:=R) (lam:=lam) (ε:=ε) hb hu true
  obtain ⟨rZ,hrZ,hZ⟩ := C.physical_airy_norm_two_sided_small_tip_ball hBox q hq
  let scale := Real.rpow (q:ℝ) (2/3:ℝ)
  let c := scale/Q.V
  let MZ := scale*Q.S
  let dinf := szegoInfinity a b χ (deriv χ) (weightLog d)
  let CI := max ‖dinf‖ ‖dinf⁻¹‖
  let CD := Real.exp (physicalSzegoExponentCap δ Kmax L)
  let U := physicalSzegoValueCap δ Kmax
  let B := Real.exp ((q:ℝ)*(CG+‖ell/2‖))
  let V := Real.exp U * Real.exp ((q:ℝ)*(2*CG))
  let CE := 1+Real.exp U*Real.exp ((q:ℝ)*(2*CP))
  let CF := Real.exp (U/2)
  let CT := Real.exp ((2/3:ℝ)*MZ^(3/2:ℝ))
  obtain ⟨CA,hCA,hA⟩ := physicalAiryMatrix_inverse_bound_closedBall MZ
  let K := (BY₁*B+BY₂*B*(V+1))*CE*CF*CT*CA*(2*d7B0GrowthConstant c MZ)*CF*
    (2*CI*CD*Real.sqrt (Real.sqrt (3*b)))
  let r := min rY (min rG (min rP (min rZ (min (M*ρ) ρ))))
  have hr : 0<r := lt_min hrY (lt_min hrG (lt_min hrP (lt_min hrZ (lt_min HT.tube_radius_pos hρ))))
  refine ⟨r,hr,max 0 K,le_max_left _ _,?_⟩
  intro w hw hOff j
  let wM := if tip then w else conj w
  let φ := fun x => LowerEndpointGraph.phaseWithRoot a u h R lam ε x (curvedRoot a b χ x)
  let g := localG u h R lam ε w (rootSheet a u w (curvedRoot a b χ w))
  let l := F true wM
  let θ := l.arg
  let z := (scale:ℂ)*l
  let sector := d7CircleTableSector θ
  let D := szegoFunction a b χ (deriv χ) (weightLog d) wM
  let inside := decide (physicalSameRadiusExitWedge (F true) Aplus I 1 (2*ρ) wM)
  let region := endpointCircleLensRegion tip (F tip w)
  obtain ⟨hAK,hAplusK,hwK,hwMK,hW1,hW2,hWM1,hWM2,hDist⟩ :=
    actual_tip_and_conjugate_original_source_guards hb hends hEven tip hOff
  have hwr : ‖w-A‖<r := by simpa only [mem_ball,dist_eq_norm] using hw
  have hbY : w∈ball A rY := mem_ball.mpr (by rw [dist_eq_norm]; exact hwr.trans_le (min_le_left _ _))
  have hbG : w∈ball A rG := by
    rw [mem_ball,dist_eq_norm]
    exact hwr.trans_le ((min_le_right rY _).trans (min_le_left _ _))
  have htail : ‖w-A‖ < min rP (min rZ (min (M*ρ) ρ)) := by
    exact hwr.trans_le ((min_le_right rY _).trans (min_le_right rG _))
  have hbP : wM∈ball Aplus rP := mem_ball.mpr (by rw [dist_eq_norm,hDist]; exact htail.trans_le (min_le_left _ _))
  have htZ : ‖w-A‖ < min rZ (min (M*ρ) ρ) := htail.trans_le (min_le_right _ _)
  have hbZ : wM∈ball Aplus rZ := mem_ball.mpr (by rw [dist_eq_norm,hDist]; exact htZ.trans_le (min_le_left _ _))
  have htTube : ‖w-A‖ < min (M*ρ) ρ := htZ.trans_le (min_le_right _ _)
  have hrt : ‖w-A‖<ρ := htTube.trans_le (min_le_right _ _)
  have hbTube : w∈ball A (M*ρ) := mem_ball.mpr (by rw [dist_eq_norm]; exact htTube.trans_le (min_le_left _ _))
  have hbTubeM : wM∈ball Aplus (M*ρ) := mem_ball.mpr (by rwa [dist_eq_norm,hDist,←dist_eq_norm])
  obtain ⟨hLog,_,_⟩ := actual_tip_weightLog_and_szego_caps HT HS hd hδ hρ.le hL hP hSmall hAK hbTube hwK
  obtain ⟨hLogM,hD₁,hD₂⟩ := actual_tip_weightLog_and_szego_caps HT HS hd hδ hρ.le hL hP hSmall hAplusK hbTubeM hwMK
  obtain ⟨hY₁,hY₂⟩ := hY w hbY hOff
  have hg : ‖g‖≤CG := (hG w hbG hW1 hW2).1
  have hφ : ‖φ w‖≤2*CG := (hG w hbG hW1 hW2).2
  have hφM : ‖φ wM‖≤2*CP := (hPplus wM hbP hWM1 hWM2).2
  have hq' : 0<(q:ℝ) := by exact_mod_cast hq
  have hc : 0<c := div_pos (Real.rpow_pos_of_pos hq' _) Q.V_pos
  have hzL : c*‖w-A‖≤‖z‖ := by rw [← hDist]; exact (hZ wM hbZ).1
  have hzU : ‖z‖≤MZ := (hZ wM hbZ).2
  have hdistPos : 0<‖w-A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hwK (he.symm ▸ hAK)))
  have hz : z≠0 := norm_pos_iff.mp ((mul_pos hc hdistPos).trans_le hzL)
  have hGExpBound : ‖(q:ℂ)*(g-ell/2)‖ ≤ (q:ℝ)*(CG+‖ell/2‖) := by
    rw [Complex.norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hg (le_refl ‖ell/2‖))) hq'.le
  obtain ⟨hgP,hgI⟩ := norm_exp_and_inverse_le hGExpBound
  have hgM : ‖Complex.exp (-((q:ℂ)*(g-ell/2)))‖≤B := by
    rw [Complex.exp_neg]
    exact hgI
  have hφExpBound : ‖(q:ℂ)*φ w‖≤(q:ℝ)*(2*CG) := by
    rw [Complex.norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hφ hq'.le
  have hφExp : ‖Complex.exp (-((q:ℂ)*φ w))‖ ≤ Real.exp ((q:ℝ)*(2*CG)) := by
    rw [Complex.exp_neg]
    exact (norm_exp_and_inverse_le hφExpBound).2
  have hV : ‖(Complex.exp (weightLog d w))⁻¹*Complex.exp (-((q:ℂ)*φ w))‖≤V := by
    rw [Complex.norm_mul]
    exact mul_le_mul (norm_exp_and_inverse_le hLog).2 hφExp (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨hF,hFi⟩ := physicalTipHalfWeight_both_norm_le hLogM
  have hE := physicalTip_exit_inverse_norm_le q inside hLogM hφM
  have hT := physicalTip_d7Right_bound_closedChart (θ:=θ) hzU
  have hDnonzero : D≠0 := Complex.exp_ne_zero _
  have hCap := physicalTip_H_halfPower_bound
    (a:=a) (b:=b) (d:=d) (χ:=χ) (τ:=τ) (q:=q)
    (w:=w) (ℓ:=ell) (G:=g) (φ:=φ w) (φUpper:=φ wM)
    (dinf:=dinf) (D:=D) (z:=z) (θ:=θ) (c:=c) (M:=MZ)
    (I₀:=CI) (D₀:=CD) (B₁:=BY₁) (B₂:=BY₂) (Aminus:=B) (Aplus:=B)
    (V:=V) (CE:=CE) (CF:=CF) (CT:=CT) (CA:=CA) (CFI:=CF)
    coef sector (!tip) inside region hb hc hz
    (szegoInfinity_ne_zero a b χ (deriv χ) (weightLog d))
    (show curvedGamma a b χ (if !tip then conj w else w) ≠ 0 from curvedGamma_ne_zero _ _ _ _)
    hDnonzero (le_max_left ‖dinf‖ ‖dinf⁻¹‖) (le_max_right ‖dinf‖ ‖dinf⁻¹‖)
    hD₁ hD₂ hY₁ hY₂ hgM (show ‖Complex.exp ((q:ℂ)*(g-ell/2))‖≤B from hgP)
    hV (by cases tip <;> exact hE) (by cases tip <;> exact hF) hT (hA sector z hzU)
    (by cases tip <;> exact hFi)
  have hIn : ‖w-(E tip).chart.tip‖<(E tip).ρ := by rwa [hTips,hSizes]
  have hOther : (E (!tip)).ρ ≤ ‖w-(E (!tip)).chart.tip‖ := by
    have hSep : ‖A-(E (!tip)).chart.tip‖=2*b := by
      cases tip
      · rw [hTips]
        change ‖cartPoint a (-b)-cartPoint a b‖=2*b
        rw [norm_sub_rev]
        exact CurvedRoot.endpoints_distance a b hb
      · rw [hTips]
        exact CurvedRoot.endpoints_distance a b hb
    have hTri := norm_add_le (A-w) (w-(E (!tip)).chart.tip)
    rw [sub_add_sub_cancel,hSep,norm_sub_rev A w] at hTri
    rw [hSizes]
    linarith only [hTri,hrt,hρb]
  have hExit : inside=true ↔ physicalSameRadiusExitWedge (F true) Aplus I 1 (2*ρ) wM := by
    change decide (physicalSameRadiusExitWedge (F true) Aplus I 1 (2*ρ) wM)=true ↔ _
    by_cases h' : physicalSameRadiusExitWedge (F true) Aplus I 1 (2*ρ) wM <;> simp [h']
  have hSame := actual_stopped_H_inside_eq_tip_factorization E Q F hq τ hX coef
    (u:=u) (h:=h) (R:=R) (lam:=lam) (ρ:=ρ) ell hRight tip inside hIn hOther hClear hExit
  have hBound : ‖Matrix.replicateRow (Fin 1) (H w).ofLp‖ ≤ K/‖w-A‖^(1/2:ℝ) := by
    have hSame' : (H w).ofLp = _ := hSame
    rw [hSame']
    cases tip <;> exact hCap hdistPos (hrt.le.trans hρb) hzL hzU
  have hEntry : ‖(H w).ofLp j‖ ≤ ‖Matrix.replicateRow (Fin 1) (H w).ofLp‖ := by
    have heq : ‖Matrix.replicateRow (Fin 1) (H w).ofLp‖ = ∑ i, ‖(H w).ofLp i‖ :=
      Matrix.linfty_opNorm_replicateRow (ι:=Fin 1) (H w).ofLp
    rw [heq]
    exact Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ j)
  refine hEntry.trans (hBound.trans ?_)
  rw [Real.rpow_neg (norm_nonneg _),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _))

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_tip_halfPower_of_physical_Y_cap
