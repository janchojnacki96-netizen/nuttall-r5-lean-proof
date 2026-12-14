import Nuttall.DeficitIIFirstModeTipFactorBounds
import Nuttall.DeficitIActualTipConjugateSourceGuards
import Nuttall.DeficitIPhysicalTipCurvedSheetCommonCap
import Nuttall.DeficitIIFirstModeSzego
import Nuttall.DeficitILensCommonCollarPhysicalAiryTwoSided
import Nuttall.DeficitIAiryPhysicalInverseCompact
import Nuttall.DeficitIPhysicalTipHBoundedFactors

namespace Nuttall.DeficitII
open Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation CurvedRoot CurvedQuarterRoot
open HomogeneousRow OuterLog OuterModel OuterReflection OuterPhysicalPrefactor JumpAlgebra SzegoRegularizedTrace SzegoInfinity
open SzegoLocalTubeBound SzegoPhysicalTube PhysicalCutClearance
open PhysicalPhaseAdapter LensCommonCollar LowerEndpointGraph Airy Airy.Saddle
open scoped Matrix Matrix.Norms.Operator ComplexConjugate
noncomputable section

private theorem firstMode_tipHalfWeight_both_norm_le {d L : ℝ} {w : ℂ}
    (hL : ‖firstModeLog d w‖ ≤ L) :
    ‖(firstModeHalfWeightUnit d w : Mat)‖ ≤ Real.exp (L/2) ∧
    ‖(↑(firstModeHalfWeightUnit d w)⁻¹ : Mat)‖ ≤ Real.exp (L/2) := by
  let x := firstModeLog d w / 2
  let t := Complex.exp x
  have hx : ‖x‖ ≤ L/2 := by
    have hh : ‖x‖ = ‖firstModeLog d w‖/2 := by
      dsimp only [x]
      rw [norm_div]
      norm_num
    rw [hh]
    linarith
  have h₁ : ‖t‖ ≤ Real.exp (L/2) := by
    change ‖Complex.exp x‖ ≤ _
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hx)
  have h₂ : ‖t⁻¹‖ ≤ Real.exp (L/2) := by
    change ‖(Complex.exp x)⁻¹‖ ≤ _
    rw [← Complex.exp_neg,Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by simpa only [norm_neg] using hx))
  have h₃ : d7Weight t=JumpAlgebra.gaugeInv t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d7Weight,JumpAlgebra.gaugeInv]
  have h₄ : d7WeightInverse t=JumpAlgebra.gauge t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d7WeightInverse,JumpAlgebra.gauge]
  change ‖d7Weight t‖ ≤ _ ∧ ‖d7WeightInverse t‖ ≤ _
  rw [h₃,h₄]
  constructor
  · rw [mat2_norm_eq_max_row_sum]
    change max (‖t‖+‖(0:ℂ)‖) (‖(0:ℂ)‖+‖t⁻¹‖) ≤ _
    simpa only [norm_zero,add_zero,zero_add] using (max_le h₁ h₂)
  · rw [mat2_norm_eq_max_row_sum]
    change max (‖t⁻¹‖+‖(0:ℂ)‖) (‖(0:ℂ)‖+‖t‖) ≤ _
    simpa only [norm_zero,add_zero,zero_add] using (max_le h₂ h₁)


private theorem exp_tip_exit_inverse_norm_le {U Φ : ℝ} (q : ℕ)
    (inside : Bool) {x φ : ℂ} (hLog : ‖x‖ ≤ U) (hφ : ‖φ‖ ≤ Φ) :
    ‖if inside then d7ExitShear
      (-d7ExitCoefficient (Complex.exp (x)) φ (q:ℝ)) else (1:Mat)‖ ≤
      1 + Real.exp U * Real.exp ((q:ℝ)*Φ) := by
  let f := Complex.exp (x)
  let v := d7ExitCoefficient f φ (q:ℝ)
  have hf : ‖f‖ ≤ Real.exp U := by
    change ‖Complex.exp (x)‖ ≤ _
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hLog)
  have hφExp : ‖Complex.exp ((q:ℂ)*φ)‖ ≤ Real.exp ((q:ℝ)*Φ) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [Complex.norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hφ (by positivity)
  have hv : ‖v‖ ≤ Real.exp U*Real.exp ((q:ℝ)*Φ) := by
    change ‖f*Complex.exp ((q:ℂ)*φ)‖ ≤ _
    rw [Complex.norm_mul]
    exact mul_le_mul hf hφExp (norm_nonneg _) (Real.exp_pos _).le
  cases inside
  · change ‖(1:Mat)‖ ≤ _
    rw [norm_one]
    exact le_add_of_nonneg_right (by positivity)
  · change ‖d7ExitShear (-v)‖ ≤ _
    have ht := norm_add_le (1:Mat) (d7ExitShear (-v)-1)
    rw [add_comm (1:Mat),sub_add_cancel,norm_one,d7ExitShear_sub_one_norm,norm_neg] at ht
    exact ht.trans (add_le_add (le_refl (1:ℝ)) hv)


set_option maxHeartbeats 7000000 in
/-- Fixed-q half-power envelope for the literal stopped H at the genuine
tip. The only row input is the common original-source Y cap, not a cap
on H, a conformal factor, or any normalized Cauchy row. -/
theorem firstMode_stopped_H_tip_halfPower_of_literal_Y_bounds
    (G : D10ActualStoppedContour)
    {q p : ℕ} (hq : 0<q) (coef : Fin p→ℂ)
    {a b u h R lam d ε ρ : ℝ} {χ : ℝ→ℝ} (ell : ℂ) (tip : Bool)
    (hb : 0<b) (hu : 0<u) (hρ : 0<ρ) (hρb : ρ ≤ b)
    (hTips : ∀ j, (G.E j).chart.tip = cartPoint a (if j then b else -b))
    (hSizes : ∀ j, (G.E j).ρ = ρ)
    (hends : χ (-b)=a ∧ χ b=a)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    {F₁ F₂ Z Z₁ : ℂ→ℂ} {σ : ℝ}
    (C : LensCommonCollar.Chart G.Q (cartPoint a b) (G.F true) F₁ F₂ Z Z₁ σ)
    (hBox : 0<G.Q.R) {Xr L η U S B₀ : ℝ} (hS : 0<S) (hL : 0≤L)
    (HS : SzegoLocalTubeData a b Xr L η B₀ U χ (deriv χ) (firstModeLog d)
      (physicalCutTube (curvedCut b χ) S) (firstModeLogDomain d) univ)
    {rY BY₁ BY₂ : ℝ} (hrY : 0<rY) :
    let A := cartPoint a (if tip then b else -b)
    let Aplus := cartPoint a b
    let H := firstModeStoppedH G q p a b u h R lam d ε ρ χ coef ell
    (∀ w∈ball A rY, w∉range (physicalMomentPoint a b χ) →
      ‖(kernelPolynomial coef).eval w‖≤BY₁ ∧ ‖firstModeY₂ q p a b d ε χ coef w‖≤BY₂) →
    ∃ r>0, ∃ K≥0, ∀ w∈ball A r, w∉range (physicalMomentPoint a b χ) →
      ∀ j : Fin 2, ‖(H w).ofLp j‖ ≤ K * ‖w-A‖^(-(1/2):ℝ) := by
  classical
  intro A Aplus H hY
  let Q := G.Q
  let E := G.E
  let F := G.F
  obtain ⟨rG,hrG,CG,hCG,hG⟩ := actual_curvedG_and_phase_common_tip_cap
    (a:=a) (χ:=χ) (h:=h) (R:=R) (lam:=lam) (ε:=ε) hb hu tip
  obtain ⟨rP,hrP,CP,hCP,hPplus⟩ := actual_curvedG_and_phase_common_tip_cap
    (a:=a) (χ:=χ) (h:=h) (R:=R) (lam:=lam) (ε:=ε) hb hu true
  obtain ⟨rZ,hrZ,hZ⟩ := C.physical_airy_norm_two_sided_small_tip_ball hBox q hq
  let scale := Real.rpow (q:ℝ) (2/3:ℝ)
  let c := scale/Q.V
  let MZ := scale*Q.S
  let dinf := szegoInfinity a b χ (deriv χ) (firstModeLog d)
  let CI := max ‖dinf‖ ‖dinf⁻¹‖
  let C₀ := max B₀ (2*U/η)*(L+1)/2
  let CD := Real.exp (U/2+(2*b)*C₀)
  let B := Real.exp ((q:ℝ)*(CG+‖ell/2‖))
  let V := Real.exp U * Real.exp ((q:ℝ)*(2*CG))
  let CE := 1+Real.exp U*Real.exp ((q:ℝ)*(2*CP))
  let CF := Real.exp (U/2)
  let CT := Real.exp ((2/3:ℝ)*MZ^(3/2:ℝ))
  obtain ⟨CA,hCA,hA⟩ := physicalAiryMatrix_inverse_bound_closedBall MZ
  let K := (BY₁*B+BY₂*B*(V+1))*CE*CF*CT*CA*(2*d7B0GrowthConstant c MZ)*CF*
    (2*CI*CD*Real.sqrt (Real.sqrt (3*b)))
  let r := min rY (min rG (min rP (min rZ (min S ρ))))
  have hr : 0<r := lt_min hrY (lt_min hrG (lt_min hrP (lt_min hrZ (lt_min hS hρ))))
  refine ⟨r,hr,max 0 K,le_max_left _ _,?_⟩
  intro w hw hOff j
  let wM := if tip then w else conj w
  let φ := fun x => LowerEndpointGraph.phaseWithRoot a u h R lam ε x (curvedRoot a b χ x)
  let g := localG u h R lam ε w (rootSheet a u w (curvedRoot a b χ w))
  let l := F true wM
  let θ := l.arg
  let z := (scale:ℂ)*l
  let sector := d7CircleTableSector θ
  let D := szegoFunction a b χ (deriv χ) (firstModeLog d) wM
  let inside := decide (physicalSameRadiusExitWedge (F true) Aplus I 1 (2*ρ) wM)
  let region := endpointCircleLensRegion tip (F tip w)
  obtain ⟨hAK,hAplusK,hwK,hwMK,hW1,hW2,hWM1,hWM2,hDist⟩ :=
    actual_tip_and_conjugate_original_source_guards hb hends hEven tip hOff
  have hwr : ‖w-A‖<r := by simpa only [mem_ball,dist_eq_norm] using hw
  have hbY : w∈ball A rY := mem_ball.mpr (by rw [dist_eq_norm]; exact hwr.trans_le (min_le_left _ _))
  have hbG : w∈ball A rG := by
    rw [mem_ball,dist_eq_norm]
    exact hwr.trans_le ((min_le_right rY _).trans (min_le_left _ _))
  have htail : ‖w-A‖ < min rP (min rZ (min S ρ)) := by
    exact hwr.trans_le ((min_le_right rY _).trans (min_le_right rG _))
  have hbP : wM∈ball Aplus rP := mem_ball.mpr (by rw [dist_eq_norm,hDist]; exact htail.trans_le (min_le_left _ _))
  have htZ : ‖w-A‖ < min rZ (min S ρ) := htail.trans_le (min_le_right _ _)
  have hbZ : wM∈ball Aplus rZ := mem_ball.mpr (by rw [dist_eq_norm,hDist]; exact htZ.trans_le (min_le_left _ _))
  have htTube : ‖w-A‖ < min S ρ := htZ.trans_le (min_le_right _ _)
  have hrt : ‖w-A‖<ρ := htTube.trans_le (min_le_right _ _)
  have hbTube : w∈ball A S := mem_ball.mpr (by rw [dist_eq_norm]; exact htTube.trans_le (min_le_left _ _))
  have hbTubeM : wM∈ball Aplus S := mem_ball.mpr (by rwa [dist_eq_norm,hDist,←dist_eq_norm])
  have hTube (o z : ℂ) (ho : o∈curvedCut b χ) (hz : z∈ball o S) :
      z∈physicalCutTube (curvedCut b χ) S :=
    (infDist_le_dist_of_mem ho).trans_lt (mem_ball.mp hz)
  have hTw := hTube A w hAK hbTube
  have hTM := hTube Aplus wM hAplusK hbTubeM
  have hLog := HS.value_bound w hTw
  have hLogM := HS.value_bound wM hTM
  have hPref := exp_firstModeLog (HS.tube_subset hTw)
  have hPrefM := exp_firstModeLog (HS.tube_subset hTM)
  have hDistM : ‖wM-Aplus‖≤b := by
    rw [hDist]
    exact hrt.le.trans hρb
  have hOtherDist : ‖wM-cartPoint a (-b)‖≤3*b := by
    have e := norm_add_le (wM-Aplus) (Aplus-cartPoint a (-b))
    rw [sub_add_sub_cancel,show ‖Aplus-cartPoint a (-b)‖=2*b from
      CurvedRoot.endpoints_distance a b hb] at e
    linarith only [e,hDistM]
  have hSq : ‖curvedRoot a b χ wM‖^2≤(2*b)^2 := by
    rw [curvedRoot_norm_sq hWM1 hWM2,sq]
    have e := mul_le_mul hDistM hOtherDist (norm_nonneg _) hb.le
    nlinarith only [e,hb]
  have hRoot : ‖curvedRoot a b χ wM‖≤2*b := by
    by_contra! h
    exact (not_lt_of_ge hSq) (pow_lt_pow_left₀ h (by positivity) (by norm_num : 2≠0))
  have hC₀ : 0≤C₀ := by
    have hU : 0≤U := HS.value_nonneg
    have hη : 0<η := HS.radius_pos
    have hmax : 0 ≤ max B₀ (2*U/η) := (by positivity : 0≤2*U/η).trans (le_max_right _ _)
    dsimp [C₀]
    positivity
  have hExp := (HS.szegoExponent_norm_le hTM hwMK).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hRoot hC₀))
  obtain ⟨hD₁,hD₂⟩ := norm_exp_and_inverse_le (E:=U/2+(2*b)*C₀) hExp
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
  have hV : ‖(firstModePrefactor d w)⁻¹*Complex.exp (-((q:ℂ)*φ w))‖≤V := by
    rw [← hPref,Complex.norm_mul]
    exact mul_le_mul (norm_exp_and_inverse_le hLog).2 hφExp (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨hF,hFi⟩ := firstMode_tipHalfWeight_both_norm_le hLogM
  have hE := exp_tip_exit_inverse_norm_le q inside hLogM hφM
  rw [hPrefM] at hE
  have hT := physicalTip_d7Right_bound_closedChart (θ:=θ) hzU
  have hDnonzero : D≠0 := Complex.exp_ne_zero _
  have hCap := firstMode_tip_generic_halfPower_bound
    (a:=a) (b:=b) (χ:=χ) (q:=q)
    (Y₁:=(kernelPolynomial coef).eval w) (Y₂:=firstModeY₂ q p a b d ε χ coef w)
    (f:=firstModePrefactor d w) (fM:=firstModePrefactor d wM)
    (w:=w) (ℓ:=ell) (G:=g) (φ:=φ w) (φUpper:=φ wM)
    (dinf:=dinf) (D:=D) (z:=z) (θ:=θ) (c:=c) (M:=MZ)
    (I₀:=CI) (D₀:=CD) (B₁:=BY₁) (B₂:=BY₂) (Aminus:=B) (Aplus:=B)
    (V:=V) (CE:=CE) (CF:=CF) (CT:=CT) (CA:=CA) (CFI:=CF)
    (firstModeHalfWeightUnit d wM) sector (!tip) inside region hb hc hz
    (szegoInfinity_ne_zero a b χ (deriv χ) (firstModeLog d))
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
  let Pu := d7ShiftExit inside (d7PhysicalParametrix
    (firstModeOuterUnit a b d χ wM) (firstModeHalfWeightUnit d wM) sector z θ)
      (d7ExitCoefficient (firstModePrefactor d wM) (φ wM) (q:ℝ))
  let Row := physicalYUSRow region q ell g (firstModePrefactor d w) (φ w)
    ((kernelPolynomial coef).eval w) (firstModeY₂ q p a b d ε χ coef w)
  have hPu : firstModeUpperCircleValue (q:ℝ) ρ a b d χ (G.F true) φ wM = Pu := rfl
  have hRow := firstMode_lensRow_eq_tipYUS region q p a b u h R lam d ε χ coef ell w
  have hSame : (H w).ofLp = Row ᵥ* (if tip then Pu else d7Reflection false Pu)⁻¹ := by
    cases tip
    · have hIn' : ‖w-(G.E false).chart.tip‖<(G.E false).ρ := hIn
      simp only [H,firstModeStoppedH,if_pos hIn',WithLp.ofLp_toLp,
        Bool.false_eq_true,if_false,lowerParametrixReflection,
        d7Reflection,d7ReflectionGauge,one_mul,mul_one,d7EntryConj]
      change firstModeLensRow region q p a b u h R lam d ε χ coef ell w ᵥ*
        (Matrix.map (firstModeUpperCircleValue (q:ℝ) ρ a b d χ (G.F true) φ wM) conj)⁻¹ =
        Row ᵥ* (Matrix.map Pu conj)⁻¹
      rw [hPu,hRow] <;> rfl
    · have hIn' : ‖w-(G.E true).chart.tip‖<(G.E true).ρ := hIn
      have hOther' : (G.E false).ρ≤‖w-(G.E false).chart.tip‖ := hOther
      simp only [H,firstModeStoppedH,if_neg (not_lt_of_ge hOther'),if_pos hIn',
        WithLp.ofLp_toLp,if_true]
      change firstModeLensRow region q p a b u h R lam d ε χ coef ell w ᵥ*
        (firstModeUpperCircleValue (q:ℝ) ρ a b d χ (G.F true) φ wM)⁻¹ = Row ᵥ* Pu⁻¹
      rw [hPu,hRow]
  have hBound : ‖Matrix.replicateRow (Fin 1) (H w).ofLp‖ ≤ K/‖w-A‖^(1/2:ℝ) := by
    rw [hSame]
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
end Nuttall.DeficitII

