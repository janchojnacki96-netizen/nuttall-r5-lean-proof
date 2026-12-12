import Nuttall.DeficitIActualStoppedHAuxiliaryModelAxesSortedBanksOfPhysicalData
import Nuttall.DeficitIActualStoppedHAugmentedBandAuxiliaryCommonBanks
import Nuttall.DeficitIActualStoppedHRegularOldKCommonOrdinaryBanks
import Nuttall.DeficitIActualStoppedHShortVerticalSortedAuxiliaryBank
import Nuttall.DeficitIActualStoppedSquareNativeFragmentsOnSameP

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory CurvedRoot TruncatedDeformation
  PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube CurvedQuarterRoot
  LensCommonCollar LensPhysicalOrientation LensHorizontalOverlap LowerEndpointGraph
  HomogeneousRow PhysicalPhaseAdapter OuterLog
open scoped Topology ComplexConjugate
noncomputable section

private theorem aux_cast_cut_inverse_chart
    {Q : Scales} {A B : ℂ} {L F F₁ F₂ : ℂ→ℂ} {dlo dhi σ : ℝ}
    (e : A=B) (D : PhysicalEndpointInverseCertificate A L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q A F F₁ F₂ D.Z D.Z₁ σ) :
    let DD : PhysicalEndpointInverseCertificate B L Q.R Q.S dlo dhi Q.K := e ▸ D
    Chart Q B F F₁ F₂ DD.Z DD.Z₁ σ := by
  subst B
  exact C

private theorem aux_cast_cut_inverse_Z
    {Q : Scales} {A B : ℂ} {L : ℂ→ℂ} {dlo dhi : ℝ}
    (e : A=B) (D : PhysicalEndpointInverseCertificate A L Q.R Q.S dlo dhi Q.K) :
    let DD : PhysicalEndpointInverseCertificate B L Q.R Q.S dlo dhi Q.K := e ▸ D
    DD.Z=D.Z := by
  subst B
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- Actual auxiliary banks on the selected rows of the SAME
fixed-square atlas. The input contains only the actual physical
regularity, canonical chart/tube and calendar geometry. The old K,
two short vertical pieces, positive axes and obliques are handled
by their genuinely proved ordinary whole-face limits. -/
theorem actual_stopped_square_auxiliary_ordinary_banks_of_physical_families
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ L' : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam ρ Xr δ Kmax Ls Mcut dlo dhi dloL dhiL μ : ℝ} {χ : ℝ→ℝ} {U Lc : ℂ→ℂ}
    (DU : PhysicalEndpointInverseCertificate (cartPoint a b) U Q.R Q.S dlo dhi Q.K)
    (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) Lc Q.R Q.S dloL dhiL Q.K)
    (CU : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) DU.Z DU.Z₁ 1)
    (CL : Chart Q (cartPoint a (-b)) (F false) (F₁ false) (F₂ false) DL.Z DL.Z₁ (-1))
    (hInv : ∀ z∈ball (0:ℂ) Q.S, DL.Z (conj z)=conj (DU.Z z))
    {dlo' dhi' : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L' tip) Q.R Q.S
      (dlo' tip) (dhi' tip) Q.K)
    (C : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (sideSign tip))
    (hSameU : (D true).Z=DU.Z) (hSameL : (D false).Z=DL.Z)
    (hF : ∀ tip z, F tip z=L' tip (z-(E tip).chart.tip))
    (hTip : ∀ t, (E t).chart.tip=cartPoint a (sideSign t*b))
    (hRad : ∀ t, (E t).ρ=ρ)
    (hGap : ∀ tip, 2*ρ≤‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hOut : ∀ tip, (E tip).o=if tip then I else -I)
    (hb : 0<b) (hu : 0<u) (hρ : 0<ρ) (hρb : ρ<b) (hM : 1≤Mcut)
    (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S) (hSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hdhi : 0<dhi) (hμ : 0<μ) (hAxis : μ*‖DU.Z₁ 0‖≤(-DU.Z₁ 0).re)
    (hAngle : Q.K*(2*ρ)<μ/Q.V)
    (hDhi : ∀ tip, 0<dhi' tip) (hC₁ : ∀ tip, 2*dhi' tip≤Q.C₁)
    (hClip : Q.C₁*ρ≤Q.S)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hχd : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hEven : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (M₀ : Bool→D8StoppedLipParent→CauchyAnalyticSource) (RR : D8StoppedArcRefinement M₀)
    (hFU : F true=fun z => U (z-cartPoint a b))
    (hKRad : ∀ tip, (E tip).chart.Z=(D tip).Z)
    {χ'' : ℝ→ℝ} (hχm : Measurable χ)
    (hχdc : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχdd : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (hAxisK : ∀ tip t, t∈Icc 0 Q.S → (D tip).Z (-(t:ℂ))∈curvedCut b χ)
    (hKSingle : ∀ tip : Bool, ∃ v : ℂ, curvedCut b χ ∩
      {z : ℂ | ‖z-cartPoint a (if tip then b else -b)‖=ρ}={v})
    (hTwo : 2*Q.c₁≤Q.C₁)
    (hSeam : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hRails : ∀ y∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
      ContinuousAt (G false) y ∧ ContinuousAt (G true) y ∧ G false y<χ y ∧ χ y<G true y)
    {n : ℕ} (X : Fin (n+2)→ℝ→ℝ) (label : Fin n→D8AugmentedHeightParent E M₀ RR)
    {lo hi α β : ℝ} (hα : lo<α) (hβ : β<hi)
    (Y : Set ℝ) (hY : Disjoint (Ioo lo hi) Y)
    (hTipMarks : ∀ tip, (E tip).chart.tip.im∈Y)
    (hRayMarks : ∀ tip, ((E tip).outRay 0).im∈Y)
    (hSeamMarks : ∀ tip, d8ActualStoppedLensSeam E Q tip∈Y)
    (hCont : ∀ e, ContinuousOn (X e) (Ioo lo hi))
    (hOrd : ∀ t∈Ioo lo hi, StrictMono (fun e => X e t))
    (hOwn : ∀ i y, y∈Ioo lo hi → cartPoint (X i.castSucc.succ y) y∈
      d8AugmentedHeightParentCarrier E M₀ RR D Q.C₁ b χ (label i))
    (hFibres : ∀ z∈(⋃ e, d8AugmentedHeightParentCarrier E M₀ RR D Q.C₁ b χ e),
      z.im∈Ioo lo hi → ∃ e, z.re=X e z.im)
    (hNativeCrossEvent :
      ∀ j z, z∈((CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M₀ RR)) j).closedSource →
        (z∈curvedCut b χ ∨ (∃ k : Bool×Option Bool, z∈d8InternalAiryUnitAxis (D k.1)
          (actualInternalAiryDirection (actualAuxAiryDirection k.2)) Q.C₁ (E k.1).ρ)) → z.im∈Y)
    (hKCrossEvent : ∀ z, z∈curvedCut b χ →
      (∃ k : Bool×Option Bool, z∈d8InternalAiryUnitAxis (D k.1)
        (actualInternalAiryDirection (actualAuxAiryDirection k.2)) Q.C₁ (E k.1).ρ) → z.im∈Y)
    (hVCrossEvent : ∀ k : Bool×Option Bool, ∀ tip z,
      z∈d8InternalAiryUnitAxis (D k.1)
        (actualInternalAiryDirection (actualAuxAiryDirection k.2)) Q.C₁ (E k.1).ρ →
      z∈actualOriginalVerticalDiskPiece E tip → z.im∈Y)
    (k : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    PhysicalCutTubeClearance a δ Kmax d ρ Mcut 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr Ls (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (Mcut*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    128<d*a →
    h>0 → a=u-h → b^2=4*u*h →
    2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight q τ d)) →
    (∀ l∈closedBall (0:ℂ) Q.S ∩ slitPlane,
      phaseWithRoot a u h R lam ε (DU.Z l) (curvedRoot a b χ (DU.Z l))= -(4/3:ℂ)*l^(3/2:ℂ)) →
    ∀ i tag, label i=Sum.inr tag → ∀ y∈Icc α β, ∃ v : ℂ,
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | z.re<X i.castSucc.succ z.im}]
        (cartPoint (X i.castSucc.succ y) y)) (𝓝 v) ∧
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | X i.castSucc.succ z.im<z.re}]
        (cartPoint (X i.castSucc.succ y) y)) (𝓝 v) := by
  intro ε d ell H HT HS hClear hh ha hb₂ hRC hInt hPhase
  have hKey (tip : Bool) : (E tip).chart.tip=cartPoint a (if tip then b else -b) := by
    rw [hTip tip]
    cases tip <;> simp [sideSign]
  have hTipE (tip : Bool) : (E tip).chart.tip.im=if tip then b else -b := by rw [hKey,cartPoint_im]
  have hInside {y : ℝ} (hy : y∈Icc α β) : y∈Ioo lo hi := ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩
  have hNE {y : ℝ} (hy : y∈Icc α β) : y∉Y := Set.disjoint_left.mp hY (hInside hy)
  have hNativeCircle (tip : Bool) {z : ℂ}
      (hz : ‖z-(E tip).chart.tip‖=(E tip).ρ) :
      ∃ j, z∈((CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M₀ RR)) j).closedSource := by
    have hm : z∈⋃ p, ((E tip).analyticSource p).closedSource := by
      rw [(E tip).closedCarrier_eq]
      exact Or.inl (Or.inl hz)
    obtain ⟨p,hp⟩ := mem_iUnion.mp hm
    have hPar : z∈⋃ j, (d8StoppedContourSource E M₀ j).closedSource :=
      mem_iUnion_of_mem (Sum.inl (tip,p)) hp
    rw [← CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents E M₀ RR)] at hPar
    exact mem_iUnion.mp hPar
  have hA (tip : Bool) (bank : Option Bool) (i : Fin n) {y : ℝ}
      (hi : label i=Sum.inr (some (Sum.inr (tip,bank)))) (hy : y∈Icc α β) := by
    have hMemb := hOwn i y (hInside hy)
    rw [hi] at hMemb
    exact actual_stopped_H_auxiliary_model_axes_sorted_banks_of_physical_data E Q F F₁ F₂ L'
      hq τ hX c DU DL CU CL hInv D C hSameU hSameL hF hTip hRad hGap hOut hb hu hρ hρb hM
      hρR hρS hSmall hdhi hμ hAxis hAngle hDhi hC₁ hClip hχ hEnds hχd hEven hRight hDegree
      M₀ RR tip bank X i.castSucc.succ (hInside hy) Y (hNE hy) hCont hOrd
      hMemb (hTipMarks tip)
      (fun z hz hr => by
        obtain ⟨j,hj⟩ := hNativeCircle tip hr
        exact hNativeCrossEvent j z hj (Or.inr ⟨⟨tip,bank⟩,hz⟩))
      (fun z hz hk => hKCrossEvent z hk ⟨⟨tip,bank⟩,hz⟩)
      (hVCrossEvent ⟨tip,bank⟩) HT HS hClear.le hInt hPhase hFibres
  apply actual_stopped_H_one_augmented_band_auxiliary_common_banks E Q F q p a b u h R lam d ε ρ χ c ell
    M₀ RR D Q.C₁
    (fun tip => by rw [hKey,cartPoint_re])
    (fun tip => by rw [hOut]; cases tip <;> simp)
    X label hα hβ k hOwn
  · intro y hy
    exact ⟨fun e => hNE hy (by simpa only [hTipE, Bool.false_eq_true, if_false, ←e] using hTipMarks false),
      fun e => hNE hy (by simpa only [hTipE, if_true, ←e] using hTipMarks true)⟩
  · exact hRight
  · intro y hy hyb
    have hCut : cartPoint (χ y) y∈curvedCut b χ := by
      change (cartPoint (χ y) y).im∈Icc (-b) b ∧ (cartPoint (χ y) y).re=χ (cartPoint (χ y) y).im
      simp only [cartPoint_re,cartPoint_im,and_true]
      exact Ioo_subset_Icc_self hyb
    let DK (t : Bool) : PhysicalEndpointInverseCertificate
        (cartPoint a (if t then b else -b)) (L' t) Q.R Q.S (dlo' t) (dhi' t) Q.K := hKey t ▸ D t
    have hDK (t : Bool) : (DK t).Z=(D t).Z := aux_cast_cut_inverse_Z (hKey t) (D t)
    have CK (t : Bool) : Chart Q (cartPoint a (if t then b else -b)) (F t) (F₁ t) (F₂ t)
        (DK t).Z (DK t).Z₁ (sideSign t) := aux_cast_cut_inverse_chart (hKey t) (D t) (C t)
    obtain ⟨v,hW,hE⟩ := actual_stopped_H_regular_old_K_common_ordinary_banks E Q F F₁ F₂ L'
      hq τ hX c HS hu hh hb ha hb₂ hDegree hRight hχm hχ hEnds hχd hχdc hχdd DK CK
      (fun t => (hKRad t).trans (hDK t).symm)
      hKey hRad hρb (hDhi true) hρR hρS hSmall
      (fun t ht => hEven t (Ioo_subset_Icc_self ht)) hKSingle
      (fun t s hs => by rw [hDK]; exact hAxisK t s hs)
      hρ hTwo hSeam hyb (fun e => hNE hy (e.symm ▸ hSeamMarks false))
      (fun e => hNE hy (e.symm ▸ hSeamMarks true)) rfl hClear.le hRC hInt
      (fun tip he => by
        obtain ⟨j,hj⟩ := hNativeCircle tip he
        exact hNE hy (by simpa only [cartPoint_im] using hNativeCrossEvent j _ hj (Or.inl hCut)))
      (hRails y)
    have hProj : Continuous (fun z : Fin 2 → ℂ => z k) := continuous_apply k
    exact ⟨v k,hProj.continuousAt.tendsto.comp hW,hProj.continuousAt.tendsto.comp hE⟩
  · intro tip y hy hAt
    have hAttach : ((E tip).chart.tip+(E tip).o*(ρ:ℂ)).im∈Y := by
      have hA := hRayMarks tip
      simpa only [CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,add_zero,hRad] using hA
    exact actual_stopped_H_short_vertical_sorted_auxiliary_bank hq τ hX c E Q F DU CU CL hInv hFU
      hu hh ha hb₂ hρR hρS hSmall hdhi hμ hAxis hAngle hTip hRad hρb hM hχ hEnds hχd rfl
      (fun t ht => (hRight t ht).le) hb (fun t ht => hEven t (Ioo_subset_Icc_self ht))
      hDegree hOut tip k hAt (hNE hy) (hTipMarks tip) hAttach HT HS hRC hClear hInt
  · intro i tip y he hy
    exact (hA tip none i he hy).1 rfl k
  · intro i tip bank y he hy
    exact (hA tip (some bank) i he hy).2 k


/-! Local-cut continuity variant. The old global-measurability API above is unchanged. -/

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
/-- Actual auxiliary banks on the selected rows of the SAME
fixed-square atlas. The input contains only the actual physical
regularity, canonical chart/tube and calendar geometry. The old K,
two short vertical pieces, positive axes and obliques are handled
by their genuinely proved ordinary whole-face limits. -/
theorem actual_stopped_square_auxiliary_ordinary_banks_of_physical_families_of_local_continuity
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ L' : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam ρ Xr δ Kmax Ls Mcut dlo dhi dloL dhiL μ : ℝ} {χ : ℝ→ℝ} {U Lc : ℂ→ℂ}
    (DU : PhysicalEndpointInverseCertificate (cartPoint a b) U Q.R Q.S dlo dhi Q.K)
    (DL : PhysicalEndpointInverseCertificate (cartPoint a (-b)) Lc Q.R Q.S dloL dhiL Q.K)
    (CU : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) DU.Z DU.Z₁ 1)
    (CL : Chart Q (cartPoint a (-b)) (F false) (F₁ false) (F₂ false) DL.Z DL.Z₁ (-1))
    (hInv : ∀ z∈ball (0:ℂ) Q.S, DL.Z (conj z)=conj (DU.Z z))
    {dlo' dhi' : Bool→ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L' tip) Q.R Q.S
      (dlo' tip) (dhi' tip) Q.K)
    (C : ∀ tip, Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip)
      (D tip).Z (D tip).Z₁ (sideSign tip))
    (hSameU : (D true).Z=DU.Z) (hSameL : (D false).Z=DL.Z)
    (hF : ∀ tip z, F tip z=L' tip (z-(E tip).chart.tip))
    (hTip : ∀ t, (E t).chart.tip=cartPoint a (sideSign t*b))
    (hRad : ∀ t, (E t).ρ=ρ)
    (hGap : ∀ tip, 2*ρ≤‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hOut : ∀ tip, (E tip).o=if tip then I else -I)
    (hb : 0<b) (hu : 0<u) (hρ : 0<ρ) (hρb : ρ<b) (hM : 1≤Mcut)
    (hρR : 2*ρ≤Q.R) (hρS : Q.U*(2*ρ)≤Q.S) (hSmall : Q.K*(2*ρ)≤Q.V⁻¹/8)
    (hdhi : 0<dhi) (hμ : 0<μ) (hAxis : μ*‖DU.Z₁ 0‖≤(-DU.Z₁ 0).re)
    (hAngle : Q.K*(2*ρ)<μ/Q.V)
    (hDhi : ∀ tip, 0<dhi' tip) (hC₁ : ∀ tip, 2*dhi' tip≤Q.C₁)
    (hClip : Q.C₁*ρ≤Q.S)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hχd : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hEven : ∀ y∈Icc (-b) b, χ (-y)=χ y)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (M₀ : Bool→D8StoppedLipParent→CauchyAnalyticSource) (RR : D8StoppedArcRefinement M₀)
    (hFU : F true=fun z => U (z-cartPoint a b))
    (hKRad : ∀ tip, (E tip).chart.Z=(D tip).Z)
    {χ'' : ℝ→ℝ}
    (hχdc : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hχdd : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (hAxisK : ∀ tip t, t∈Icc 0 Q.S → (D tip).Z (-(t:ℂ))∈curvedCut b χ)
    (hKSingle : ∀ tip : Bool, ∃ v : ℂ, curvedCut b χ ∩
      {z : ℂ | ‖z-cartPoint a (if tip then b else -b)‖=ρ}={v})
    (hTwo : 2*Q.c₁≤Q.C₁)
    (hSeam : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hRails : ∀ y∈Ioo (d8ActualStoppedLensSeam E Q false) (d8ActualStoppedLensSeam E Q true),
      let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
      ContinuousAt (G false) y ∧ ContinuousAt (G true) y ∧ G false y<χ y ∧ χ y<G true y)
    {n : ℕ} (X : Fin (n+2)→ℝ→ℝ) (label : Fin n→D8AugmentedHeightParent E M₀ RR)
    {lo hi α β : ℝ} (hα : lo<α) (hβ : β<hi)
    (Y : Set ℝ) (hY : Disjoint (Ioo lo hi) Y)
    (hTipMarks : ∀ tip, (E tip).chart.tip.im∈Y)
    (hRayMarks : ∀ tip, ((E tip).outRay 0).im∈Y)
    (hSeamMarks : ∀ tip, d8ActualStoppedLensSeam E Q tip∈Y)
    (hCont : ∀ e, ContinuousOn (X e) (Ioo lo hi))
    (hOrd : ∀ t∈Ioo lo hi, StrictMono (fun e => X e t))
    (hOwn : ∀ i y, y∈Ioo lo hi → cartPoint (X i.castSucc.succ y) y∈
      d8AugmentedHeightParentCarrier E M₀ RR D Q.C₁ b χ (label i))
    (hFibres : ∀ z∈(⋃ e, d8AugmentedHeightParentCarrier E M₀ RR D Q.C₁ b χ e),
      z.im∈Ioo lo hi → ∃ e, z.re=X e z.im)
    (hNativeCrossEvent :
      ∀ j z, z∈((CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M₀ RR)) j).closedSource →
        (z∈curvedCut b χ ∨ (∃ k : Bool×Option Bool, z∈d8InternalAiryUnitAxis (D k.1)
          (actualInternalAiryDirection (actualAuxAiryDirection k.2)) Q.C₁ (E k.1).ρ)) → z.im∈Y)
    (hKCrossEvent : ∀ z, z∈curvedCut b χ →
      (∃ k : Bool×Option Bool, z∈d8InternalAiryUnitAxis (D k.1)
        (actualInternalAiryDirection (actualAuxAiryDirection k.2)) Q.C₁ (E k.1).ρ) → z.im∈Y)
    (hVCrossEvent : ∀ k : Bool×Option Bool, ∀ tip z,
      z∈d8InternalAiryUnitAxis (D k.1)
        (actualInternalAiryDirection (actualAuxAiryDirection k.2)) Q.C₁ (E k.1).ρ →
      z∈actualOriginalVerticalDiskPiece E tip → z.im∈Y)
    (k : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    PhysicalCutTubeClearance a δ Kmax d ρ Mcut 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr Ls (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (Mcut*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    128<d*a →
    h>0 → a=u-h → b^2=4*u*h →
    2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (scaledMellinWeight q τ d)) →
    (∀ l∈closedBall (0:ℂ) Q.S ∩ slitPlane,
      phaseWithRoot a u h R lam ε (DU.Z l) (curvedRoot a b χ (DU.Z l))= -(4/3:ℂ)*l^(3/2:ℂ)) →
    ∀ i tag, label i=Sum.inr tag → ∀ y∈Icc α β, ∃ v : ℂ,
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | z.re<X i.castSucc.succ z.im}]
        (cartPoint (X i.castSucc.succ y) y)) (𝓝 v) ∧
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | X i.castSucc.succ z.im<z.re}]
        (cartPoint (X i.castSucc.succ y) y)) (𝓝 v) := by
  intro ε d ell H HT HS hClear hh ha hb₂ hRC hInt hPhase
  have hKey (tip : Bool) : (E tip).chart.tip=cartPoint a (if tip then b else -b) := by
    rw [hTip tip]
    cases tip <;> simp [sideSign]
  have hTipE (tip : Bool) : (E tip).chart.tip.im=if tip then b else -b := by rw [hKey,cartPoint_im]
  have hInside {y : ℝ} (hy : y∈Icc α β) : y∈Ioo lo hi := ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩
  have hNE {y : ℝ} (hy : y∈Icc α β) : y∉Y := Set.disjoint_left.mp hY (hInside hy)
  have hNativeCircle (tip : Bool) {z : ℂ}
      (hz : ‖z-(E tip).chart.tip‖=(E tip).ρ) :
      ∃ j, z∈((CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M₀ RR)) j).closedSource := by
    have hm : z∈⋃ p, ((E tip).analyticSource p).closedSource := by
      rw [(E tip).closedCarrier_eq]
      exact Or.inl (Or.inl hz)
    obtain ⟨p,hp⟩ := mem_iUnion.mp hm
    have hPar : z∈⋃ j, (d8StoppedContourSource E M₀ j).closedSource :=
      mem_iUnion_of_mem (Sum.inl (tip,p)) hp
    rw [← CauchyPhysicalNativeCells.physicalSources_carrier (d8StoppedArcParents E M₀ RR)] at hPar
    exact mem_iUnion.mp hPar
  have hA (tip : Bool) (bank : Option Bool) (i : Fin n) {y : ℝ}
      (hi : label i=Sum.inr (some (Sum.inr (tip,bank)))) (hy : y∈Icc α β) := by
    have hMemb := hOwn i y (hInside hy)
    rw [hi] at hMemb
    exact actual_stopped_H_auxiliary_model_axes_sorted_banks_of_physical_data E Q F F₁ F₂ L'
      hq τ hX c DU DL CU CL hInv D C hSameU hSameL hF hTip hRad hGap hOut hb hu hρ hρb hM
      hρR hρS hSmall hdhi hμ hAxis hAngle hDhi hC₁ hClip hχ hEnds hχd hEven hRight hDegree
      M₀ RR tip bank X i.castSucc.succ (hInside hy) Y (hNE hy) hCont hOrd
      hMemb (hTipMarks tip)
      (fun z hz hr => by
        obtain ⟨j,hj⟩ := hNativeCircle tip hr
        exact hNativeCrossEvent j z hj (Or.inr ⟨⟨tip,bank⟩,hz⟩))
      (fun z hz hk => hKCrossEvent z hk ⟨⟨tip,bank⟩,hz⟩)
      (hVCrossEvent ⟨tip,bank⟩) HT HS hClear.le hInt hPhase hFibres
  apply actual_stopped_H_one_augmented_band_auxiliary_common_banks E Q F q p a b u h R lam d ε ρ χ c ell
    M₀ RR D Q.C₁
    (fun tip => by rw [hKey,cartPoint_re])
    (fun tip => by rw [hOut]; cases tip <;> simp)
    X label hα hβ k hOwn
  · intro y hy
    exact ⟨fun e => hNE hy (by simpa only [hTipE, Bool.false_eq_true, if_false, ←e] using hTipMarks false),
      fun e => hNE hy (by simpa only [hTipE, if_true, ←e] using hTipMarks true)⟩
  · exact hRight
  · intro y hy hyb
    have hCut : cartPoint (χ y) y∈curvedCut b χ := by
      change (cartPoint (χ y) y).im∈Icc (-b) b ∧ (cartPoint (χ y) y).re=χ (cartPoint (χ y) y).im
      simp only [cartPoint_re,cartPoint_im,and_true]
      exact Ioo_subset_Icc_self hyb
    let DK (t : Bool) : PhysicalEndpointInverseCertificate
        (cartPoint a (if t then b else -b)) (L' t) Q.R Q.S (dlo' t) (dhi' t) Q.K := hKey t ▸ D t
    have hDK (t : Bool) : (DK t).Z=(D t).Z := aux_cast_cut_inverse_Z (hKey t) (D t)
    have CK (t : Bool) : Chart Q (cartPoint a (if t then b else -b)) (F t) (F₁ t) (F₂ t)
        (DK t).Z (DK t).Z₁ (sideSign t) := aux_cast_cut_inverse_chart (hKey t) (D t) (C t)
    obtain ⟨v,hW,hE⟩ := actual_stopped_H_regular_old_K_common_ordinary_banks_of_local_continuity E Q F F₁ F₂ L'
      hq τ hX c HS hu hh hb ha hb₂ hDegree hRight hχ hEnds hχd hχdc hχdd DK CK
      (fun t => (hKRad t).trans (hDK t).symm)
      hKey hRad hρb (hDhi true) hρR hρS hSmall
      (fun t ht => hEven t (Ioo_subset_Icc_self ht)) hKSingle
      (fun t s hs => by rw [hDK]; exact hAxisK t s hs)
      hρ hTwo hSeam hyb (fun e => hNE hy (e.symm ▸ hSeamMarks false))
      (fun e => hNE hy (e.symm ▸ hSeamMarks true)) rfl hClear.le hRC hInt
      (fun tip he => by
        obtain ⟨j,hj⟩ := hNativeCircle tip he
        exact hNE hy (by simpa only [cartPoint_im] using hNativeCrossEvent j _ hj (Or.inl hCut)))
      (hRails y)
    have hProj : Continuous (fun z : Fin 2 → ℂ => z k) := continuous_apply k
    exact ⟨v k,hProj.continuousAt.tendsto.comp hW,hProj.continuousAt.tendsto.comp hE⟩
  · intro tip y hy hAt
    have hAttach : ((E tip).chart.tip+(E tip).o*(ρ:ℂ)).im∈Y := by
      have hA := hRayMarks tip
      simpa only [CauchyLensEndpointAssemblyData.outRay,cauchyCircleOutRay,add_zero,hRad] using hA
    exact actual_stopped_H_short_vertical_sorted_auxiliary_bank hq τ hX c E Q F DU CU CL hInv hFU
      hu hh ha hb₂ hρR hρS hSmall hdhi hμ hAxis hAngle hTip hRad hρb hM hχ hEnds hχd rfl
      (fun t ht => (hRight t ht).le) hb (fun t ht => hEven t (Ioo_subset_Icc_self ht))
      hDegree hOut tip k hAt (hNE hy) (hTipMarks tip) hAttach HT HS hRC hClear hInt
  · intro i tip y he hy
    exact (hA tip none i he hy).1 rfl k
  · intro i tip bank y he hy
    exact (hA tip (some bank) i he hy).2 k

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_square_auxiliary_ordinary_banks_of_physical_families

#print axioms Nuttall.DeficitI.actual_stopped_square_auxiliary_ordinary_banks_of_physical_families_of_local_continuity
