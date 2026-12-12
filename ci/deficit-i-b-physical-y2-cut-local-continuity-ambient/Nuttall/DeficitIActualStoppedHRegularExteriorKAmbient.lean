import Nuttall.DeficitICauchyActualStoppedH
import Nuttall.DeficitIPhysicalY2ActualCircleEnvelope
import Nuttall.DeficitIActualD7AmbientValueCaps
import Nuttall.DeficitIActualRegularNodeScalarExitCaps
import Nuttall.DeficitIMellinActualLensRowIdentity
import Nuttall.DeficitIPhysicalTipHRowNorm

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation HomogeneousRow
open CurvedRoot OuterLog LowerEndpointGraph PhysicalPhaseAdapter OuterModel
open PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube SzegoInfinity
open Airy Airy.Saddle OuterReflection CurvedQuarterRoot OuterPhysicalPrefactor LensCommonCollar
open scoped ComplexConjugate Topology Matrix Matrix.Norms.Operator
noncomputable section

set_option maxHeartbeats 2400000 in
/-- Ambient cap at any true regular nonreal K point strictly outside
both disks. The literal outer selector may vary; exact same raw
Y₂, G, phase and outer inverse uniform caps bound all labels
without claiming analyticity through K. -/
theorem actual_stopped_H_ambient_at_regular_nonreal_exterior_K_of_local_continuity
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam ρ dTube δ Kmax M Xr Lcap y : ℝ} {χ χ'' : ℝ→ℝ}
    (hρ : 0 < ρ) (hb : 0 < b) (hu : 0 < u)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a) (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hDeriv : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog dTube)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain dTube) (physicalSzegoGuard a))
    (hL : 0 ≤ Lcap) (hy : y∈Ioo (-b) b) (hyN : y≠0) (ell : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let k := cartPoint (χ y) y
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    (∀ tip, (E tip).ρ<‖k-(E tip).chart.tip‖) →
    dTube=d → 128 ≤ d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∃ B≥0, ∀ᶠ z in 𝓝 k, z∉range (physicalMomentPoint a b χ) →
      ∀ j : Fin 2, ‖(H z).ofLp j‖ ≤ B := by
  intro ε d k H hDisk hdEq hAclear hInt
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0 < d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hClear : 128 < d*k.re := by
    rw [show k.re=χ y from cartPoint_re _ _]
    exact hAclear.trans_lt (mul_lt_mul_of_pos_left (hRight y hy) hd)
  have hkIm : k.im=y := cartPoint_im _ _
  have hkN : k.im≠0 := by rwa [hkIm]
  have hp : k≠cartPoint a b := by
    intro he
    have h := congrArg Complex.im he
    rw [hkIm,cartPoint_im] at h
    exact hy.2.ne h
  have hm : k≠cartPoint a (-b) := by
    intro he
    have h := congrArg Complex.im he
    rw [hkIm,cartPoint_im] at h
    exact hy.1.ne h.symm
  have hK : k∈curvedCut b χ := by
    change k.im∈Icc (-b) b ∧ k.re=χ k.im
    rw [hkIm]
    exact ⟨Ioo_subset_Icc_self hy,cartPoint_re _ _⟩
  have hT : ∀ᶠ z in 𝓝 k, z∈physicalCutTube (curvedCut b χ) (M*ρ) :=
    HT.tube_open.mem_nhds (HT.cut_subset hK)
  have hN (tip : Bool) : ∀ᶠ z in 𝓝 k, (E tip).ρ<‖z-(E tip).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually
      (Ioi_mem_nhds (hDisk tip))
  let A := cartPoint a b
  let A' := cartPoint a (-b)
  let r := min ‖k-A‖ ‖k-A'‖/2
  let T := max ‖k-A‖ ‖k-A'‖+1
  have hPos : 0< min ‖k-A‖ ‖k-A'‖ := lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hp))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hm))
  have hr : 0 < r := by dsimp only [r]; linarith only [hPos]
  have hTpos : 0 < T := by
    have h : 0 ≤ max ‖k-A‖ ‖k-A'‖ := (norm_nonneg _).trans (le_max_left _ _)
    dsimp only [T]; linarith only [h]
  have hDist (A₀ : ℂ) (hLo : min ‖k-A‖ ‖k-A'‖≤‖k-A₀‖)
      (hHi : ‖k-A₀‖ ≤ max ‖k-A‖ ‖k-A'‖) :
      ∀ᶠ z in 𝓝 k, r≤‖z-A₀‖ ∧ ‖z-A₀‖ ≤ T := by
    have hc : ContinuousAt (fun z : ℂ => ‖z-A₀‖) k :=
      (continuous_id.sub continuous_const).norm.continuousAt
    have h1 : r<‖k-A₀‖ := by dsimp only [r]; linarith only [hPos,hLo]
    have h2 : ‖k-A₀‖ < T := by dsimp only [T]; linarith only [hHi]
    exact ((hc.tendsto.eventually (Ioo_mem_nhds h1 h2)).mono
      (fun _ hz => ⟨hz.1.le,hz.2.le⟩))
  obtain ⟨BY,hY⟩ := physical_homogeneousY₂_off_source_local_envelope_of_local_continuity hq c τ hX hb  hχ
    hEnds hEven hDeriv hDerivCont hSecond hp hm hClear hInt
  let P := kernelPolynomial c
  let B₁ := ‖P.eval k‖+1
  have hPoly : ContinuousAt (fun z => ‖P.eval z‖) k := P.continuous.continuousAt.norm
  have hB₁ : ∀ᶠ z in 𝓝 k, ‖P.eval z‖ ≤ B₁ :=
    (hPoly.tendsto.eventually (Iio_mem_nhds (by dsimp only [B₁]; linarith))).mono
      (fun _ hz => le_of_lt hz)
  obtain ⟨Bm,Bp,Bφ,_,hSc⟩ := actual_regular_node_ambient_scalar_exit_caps
    (a:=a) (b:=b) (u:=u) (h:=h) (R:=R) (lam:=lam) (d:=d) (ε:=ε) (χ:=χ)
    q ell k hu hb hd hkN hp hm hClear
  have HT' : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) := hdEq ▸ HT
  have HS' : SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
    (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
    (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a) := hdEq ▸ HS
  let S := B₁*Bm+BY*Bp*(Bφ+1)
  let Cw := physicalSzegoValueCap δ Kmax
  let Ncap := 2*Real.exp (szegoInfinityExponentCap Cw Lcap)*
    Real.exp (physicalSzegoExponentCap δ Kmax Lcap)*quarterLensBound 1 T r
  refine ⟨max 0 (S*Ncap),le_max_left _ _,?_⟩
  filter_upwards [hT,hN false,hN true,hDist A (min_le_left _ _) (le_max_left _ _),
    hDist A' (min_le_right _ _) (le_max_right _ _),hY,hB₁,hSc]
    with z hTube hD0 hD1 hDa hDb hYY hBB hScW
  intro hOff j
  have hCut : z∉curvedCut b χ := by
    intro hk
    apply hOff
    rw [physicalMomentPoint_range_eq hEnds]
    exact Or.inl hk
  have hNv : ‖physicalMellinOuterModelInv a b d χ z‖ ≤ Ncap :=
    (actual_D7_value_caps_off_cut_in_tube HT' HS' hL hr hTpos
      hTube hCut hDa.1 hDb.1 hDa.2 hDb.2).1
  let tag := d8ActualStoppedOuterLensLabel E Q ρ F χ z
  let row := physicalMellinLensRow tag q p a b u h R lam d ε χ c ell z
  have hRow : ‖row 0‖+‖row 1‖ ≤ S := by
    have hEq := actualMellin_lensRow_eq_rawYUSRow (u:=u) (h:=h) (R:=R) (lam:=lam)
      hq τ hX c (fun y hy => (hRight y hy).le) hAclear tag ell z
    change row=_ at hEq
    rw [hEq]
    have hY₁ : ‖physicalHomogeneousY c a b χ q τ d z 0‖ ≤ B₁ := by
      rwa [physicalHomogeneousY_first]
    exact physicalYUSRow_norm_sum_le hY₁ (hYY hOff) hScW.1 hScW.2.1 hScW.2.2.1
  have hS : 0 ≤ S := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hRow
  have hDiskZ (tip : Bool) : (E tip).ρ≤‖z-(E tip).chart.tip‖ := by
    cases tip
    · exact hD0.le
    · exact hD1.le
  rw [show H z=_ from d8ActualStoppedH_outer E Q F q p a b u h R lam d ε ρ χ c ell hDiskZ]
  let v := row ᵥ* physicalMellinOuterModelInv a b d χ z
  change ‖v j‖ ≤ _
  have hV : ‖Matrix.replicateRow (Fin 1) v‖ ≤ S*Ncap :=
    (physicalTip_row_mul_norm_le _ _).trans (mul_le_mul hRow hNv (norm_nonneg _) hS)
  have hV' : ‖Matrix.replicateRow (Fin 1) v‖=∑ i, ‖v i‖ := Matrix.linfty_opNorm_replicateRow (ι:=Fin 1) v
  have hEntry : ‖v j‖≤‖Matrix.replicateRow (Fin 1) v‖ := by
    rw [hV']
    exact Finset.single_le_sum (fun i _ => norm_nonneg (v i)) (Finset.mem_univ j)
  exact (hEntry.trans hV).trans (le_max_right _ _)

/-- Compatibility: the result only needs the literal cut continuity. -/
theorem actual_stopped_H_ambient_at_regular_nonreal_exterior_K
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0 < q) (τ : ℝ) (hX : 0 < Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam ρ dTube δ Kmax M Xr Lcap y : ℝ} {χ χ'' : ℝ→ℝ}
    (hρ : 0 < ρ) (hb : 0 < b) (hu : 0 < u)
    (hχm : Measurable χ) (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a) (hRight : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hEven : ∀ y ∈ Ioo (-b) b, χ (-y)=χ y)
    (hDeriv : ∀ y ∈ Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y ∈ Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog dTube)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain dTube) (physicalSzegoGuard a))
    (hL : 0 ≤ Lcap) (hy : y∈Ioo (-b) b) (hyN : y≠0) (ell : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let k := cartPoint (χ y) y
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    (∀ tip, (E tip).ρ<‖k-(E tip).chart.tip‖) →
    dTube=d → 128 ≤ d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∃ B≥0, ∀ᶠ z in 𝓝 k, z∉range (physicalMomentPoint a b χ) →
      ∀ j : Fin 2, ‖(H z).ofLp j‖ ≤ B := by
  exact @actual_stopped_H_ambient_at_regular_nonreal_exterior_K_of_local_continuity
    E Q F q p hq τ hX c a b u
    h R lam ρ dTube δ Kmax M Xr Lcap y χ
    χ'' hρ hb hu hχ hEnds hRight hEven hDeriv hDerivCont hSecond HT
    HS hL hy hyN ell

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_ambient_at_regular_nonreal_exterior_K

#print axioms Nuttall.DeficitI.actual_stopped_H_ambient_at_regular_nonreal_exterior_K_of_local_continuity
