import Nuttall.DeficitICauchyActualStoppedHChartBuffer
import Nuttall.DeficitIPhysicalCutClearance

namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation CurvedRoot
open LensCommonCollar LensPhysicalOrientation PhysicalCutClearance

/-- A nontrivial endpoint lens label really lies in the physical cut
tube: at small model radius compare to the actual tip; out in the
horizontal part project to the actual inward axis using the exact
short vertical model segment. This is the clearance gate for a
compact-section bound when the chart label is allowed to vary. -/
theorem actual_endpoint_active_label_mem_physical_cut_tube
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool→ℂ→ℂ) (tip : Bool)
    {b ρ M : ℝ} {χ : ℝ→ℝ} {z : ℂ}
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z
      (Z₁ tip) (LensHorizontalOverlap.sideSign tip))
    (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁) (hTube : Q.V*(2*Q.C₁)≤M)
    (hAxis : ∀ t∈Icc 0 Q.S, (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (hChart : d8ActualStoppedEndpointChartRegion E Q F tip z)
    (hActive : endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F tip z)≠none) :
    z∈physicalCutTube (curvedCut b χ) (M*ρ) := by
  let ζ := F tip z
  let Z := (E tip).chart.Z
  let A := (E tip).chart.tip
  have hP : z∈closedBall A Q.R := by
    rw [mem_closedBall,dist_eq_norm]
    exact hChart.1.le
  have hS : 0<Q.S := Q.t₀_pos.trans (Q.t₀_lt_t₁.trans Q.t₁_lt_S)
  have hZeta : ζ∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right]
    exact hChart.2.le
  have hZv : Z ζ=z := C.left z hP hZeta
  change infDist z (curvedCut b χ)<M*ρ
  by_cases hRad : 2*(Q.C₁*ρ)≤‖ζ‖
  · obtain ⟨hRe,hIm⟩ := endpoint_activeProfile_re_neg_abs_im_lt hρ Q.c₁_pos hSmall tip hRad hActive
    let t := -ζ.re
    have ht0 : 0<t := neg_pos.mpr hRe
    have htS : t≤Q.S := by
      have hh : t=|ζ.re| := (abs_of_neg hRe).symm
      rw [hh]
      exact (Complex.abs_re_le_norm ζ).trans hChart.2.le
    have hT : (-(t:ℂ))∈closedBall (0:ℂ) Q.S := by
      rw [mem_closedBall,dist_zero_right,norm_neg,Complex.norm_of_nonneg ht0.le]
      exact htS
    have hDiff : ‖ζ-(-(t:ℂ))‖=|ζ.im| := by
      have he : ζ-(-(t:ℂ))=(ζ.im:ℂ)*I := by
        apply Complex.ext <;> simp [t,Complex.mul_re,Complex.mul_im]
      simp only [he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    have hDz := C.distortion _ hT ζ hZeta
    change ‖Z ζ-Z (-(t:ℂ))‖≤Q.V*‖ζ-(-(t:ℂ))‖ at hDz
    rw [hZv,hDiff] at hDz
    have hK := hAxis t ⟨ht0.le,htS⟩
    have hN : infDist z (curvedCut b χ) ≤ dist z (Z (-(t:ℂ))) := infDist_le_dist_of_mem hK
    rw [dist_eq_norm] at hN
    have hC : Q.c₁≤2*Q.C₁ := by linarith only [hSmall,Q.c₁_pos]
    have hA : Q.V*Q.c₁≤M := (mul_le_mul_of_nonneg_left hC Q.V_pos.le).trans hTube
    have hLast : Q.V*(Q.c₁*ρ)≤M*ρ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right hA hρ.le
    exact ((hN.trans hDz).trans_lt (mul_lt_mul_of_pos_left hIm Q.V_pos)).trans_le hLast
  · have hK := hAxis 0 ⟨le_rfl,hS.le⟩
    have hZA : Z 0=A := C.zero
    simp only [Complex.ofReal_zero,neg_zero] at hK
    change Z 0∈curvedCut b χ at hK
    rw [hZA] at hK
    have hDz := C.distortion 0 (mem_closedBall_self hS.le) ζ hZeta
    change ‖Z ζ-Z 0‖≤Q.V*‖ζ-0‖ at hDz
    rw [hZv,hZA,sub_zero] at hDz
    have hN : infDist z (curvedCut b χ) ≤ dist z A := infDist_le_dist_of_mem hK
    rw [dist_eq_norm] at hN
    have hLast : Q.V*(2*(Q.C₁*ρ))≤M*ρ := by
      calc
        _ = (Q.V*(2*Q.C₁))*ρ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hTube hρ.le
    exact ((hN.trans hDz).trans_lt (mul_lt_mul_of_pos_left (lt_of_not_ge hRad) Q.V_pos)).trans_le hLast

/-- A fixed width chosen from the uniform chart before constructing
the physical Szegő tube and before taking q large. The actual
clearance producer accepts every fixed positive M. -/
theorem exists_fixed_actual_endpoint_label_tube_width (Q : Scales) :
    ∃ M : ℝ, 1<M ∧ Q.V*(2*Q.C₁)<M ∧ Q.c₁/Q.m<M := by
  let base := max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m))
  let M := 1+base
  have hIn : base<M := by dsimp only [M]; linarith
  refine ⟨M, (show 1≤base from le_max_left _ _).trans_lt hIn, ?_, ?_⟩
  · exact ((le_max_left (Q.V*(2*Q.C₁)) (Q.c₁/Q.m)).trans
      (show max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m)≤base from le_max_right _ _)).trans_lt hIn
  · exact ((le_max_right (Q.V*(2*Q.C₁)) (Q.c₁/Q.m)).trans
      (show max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m)≤base from le_max_right _ _)).trans_lt hIn

/-- The same physical HT acquired for the fixed M supplies the strict
Mellin logarithm guard on every nontrivial actual endpoint label. -/
theorem actual_endpoint_active_label_strict_mellin_clearance
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool→ℂ→ℂ) (tip : Bool)
    {a b d δ Kmax ρ M : ℝ} {χ : ℝ→ℝ} {z : ℂ}
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z
      (Z₁ tip) (LensHorizontalOverlap.sideSign tip))
    (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁) (hM : Q.V*(2*Q.C₁)≤M)
    (hAxis : ∀ t∈Icc 0 Q.S, (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (hChart : d8ActualStoppedEndpointChartRegion E Q F tip z)
    (hActive : endpointTwoLipAngularRegion tip (lensTurnAngleAtSq ρ Q.c₁ Q.C₁) (F tip z)≠none)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ)) :
    128<d*z.re := by
  have hw := actual_endpoint_active_label_mem_physical_cut_tube E Q F F₁ F₂ Z₁ tip C
    hρ hSmall hM hAxis hChart hActive
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
    (HT.tube_disk_pointwise z hw z (mem_closedBall_self hρ.le)).1

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_endpoint_active_label_mem_physical_cut_tube
#print axioms Nuttall.DeficitI.exists_fixed_actual_endpoint_label_tube_width
#print axioms Nuttall.DeficitI.actual_endpoint_active_label_strict_mellin_clearance
