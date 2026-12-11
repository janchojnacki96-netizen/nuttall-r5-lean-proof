import Nuttall.DeficitICauchyNativeEndpointCollar
import Nuttall.DeficitICauchyLensEndpointAssembly

/-! Produce the actual 27-source endpoint frame from the verified
circle partition of the same physical inverse chart. The explicit
radius condition is the shortness test for the two native collars. -/

noncomputable section

open Complex Set Metric
open scoped ComplexConjugate

namespace Nuttall.DeficitI

/-- The signed vertical component already recorded by C's physical
chart is the scalar outward-axis premise of D's circle partition. -/
theorem d8NativeEndpoint_outwardAxis {a : ℂ} {σ : ℝ}
    (ha : a ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    (hVert : ‖a‖/2 ≤ σ*a.im) :
    ‖(σ : ℂ)*Complex.I‖ = 1 ∧
      1/2 ≤ cauchyArcUnitProjection (cauchyCurveUnitTangent a) ((σ : ℂ)*Complex.I) := by
  constructor
  · rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    rcases hσ with h|h <;> simp [h]
  · have hP : cauchyArcUnitProjection (cauchyCurveUnitTangent a) ((σ : ℂ)*Complex.I) =
        (σ*a.im)/‖a‖ := by
      change (conj ((‖a‖⁻¹ : ℝ) • a) * ((σ : ℂ)*Complex.I)).re = _
      simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
        Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
      rw [div_eq_mul_inv]
      ring
    rw [hP]
    exact (le_div_iff₀ (norm_pos_iff.mpr ha)).mpr (by linarith only [hVert])

/-- The frame keeps the original physical charts and real radial
stops. The named circle partition supplies the exit nodes. Its exit
parameters are the unique physical hits in the whole inverse disk,
so they agree with the independently recorded C exits, after the
existing equality of the two model-ray labels is applied. -/
theorem d8NativeEndpoint_frame_from_physicalInverseWithUniformCap
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K C₁ ρ σ : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K)
    (hS : 0 < S) (hdhi : 0 < dhi) (hρ : 0 < ρ) (hC : 2*dhi ≤ C₁)
    (hCut : C₁*ρ < S) (hσ : σ = 1 ∨ σ = -1)
    (hVert : ‖D.Z₁ 0‖/2 ≤ σ*(D.Z₁ 0).im)
    (hShort : (2*(K/((8/9 : ℝ)*dlo)^3)/((7/8 : ℝ)*‖D.Z₁ 0‖)^2) *
      (((9/8 : ℝ)*‖D.Z₁ 0‖)*(C₁*ρ)) ≤ 1) :
    ∃ E : CauchyLensEndpointAssemblyData,
      E.C = max 1 ((9/8 : ℝ)*‖D.Z₁ 0‖*C₁) ∧
      E.chart.R = S ∧ E.chart.linear = D.Z₁ 0 ∧
      E.chart.Z = D.Z ∧ E.chart.W = D.Z₁ ∧ E.chart.tip = A ∧ E.ρ = ρ ∧
      E.o = (σ : ℂ)*Complex.I ∧
      ∀ j : Bool, (E.collar j).stop = C₁*ρ ∧ (E.collar j).start ∈ Ioo 0 (C₁*ρ) ∧
        ∀ t ∈ Icc 0 S, ‖D.Z (cauchyAiryLensDirection j*(t : ℂ))-A‖ = ρ →
          t = (E.collar j).start := by
  let C := d8NativeEndpointChart D hS.le hdhi
  let o := (σ : ℂ)*Complex.I
  obtain ⟨ho,haxis⟩ := d8NativeEndpoint_outwardAxis C.linear_ne_zero hσ hVert
  have hProd : 2 ≤ ‖D.Z₁ 0‖*C₁ := by
    calc
      2 = dhi⁻¹*(2*dhi) := by field_simp [hdhi.ne'] <;> ring
      _ ≤ ‖D.Z₁ 0‖*C₁ := mul_le_mul D.centerSpeedLower hC (by positivity) (norm_nonneg _)
  have hCbig : 1 < (7/8 : ℝ)*‖D.Z₁ 0‖*C₁ := by nlinarith only [hProd]
  obtain ⟨r,α,β,angles,hr,_,⟨i,h8,h16⟩,_,_⟩ :=
    cauchyAiryLens_vertical_circle_partition (Z:=D.Z) (W:=D.Z₁)
      (z:=A) (a:=D.Z₁ 0) (o:=o) hS.le C.linear_ne_zero ho D.zero
      (fun w hw => (D.first w hw).1) D.relativeFirst haxis hρ hCut.le hCbig
  let T (j : Bool) : CauchyLensEndpointCollar C ρ :=
    d8NativeEndpointCollar D hS hdhi j (hr j).1 (hr j).2.1.le hCut (hr j).2.2
  let node (j : Bool) : ℕ := if j = i then 8 else 16
  have hNode (j : Bool) : node j = 8 ∨ node j = 16 := by
    by_cases he : j=i <;> simp [node,he]
  have hDistinct : node true ≠ node false := by cases i <;> decide
  have hJoin (j : Bool) :
      C.point (T j).side (T j).start = cauchyCirclePoint A o ρ (cauchyLensCircleCut α β (node j)) := by
    change D.Z (cauchyAiryLensDirection j*(r j : ℂ)) =
      cauchyCirclePoint A o ρ (cauchyLensCircleCut α β (node j))
    have h8val : (↑(8 : Fin 24) : ℕ) = 8 := by decide
    have h16val : (↑(16 : Fin 24) : ℕ) = 16 := by decide
    have J₈ : D.Z (cauchyAiryLensDirection i*(r i : ℂ)) =
        cauchyCirclePoint A o ρ (cauchyLensCircleCut α β 8) := by
      simpa only [cauchyLensCircleCellPatch_angular,zero_div,add_zero,h8val] using h8.symm
    have J₁₆ : D.Z (cauchyAiryLensDirection (!i)*(r (!i) : ℂ)) =
        cauchyCirclePoint A o ρ (cauchyLensCircleCut α β 16) := by
      simpa only [cauchyLensCircleCellPatch_angular,zero_div,add_zero,h16val] using h16.symm
    by_cases hji : j=i
    · subst j
      simpa only [node,if_pos rfl] using J₈
    · have hOpp : j = !i := by
        cases i <;> cases j <;> first | rfl | exact (hji rfl).elim
      simpa only [hOpp,node,if_neg (show (!i) ≠ i by cases i <;> decide)] using J₁₆
  let V := (9/8 : ℝ)*‖D.Z₁ 0‖
  let cap := max 1 (V*C₁)
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hLen (j : Bool) : (T j).len ≤ V*(C₁*ρ) := by
    have hN : (T j).len ≤ V*(C₁*ρ-r j) := (T j).length_le_native_speed
    exact hN.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (hr j).1.le) hV)
  have hK0 : 0 ≤ K/((8/9 : ℝ)*dlo)^3 :=
    (norm_nonneg (D.Z₂ 0)).trans (D.secondBound 0 (mem_closedBall_self hS.le))
  have hKap (j : Bool) : 0 ≤ (T j).κ := by
    change 0 ≤ 2*(K/((8/9 : ℝ)*dlo)^3)/((7/8 : ℝ)*‖D.Z₁ 0‖)^2
    exact div_nonneg (mul_nonneg (by norm_num) hK0) (sq_nonneg _)
  have hShort' (j : Bool) : (T j).κ*(T j).len ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hLen j) (hKap j)).trans hShort
  have hLen' (j : Bool) : (T j).len ≤ cap*ρ := by
    calc
      _ ≤ V*(C₁*ρ) := hLen j
      _ = (V*C₁)*ρ := (mul_assoc _ _ _).symm
      _ ≤ cap*ρ := mul_le_mul_of_nonneg_right (le_max_right _ _) hρ.le
  let E : CauchyLensEndpointAssemblyData :=
    { chart := C, ρ := ρ, ρ_pos := hρ, o := o, o_unit := ho, axis := haxis,
      α := α, β := β, angles := angles, collar := T, side := fun _ => rfl,
      node := node, node_values := hNode, node_distinct := hDistinct, join := hJoin,
      C := cap, C_ge := le_max_left _ _, len_bound := hLen', short := hShort' }
  refine ⟨E,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro j
  refine ⟨rfl,⟨(hr j).1,(hr j).2.1⟩,?_⟩
  intro t ht htρ
  have hrS : r j ∈ Icc 0 S := ⟨(hr j).1.le,(hr j).2.1.le.trans hCut.le⟩
  exact (C.rayData j).radius_strictMono.injOn ht hrS (htρ.trans (hr j).2.2.symm)

theorem d8NativeEndpoint_frame_from_physicalInverseWithChartScalars
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K C₁ ρ σ : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K)
    (hS : 0 < S) (hdhi : 0 < dhi) (hρ : 0 < ρ) (hC : 2*dhi ≤ C₁)
    (hCut : C₁*ρ < S) (hσ : σ = 1 ∨ σ = -1)
    (hVert : ‖D.Z₁ 0‖/2 ≤ σ*(D.Z₁ 0).im)
    (hShort : (2*(K/((8/9 : ℝ)*dlo)^3)/((7/8 : ℝ)*‖D.Z₁ 0‖)^2) *
      (((9/8 : ℝ)*‖D.Z₁ 0‖)*(C₁*ρ)) ≤ 1) :
    ∃ E : CauchyLensEndpointAssemblyData,
      E.chart.R = S ∧ E.chart.linear = D.Z₁ 0 ∧
      E.chart.Z = D.Z ∧ E.chart.W = D.Z₁ ∧ E.chart.tip = A ∧ E.ρ = ρ ∧
      E.o = (σ : ℂ)*Complex.I ∧
      ∀ j : Bool, (E.collar j).stop = C₁*ρ ∧ (E.collar j).start ∈ Ioo 0 (C₁*ρ) ∧
        ∀ t ∈ Icc 0 S, ‖D.Z (cauchyAiryLensDirection j*(t : ℂ))-A‖ = ρ →
          t = (E.collar j).start := by
  obtain ⟨E,_,hR,hLinear,hZ,hW,hA,hρ',ho,hT⟩ :=
    d8NativeEndpoint_frame_from_physicalInverseWithUniformCap D hS hdhi hρ hC hCut hσ hVert hShort
  exact ⟨E,hR,hLinear,hZ,hW,hA,hρ',ho,hT⟩

/-- Backwards-compatible projection of the same native frame. -/
theorem d8NativeEndpoint_frame_from_physicalInverse
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K C₁ ρ σ : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K)
    (hS : 0 < S) (hdhi : 0 < dhi) (hρ : 0 < ρ) (hC : 2*dhi ≤ C₁)
    (hCut : C₁*ρ < S) (hσ : σ = 1 ∨ σ = -1)
    (hVert : ‖D.Z₁ 0‖/2 ≤ σ*(D.Z₁ 0).im)
    (hShort : (2*(K/((8/9 : ℝ)*dlo)^3)/((7/8 : ℝ)*‖D.Z₁ 0‖)^2) *
      (((9/8 : ℝ)*‖D.Z₁ 0‖)*(C₁*ρ)) ≤ 1) :
    ∃ E : CauchyLensEndpointAssemblyData,
      E.chart.Z = D.Z ∧ E.chart.W = D.Z₁ ∧ E.chart.tip = A ∧ E.ρ = ρ ∧
      E.o = (σ : ℂ)*Complex.I ∧
      ∀ j : Bool, (E.collar j).stop = C₁*ρ ∧ (E.collar j).start ∈ Ioo 0 (C₁*ρ) ∧
        ∀ t ∈ Icc 0 S, ‖D.Z (cauchyAiryLensDirection j*(t : ℂ))-A‖ = ρ →
          t = (E.collar j).start := by
  obtain ⟨E,_,_,hZ,hW,hA,hρ',ho,hT⟩ :=
    d8NativeEndpoint_frame_from_physicalInverseWithChartScalars D hS hdhi hρ hC hCut hσ hVert hShort
  exact ⟨E,hZ,hW,hA,hρ',ho,hT⟩

end Nuttall.DeficitI
