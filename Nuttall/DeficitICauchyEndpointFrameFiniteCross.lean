import Nuttall.DeficitICauchyEndpointFramePair

/-! Physical cross entries between finite pieces of the two D27
frames. The auxiliary closed disks supply a gap, not an extra
Cauchy source. -/

namespace Nuttall.DeficitI

open Complex Set

noncomputable section

/-- The 24 circle cells and the two finite collars; the ray is
deliberately a different class of source. -/
abbrev CauchyEndpointFinitePiece := Sum (Fin 24) Bool

namespace CauchyEndpointFinitePiece

def toPiece : CauchyEndpointFinitePiece → CauchyLensEndpointPiece
  | .inl i => .inl i
  | .inr j => .inr (some j)

def length (E : CauchyLensEndpointAssemblyData) : CauchyEndpointFinitePiece → ℝ
  | .inl i => E.cellLen i
  | .inr j => (E.collar j).len

theorem support (E : CauchyLensEndpointAssemblyData) (i : CauchyEndpointFinitePiece) :
    E.support i.toPiece = Icc 0 (i.length E) := by cases i <;> rfl

theorem data (E : CauchyLensEndpointAssemblyData) (i : CauchyEndpointFinitePiece) :
    CauchyFiniteArcData (E.point i.toPiece) (E.velocity i.toPiece) (i.length E) := by
  rcases i with i|j
  · exact E.cellFinite i
  · exact (E.collar j).finiteData

theorem length_le (E : CauchyLensEndpointAssemblyData) (i : CauchyEndpointFinitePiece) :
    i.length E ≤ E.C*E.ρ := by
  rcases i with i|j
  · have H := (E.angles.cell_length_bounds E.ρ_pos.le i).2
    have Hp : Real.pi/4 ≤ E.C := (by linarith only [Real.pi_lt_four] : Real.pi/4 ≤ 1).trans E.C_ge
    exact H.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left Hp E.ρ_pos.le)
  · exact E.len_bound j

end CauchyEndpointFinitePiece

/-- Any physical parameter of an existing piece lies in the
previously proved envelope. This uses the analytic-source AE-facing
representation only on its own exact support. -/
theorem CauchyLensEndpointAssemblyData.point_mem_closedEnvelope
    (E : CauchyLensEndpointAssemblyData) (i : CauchyLensEndpointPiece)
    {s : ℝ} (hs : s ∈ E.support i) :
    E.point i s ∈ E.closedEnvelope := by
  rw [← E.analyticSource_point i hs]
  exact Or.inr (mem_iUnion_of_mem i (subset_closure
    ⟨s,by simpa only [E.analyticSource_support i] using hs,rfl⟩))

/-- Both normalized operators for a finite cross pair. A common gap
at least as large as either radius gives a scale-free matrix cap. -/
theorem d8EndpointFrames_finite_crossOperators
    (U L : CauchyLensEndpointAssemblyData) {δ : ℝ} (hδ : 0 < δ)
    (hU : U.ρ ≤ δ) (hL : L.ρ ≤ δ)
    (hGap : ∀ z ∈ U.closedEnvelope, ∀ w ∈ L.closedEnvelope, δ ≤ ‖z-w‖)
    (i j : CauchyEndpointFinitePiece)
    {σ τ : ℂ} (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let B := √(U.C*L.C)/(2*Real.pi)
    ∃ T V : CauchyArcOp, ‖T‖ ≤ B ∧ ‖V‖ ≤ B ∧
      CauchyEndpointBlockRep (U.support i.toPiece) (L.support j.toPiece)
        (U.point i.toPiece) (L.point j.toPiece) (L.velocity j.toPiece) σ T ∧
      CauchyEndpointBlockRep (L.support j.toPiece) (U.support i.toPiece)
        (L.point j.toPiece) (U.point i.toPiece) (U.velocity i.toPiece) τ V := by
  intro B
  have hsep (s : ℝ) (hs : s ∈ Icc 0 (i.length U))
      (t : ℝ) (ht : t ∈ Icc 0 (j.length L)) :
      δ ≤ ‖U.point i.toPiece s-L.point j.toPiece t‖ :=
    hGap _ (U.point_mem_closedEnvelope i.toPiece (s := s) (by rwa [i.support U])) _
      (L.point_mem_closedEnvelope j.toPiece (s := t) (by rwa [j.support L]))
  obtain ⟨T,V,hT,hV,hTr,hVr⟩ :=
    cauchyEndpointSeparatedArcs_both (i.data U) (j.data L) hσ hτ hδ hsep
  have hCU : 0 ≤ U.C := zero_le_one.trans U.C_ge
  have hCL : 0 ≤ L.C := zero_le_one.trans L.C_ge
  have hUL := (i.length_le U).trans (mul_le_mul_of_nonneg_left hU hCU)
  have hLL := (j.length_le L).trans (mul_le_mul_of_nonneg_left hL hCL)
  have hprod : i.length U*j.length L ≤ (U.C*L.C)*δ^2 := by
    calc
      _ ≤ (U.C*δ)*(L.C*δ) :=
        mul_le_mul hUL hLL (j.data L).length_nonneg (mul_nonneg hCU hδ.le)
      _ = _ := by ring
  have hcap : √(i.length U*j.length L)/(2*Real.pi*δ) ≤ B := by
    calc
      _ ≤ √((U.C*L.C)*δ^2)/(2*Real.pi*δ) :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hprod) (by positivity)
      _ = B := by
        rw [Real.sqrt_mul (mul_nonneg hCU hCL), Real.sqrt_sq hδ.le]
        unfold B
        field_simp [hδ.ne', Real.pi_pos.ne'] <;> ring
  exact ⟨T,V,hT.trans hcap,hV.trans hcap,by simpa only [i.support U,j.support L] using hTr,
    by simpa only [i.support U,j.support L] using hVr⟩


/-- Exact gap data for the physical upper/lower pair. These are the
same reach premises as the already checked physical frame gap; the
extra radius comparisons are arithmetic consequences. -/
theorem d8PhysicalEndpointFrames_cross_block_gap (U L : CauchyLensEndpointAssemblyData)
    {b kU kL KU KL : ℝ}
    (hyU : U.chart.tip.im = b) (hyL : L.chart.tip.im = -b)
    (huU : U.o = I) (huL : L.o = -I)
    (hstopU : ∀ j, (U.collar j).stop ≤ kU*U.ρ)
    (hstopL : ∀ j, (L.collar j).stop ≤ kL*L.ρ)
    (hKU : 1 ≤ KU) (hKL : 1 ≤ KL)
    (hcapU : (9/8 : ℝ)*‖U.chart.linear‖*kU ≤ KU)
    (hcapL : (9/8 : ℝ)*‖L.chart.linear‖*kL ≤ KL)
    (hsmall : KU*U.ρ+KL*L.ρ ≤ b) :
    0 < b ∧ U.ρ ≤ b ∧ L.ρ ≤ b ∧
      (∀ z ∈ U.closedEnvelope, ∀ w ∈ L.closedEnvelope, b ≤ ‖z-w‖) := by
  have hU : 0 ≤ KU*U.ρ := mul_nonneg (zero_le_one.trans hKU) U.ρ_pos.le
  have hL : 0 ≤ KL*L.ρ := mul_nonneg (zero_le_one.trans hKL) L.ρ_pos.le
  have hUb : U.ρ ≤ b := calc
    _ ≤ KU*U.ρ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hKU U.ρ_pos.le
    _ ≤ KU*U.ρ+KL*L.ρ := le_add_of_nonneg_right hL
    _ ≤ _ := hsmall
  have hLb : L.ρ ≤ b := calc
    _ ≤ KL*L.ρ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hKL L.ρ_pos.le
    _ ≤ KU*U.ρ+KL*L.ρ := le_add_of_nonneg_left hU
    _ ≤ _ := hsmall
  refine ⟨U.ρ_pos.trans_le hUb,hUb,hLb,?_⟩
  intro z hz w hw
  exact d8PhysicalEndpointFrames_cross_gap U L hyU hyL huU huL
    hstopU hstopL hKU hKL hcapU hcapL hsmall hz hw

end
end Nuttall.DeficitI
