import Nuttall.DeficitICauchyLensPhysicalSubdivision

/-!
Separated physical blocks at one tip: the straight collar and the
nonadjacent parallel lens arc. The model radial gap is inherited
through the same inverse chart, for either choice of model bank.
The cost estimated below is for one actual cell pair, not a row sum.
-/

namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

/-- The selected parallel subdivision's numerical curvature cap,
times C₁ρ, is at least this positive amount. This is a lower bound
on the cap, not a lower bound on geometric curvature. -/
def d8LensParallelMeshWeight (dlo dhi : ℝ) : ℝ :=
  2 * (((8/9 : ℝ) * dlo)⁻¹ * 134) / (((7/8 : ℝ) * dhi⁻¹)^2)

theorem d8LensParallelMeshWeight_pos {dlo dhi : ℝ} (hdlo : 0 < dlo) (hdhi : 0 < dhi) :
    0 < d8LensParallelMeshWeight dlo dhi := by
  unfold d8LensParallelMeshWeight
  positivity

/-- The exact equal-arclength cell lengths already chosen on the
parallel arc are each O(C₁ρ); no assumption on a positive physical
curvature or on a large subdivision count is needed. -/
theorem PhysicalEndpointInverseCertificate.lensParallel_mesh_le
    {A : ℂ} {F : ℂ → ℂ} {R S dlo dhi K ρ C₁ L : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (hS : 0 < S)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hd : 0 < C₁ * ρ) (hL : 0 ≤ L) :
    cauchyArcSubdivision_length (d8LensSubdivisionCurvature dlo dhi K ρ C₁) L ≤
      (C₁ * ρ) / d8LensParallelMeshWeight dlo dhi := by
  let d := C₁ * ρ
  let U := ((8/9 : ℝ) * dlo)⁻¹
  let m := (7/8 : ℝ) * dhi⁻¹
  let κ := d8LensSubdivisionCurvature dlo dhi K ρ C₁
  let e := cauchyArcSubdivision_length κ L
  let J := d8LensParallelMeshWeight dlo dhi
  have he : 0 ≤ e := cauchyArcSubdivision_length_nonneg κ hL
  have hK : 0 ≤ K / ((8/9 : ℝ) * dlo)^3 :=
    (norm_nonneg _).trans (D.secondBound 0 (mem_closedBall_self hS.le))
  have hA : U*(134/d) ≤ d8LensTurnAccelCap dlo K ρ C₁ := by
    change U*(134/d) ≤ (K / ((8/9 : ℝ) * dlo)^3) * 11^2 + U*(134/d)
    exact (le_add_of_nonneg_left (mul_nonneg hK (sq_nonneg (11 : ℝ))))
  have hkey : J ≤ κ*d := calc
    _ = 2*U*((134/d)*d)/m^2 := by
      change 2*(U*134)/m^2 = _
      rw [div_mul_cancel₀ _ hd.ne', mul_assoc (2 : ℝ) U 134]
    _ = (2*(U*(134/d))/m^2)*d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num)) (sq_nonneg _)) hd.le
  apply (le_div_iff₀ (d8LensParallelMeshWeight_pos hdlo hdhi)).2
  calc
    e*J ≤ e*(κ*d) := mul_le_mul_of_nonneg_left hkey he
    _ = d*(κ*e) := by ring
    _ ≤ d*1 := mul_le_mul_of_nonneg_left (cauchyArcSubdivision_short κ L) hd.le
    _ = d := mul_one _

/-- The original physical collar lies within the d-length model
radius, with the same speed cap already used at the Airy turn. -/
theorem CauchyLensEndpointCollar.len_le_turnSpeed_radius
    {C : CauchyLensEndpointChart} {ρ R S dlo dhi K d : ℝ} {F : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate C.tip F R S dlo dhi K)
    (A : CauchyLensEndpointCollar C ρ) (hZ : C.Z = D.Z) (hstop : A.stop = d)
    (hdlo : 0 < dlo) (hS : 0 < S) :
    A.len ≤ d8LensTurnSpeedCap dlo * d := by
  have hpC : (0 : ℂ) ∈ closedBall (0 : ℂ) C.R := mem_closedBall_self C.R_nonneg
  have hpD : (0 : ℂ) ∈ ball (0 : ℂ) S := mem_ball_self hS
  have hCW := C.deriv 0 hpC
  rw [hZ] at hCW
  have hw : D.Z₁ 0 = C.W 0 := (D.first 0 (ball_subset_closedBall hpD)).1.unique hCW
  have hb := D.first_norm_le_of_mem_ball hdlo hpD
  rw [hw] at hb
  have hCL := norm_sub_norm_le C.linear (C.W 0)
  rw [norm_sub_rev] at hCL
  have hclose := C.close 0 hpC
  have hVC : (9/8 : ℝ) * ‖C.linear‖ ≤ d8LensTurnSpeedCap dlo := by
    unfold d8LensTurnSpeedCap
    linarith only [hCL, hclose, hb, norm_nonneg C.linear]
  have h := A.regular.length_bounds.2
  change A.len ≤ (9/8 : ℝ) * ‖C.linear‖ * (A.stop - A.start) at h
  calc
    _ ≤ _ := h
    _ ≤ d8LensTurnSpeedCap dlo * (A.stop - A.start) :=
      mul_le_mul_of_nonneg_right hVC (sub_nonneg.mpr A.regular.ordered)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hstop, A.start_pos])
      (by unfold d8LensTurnSpeedCap; positivity)

/-- At the same tip the initial collar and the entire certified
parallel segment have a gap of d/Uf. No restriction is needed on
whether the two model bank labels agree. -/
theorem CauchyLensEndpointCollar.parallel_arclength_gap
    {C : CauchyLensEndpointChart} {ρ c₁ C₁ R S dlo dhi K E : ℝ} {F : ℂ → ℂ}
    (D : PhysicalEndpointInverseCertificate C.tip F R S dlo dhi K)
    (A : CauchyLensEndpointCollar C ρ) (side : Bool) (hZ : C.Z = D.Z)
    (hstop : A.stop = C₁ * ρ) (hρ : 0 < ρ) (hc : 0 < c₁)
    (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hE : 2*(C₁*ρ) ≤ E) (hES : E < S)
    {s t : ℝ} (hs : s ∈ Icc 0 A.len)
    (ht : t ∈ Icc 0 (cauchyCurveArclength (d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side)
      (2*(C₁*ρ)) E)) :
    let d := C₁ * ρ
    let ψ := fun u => D.Z (lensTransition ρ c₁ C₁ side u)
    let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side
    d / ((10/9 : ℝ)*dhi) ≤
      ‖A.point s - cauchyCurveArclengthParam ψ w (2*d) (d/2) S t‖ := by
  intro d ψ w
  let i := A.curveIndex s
  let j := cauchyCurveArclengthInv w (2*d) (d/2) S t
  let p := cauchyAiryLensDirection A.side * (i : ℂ)
  let q := lensTransition ρ c₁ C₁ side j
  have H := D.regular_lensParallel side hρ hc hC hsmall hdlo hdhi hE hES
  have hi : i ∈ Icc A.start A.stop := A.curveIndex_mem hs
  have hj : j ∈ Icc (2*d) E := H.inverse_mem ht
  have hd : 0 < d := mul_pos hC hρ
  have hi₀ : 0 ≤ i := A.start_mem.1.trans hi.1
  have hp : ‖p‖ = i := by
    dsimp only [p]
    rw [norm_mul, cauchyAiryLensDirection_unit, one_mul, Complex.norm_of_nonneg hi₀]
  have hq : ‖q‖ = j := lensPoint_norm j side _ (by linarith only [hd, hj.1])
  have hid : i ≤ d := hi.2.trans_eq hstop
  have hiS : i ≤ S := hid.trans (((by linarith only [hd] : d ≤ 2*d).trans hE).trans hES.le)
  have hpD : p ∈ closedBall (0 : ℂ) S := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hp] using hiS
  have hqD : q ∈ closedBall (0 : ℂ) S := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hq] using hj.2.trans hES.le
  have hA : A.point s = D.Z p := by
    rw [A.point_index]
    change C.Z p = D.Z p
    rw [hZ]
  have h := D.model_radius_gap hdhi hpD hqD
  rw [hp, hq, norm_sub_rev] at h
  rw [hA]
  exact (div_le_div_of_nonneg_right (by linarith only [hid, hj.1]) (by positivity)).trans h

/-- Both normalized separated blocks for any one collar cell and any
one parallel cell. Besides the original finite-length cost, this
exports a single bound independent of ρ and of the cell indices.
It is not a norm bound on a sum of the blocks. -/
theorem CauchyLensEndpointCollar.cell_parallelCell_separatedOperators
    {C : CauchyLensEndpointChart} {ρ c₁ C₁ R S dlo dhi K E : ℝ} {F : ℂ → ℂ}
    {σ τ : ℂ}
    (D : PhysicalEndpointInverseCertificate C.tip F R S dlo dhi K)
    (A : CauchyLensEndpointCollar C ρ) (side : Bool) (hZ : C.Z = D.Z)
    (hstop : A.stop = C₁ * ρ) (hρ : 0 < ρ) (hc : 0 < c₁)
    (hC : 0 < C₁) (hsmall : 2*c₁ ≤ C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hE : 2*(C₁*ρ) ≤ E) (hES : E < S)
    (hσ : ‖σ‖ = 1) (hτ : ‖τ‖ = 1) :
    let d := C₁ * ρ
    let ψ := fun u => D.Z (lensTransition ρ c₁ C₁ side u)
    let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side
    let L := cauchyCurveArclength w (2*d) E
    let κ := d8LensSubdivisionCurvature dlo dhi K ρ C₁
    let δ := d / ((10/9 : ℝ)*dhi)
    ∀ i : Fin (cauchyArcSubdivision_count A.κ A.len),
    ∀ j : Fin (cauchyArcSubdivision_count κ L),
    let ℓ := cauchyArcSubdivision_length A.κ A.len
    let M := cauchyArcSubdivision_length κ L
    let a := cauchyArcSubdivision_start A.κ A.len i
    let b := cauchyArcSubdivision_start κ L j
    let γ := fun s => A.point (a+s)
    let η := fun t => cauchyCurveArclengthParam ψ w (2*d) (d/2) S (b+t)
    let v := fun s => A.velocity (a+s)
    let u := fun t => cauchyCurveArclengthTangent w (2*d) (d/2) S (b+t)
    let B := Real.sqrt (ℓ*M) / (2*Real.pi*δ)
    let Q := Real.sqrt (d8LensTurnSpeedCap dlo / d8LensParallelMeshWeight dlo dhi) *
      ((10/9 : ℝ)*dhi) / (2*Real.pi)
    ∃ T U : CauchyArcOp, ‖T‖ ≤ B ∧ ‖U‖ ≤ B ∧ B ≤ Q ∧
        CauchyEndpointBlockRep (Icc 0 ℓ) (Icc 0 M) γ η u σ T ∧
        CauchyEndpointBlockRep (Icc 0 M) (Icc 0 ℓ) η γ v τ U := by
  intro d ψ w L κ δ i j ℓ M a b γ η v u B Q
  let V := d8LensTurnSpeedCap dlo
  let J := d8LensParallelMeshWeight dlo dhi
  let U₀ := (10/9 : ℝ)*dhi
  have hd : 0 < d := mul_pos hC hρ
  have hU₀ : 0 < U₀ := by unfold U₀; positivity
  have hδ : 0 < δ := div_pos hd hU₀
  have hS : 0 < S := (by positivity : 0 < 2 * d).trans (hE.trans_lt hES)
  have H := D.regular_lensParallel side hρ hc hC hsmall hdlo hdhi hE hES
  have P : CauchyBoundedCurvatureArcData
      (cauchyCurveArclengthParam ψ w (2*d) (d/2) S)
      (cauchyCurveArclengthTangent w (2*d) (d/2) S) κ L := H.arclengthParam
  have hA : CauchyFiniteArcData γ v ℓ :=
    (cauchyArcSubdivision_pieces A.curveData i).toFiniteArcData
  have hP : CauchyFiniteArcData η u M :=
    (cauchyArcSubdivision_pieces P j).toFiniteArcData
  have ha : 0 ≤ a := cauchyArcSubdivision_start_nonneg A.κ A.finiteData.length_nonneg i
  have hb : 0 ≤ b := cauchyArcSubdivision_start_nonneg κ P.toFiniteArcData.length_nonneg j
  have hL₁ : a+ℓ ≤ A.len :=
    (cauchyArcSubdivision_end_eq A.κ A.len i).symm.trans_le
      (cauchyArcSubdivision_end_le A.κ A.finiteData.length_nonneg i)
  have hL₂ : b+M ≤ L :=
    (cauchyArcSubdivision_end_eq κ L j).symm.trans_le
      (cauchyArcSubdivision_end_le κ P.toFiniteArcData.length_nonneg j)
  have hsep (s : ℝ) (hs : s ∈ Icc 0 ℓ) (t : ℝ) (ht : t ∈ Icc 0 M) :
      δ ≤ ‖γ s-η t‖ := by
    have hs' : a+s ∈ Icc 0 A.len := ⟨add_nonneg ha hs.1, by linarith only [hL₁, hs.2]⟩
    have ht' : b+t ∈ Icc 0 L := ⟨add_nonneg hb ht.1, by linarith only [hL₂, ht.2]⟩
    exact A.parallel_arclength_gap D side hZ hstop hρ hc hC hsmall hdlo hdhi hE hES hs' ht'
  obtain ⟨T, TT, hT, hTT, repT, repTT⟩ :=
    cauchyEndpointSeparatedArcs_both hA hP hσ hτ hδ hsep
  have hV : 0 < V := by unfold V d8LensTurnSpeedCap; positivity
  have hℓ : ℓ ≤ V*d := (by linarith only [ha, hL₁] : ℓ ≤ A.len).trans
    (A.len_le_turnSpeed_radius D hZ hstop hdlo hS)
  have hM : M ≤ d/J := D.lensParallel_mesh_le (dhi := dhi) hS hdlo hdhi hd
    P.toFiniteArcData.length_nonneg
  have hroot : Real.sqrt (ℓ*M) ≤ d * Real.sqrt (V/J) := calc
    _ ≤ Real.sqrt ((V*d)*(d/J)) :=
      Real.sqrt_le_sqrt (mul_le_mul hℓ hM hP.length_nonneg (mul_nonneg hV.le hd.le))
    _ = Real.sqrt (d^2 * (V/J)) := by congr 1; ring
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd.le]
  have hQ : B ≤ Q := calc
    _ ≤ (d * Real.sqrt (V/J)) / (2*Real.pi*δ) :=
      div_le_div_of_nonneg_right hroot (by positivity)
    _ = _ := by
      change (d * Real.sqrt (V/J)) / (2*Real.pi*(d/U₀)) =
        Real.sqrt (V/J)*U₀/(2*Real.pi)
      field_simp [hd.ne', hU₀.ne', Real.pi_ne_zero]
  exact ⟨T, TT, hT, hTT, hQ, repT, repTT⟩

end
end Nuttall.DeficitI

