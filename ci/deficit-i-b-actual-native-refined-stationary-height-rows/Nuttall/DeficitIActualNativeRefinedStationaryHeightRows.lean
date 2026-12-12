import Nuttall.DeficitICauchyLensTurnParallelJoin
import Nuttall.DeficitICauchyLensParallelHeight
import Nuttall.DeficitICauchyActualNativeRefinementConstructors
import Nuttall.DeficitIActualPhysicalTurnHeightCritical

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar LensEndpointAngles

/-- The literal parallel parent velocity has nonzero imaginary part,
including its closed starting and stopping parameters. This uses the
actual signed inverse-chart derivative, not strict monotonicity alone. -/
theorem actual_native_parallel_model_velocity_im_ne_zero
    {Q : LensCommonCollar.Scales} {B : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ}
    {σ ρ t : ℝ} (D : LensCommonCollar.Chart Q B F F₁ F₂ Z Z₁ σ)
    (side : Bool) (hρ : 0 < ρ) (hSmall : 2 * Q.c₁ ≤ Q.C₁)
    (ht : 2 * (Q.C₁ * ρ) ≤ t) (hS : t ≤ Q.S) :
    (d8PhysicalLensTurnD Z₁ ρ Q.c₁ Q.C₁ side t).im ≠ 0 := by
  have hC : 0 < Q.C₁ := by linarith only [hSmall, Q.c₁_pos]
  have hm : 0 ≤ Q.c₁ * ρ := (mul_pos Q.c₁_pos hρ).le
  have hmt : Q.c₁ * ρ < t := by
    have h₁ := mul_le_mul_of_nonneg_right hSmall hρ.le
    have h₂ := mul_pos hC hρ
    linarith
  have hNorm : ‖lensHorizontal (Q.c₁ * ρ) side t‖ = t := by
    rw [← lensBeta_polar_eq_horizontal (Q.c₁ * ρ) t side hm hmt]
    exact lensPoint_norm t side _ (hm.trans_lt hmt).le
  have hMem : lensHorizontal (Q.c₁ * ρ) side t ∈ closedBall (0 : ℂ) Q.S := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hNorm] using hS
  have hV := D.vertical hMem
  have hNZ : (Z₁ (lensHorizontal (Q.c₁ * ρ) side t)).im ≠ 0 := by
    intro h
    rw [h, mul_zero] at hV
    exact (not_le_of_gt Q.my_pos) hV
  have hRad : 0 < t^2 - (Q.c₁ * ρ)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hmt) (show 0 < t + Q.c₁ * ρ by linarith)]
  rw [(d8LensTurn_parallel_physicalJet_of_ge Z Z₁ (fun _ => 0) side hρ Q.c₁_pos hC hSmall ht).2.1]
  simp only [lensHorizontalD, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_add]
  exact mul_ne_zero hNZ (div_ne_zero (neg_ne_zero.mpr (hm.trans_lt hmt).ne')
    (Real.sqrt_pos.mpr hRad).ne')


/-- Exact transfer from a D child of an arclength-parametrized
parent to its original radial/height variable, including stationary
vertical projection. The cell does not change. -/
theorem actual_native_arclength_child_jet_transfer
    {A : CauchyAnalyticSource} {γ v w : ℝ → ℂ}
    {lo a b hi m M V κ offset length : ℝ}
    (D : CauchyRegularCurveData γ v w lo a b hi m M V)
    (C : CauchyNativeParentArcCell A (cauchyCurveArclengthParam γ v a lo hi)
      (cauchyCurveArclengthTangent v a lo hi) (cauchyCurveArclength v a b)
      offset κ length) {s : ℝ} (hs : s ∈ A.support) :
    let t := cauchyCurveArclengthInv v a lo hi (offset+s)
    (t ∈ Icc a b ∧ A.point s = γ t ∧ (A.tangent s).im = 0) ↔ (v t).im = 0 := by
  intro t
  have ht : t ∈ Icc a b := D.inverse_mem (C.parentParameter_mem s hs)
  have hp : A.point s = γ t := C.point hs
  have hV : A.tangent s = (‖v t‖⁻¹ : ℝ) • v t := C.tangent hs
  have hNZ : ‖v t‖⁻¹ ≠ 0 := inv_ne_zero (D.speed_pos.trans_le (D.speed_lower t ht)).ne'
  have hIm : (A.tangent s).im = ‖v t‖⁻¹ * (v t).im := by
    rw [hV]
    change Complex.imCLM ((‖v t‖⁻¹ : ℝ) • v t) = ‖v t‖⁻¹ • Complex.imCLM (v t)
    exact map_smul Complex.imCLM _ _
  constructor
  · intro h
    exact (mul_eq_zero.mp (hIm.symm.trans h.2.2)).resolve_left hNZ
  · intro h
    exact ⟨ht,hp,hIm.trans (by rw [h,mul_zero])⟩

/-- The native parallel children have no stationary height even on
their closed arclength support. -/
theorem actual_native_parallel_child_nonstationary
    {A : CauchyAnalyticSource} {Q : LensCommonCollar.Scales} {B : ℂ} {F F₁ F₂ : ℂ → ℂ}
    {dlo dhi σ ρ stop : ℝ}
    (D : PhysicalEndpointInverseCertificate B F Q.R Q.S dlo dhi Q.K)
    (CD : LensCommonCollar.Chart Q B (fun z => F (z-B)) F₁ F₂ D.Z D.Z₁ σ)
    (side : Bool) (hρ : 0 < ρ) (hSmall : 2 * Q.c₁ ≤ Q.C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi)
    (hStop : 2 * (Q.C₁ * ρ) ≤ stop) (hS : stop < Q.S)
    (W : CauchyPhysicalNativeArcRefinement A)
    (hLiteral : W.StoppedRadialLiteral D side true ρ Q.c₁ Q.C₁ stop)
    (i : Fin W.cells.count) {s : ℝ} (hs : s ∈ (W.cells.source i).support) :
    ((W.cells.source i).tangent s).im ≠ 0 := by
  have hC : 0 < Q.C₁ := by linarith only [hSmall,Q.c₁_pos]
  let RP := D.regular_lensParallel side hρ Q.c₁_pos hC hSmall hdlo hdhi hStop hS
  let v := d8PhysicalLensTurnD D.Z₁ ρ Q.c₁ Q.C₁ side
  let t := cauchyCurveArclengthInv v (2*(Q.C₁*ρ)) (Q.C₁*ρ/2) Q.S (W.start i+s)
  have hcell := CauchyPhysicalNativeArcRefinement.LiteralParent.cell
    (show W.LiteralParent _ _ _ _ from hLiteral) i
  have ht : t ∈ Icc (2*(Q.C₁*ρ)) stop := RP.inverse_mem (hcell.parentParameter_mem s hs)
  have htV := actual_native_parallel_model_velocity_im_ne_zero CD side hρ hSmall ht.1
    (ht.2.trans hS.le)
  intro hstat
  exact htV ((actual_native_arclength_child_jet_transfer RP hcell hs).mp
    ⟨ht,hcell.point hs,hstat⟩)


/-- The finite actual radial stationary heights contain the stationary
heights of every refined child of the same literal turn. -/
theorem actual_native_turn_child_stationary_levels
    {A : CauchyAnalyticSource} {Q : LensCommonCollar.Scales} {B : ℂ} {F F₁ F₂ : ℂ → ℂ}
    {dlo dhi σ ρ : ℝ}
    (D : PhysicalEndpointInverseCertificate B F Q.R Q.S dlo dhi Q.K)
    (CD : LensCommonCollar.Chart Q B (fun z => F (z-B)) F₁ F₂ D.Z D.Z₁ σ)
    (side : Bool) (hρ : 0 < ρ) (hSmall : 2 * Q.c₁ ≤ Q.C₁)
    (hdlo : 0 < dlo) (hdhi : 0 < dhi) (hCap : 2 * (Q.C₁ * ρ) < Q.S)
    (W : CauchyPhysicalNativeArcRefinement A)
    (hLiteral : W.StoppedRadialLiteral D side false ρ Q.c₁ Q.C₁ (2*(Q.C₁*ρ))) :
    let γ := fun t : ℝ => D.Z (lensTransition ρ Q.c₁ Q.C₁ side t)
    let y := fun t : ℝ => (γ t).im
    let S := y '' (Icc (Q.C₁*ρ) (2*(Q.C₁*ρ)) ∩ (deriv y) ⁻¹' ({0} : Set ℝ))
    S.Finite ∧ ∀ (i : Fin W.cells.count) s, s ∈ (W.cells.source i).support →
      ((W.cells.source i).tangent s).im = 0 → ((W.cells.source i).point s).im ∈ S := by
  intro γ y S
  have hC : 0 < Q.C₁ := by linarith only [hSmall,Q.c₁_pos]
  let RT := D.regular_lensTurn side hρ Q.c₁_pos hC hSmall hdlo hdhi hCap
  constructor
  · exact (actual_physical_turn_finite_height_critical CD side hρ hSmall hCap).image y
  · intro i s hs hstat
    let v := d8PhysicalLensTurnD D.Z₁ ρ Q.c₁ Q.C₁ side
    let t := cauchyCurveArclengthInv v (Q.C₁*ρ) (Q.C₁*ρ/2) Q.S (W.start i+s)
    have hcell := CauchyPhysicalNativeArcRefinement.LiteralParent.cell
      (show W.LiteralParent _ _ _ _ from hLiteral) i
    have ht : t ∈ Icc (Q.C₁*ρ) (2*(Q.C₁*ρ)) := RT.inverse_mem (hcell.parentParameter_mem s hs)
    have hp : (W.cells.source i).point s = γ t := hcell.point hs
    have hv := (actual_native_arclength_child_jet_transfer RT hcell hs).mp ⟨ht,hp,hstat⟩
    have hy' : HasDerivAt y (v t).im t := by
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (RT.curve_deriv t (RT.compact_subset ht))
      simpa only [y,γ,v,Function.comp_def,Complex.imCLM_apply] using h
    exact ⟨t, ⟨ht, hy'.deriv.trans hv⟩, (congrArg Complex.im hp).symm⟩

/-- The actual height-parametrized central/splice parent has Im velocity
one before normalizing. This transfer is for the same unpadded cell and
uses the literal arclength chart (not just equality of carriers). -/
theorem actual_native_height_graph_child_nonstationary
    {A : CauchyAnalyticSource} {x : ℝ → ℝ} {w : ℝ → ℂ}
    {lo a b hi m M V κ offset length : ℝ}
    (D : CauchyRegularCurveData (LensHorizontalOverlap.graphPoint x)
      (fun t => ((deriv x t : ℝ) : ℂ)+Complex.I) w lo a b hi m M V)
    (C : CauchyNativeParentArcCell A
      (cauchyCurveArclengthParam (LensHorizontalOverlap.graphPoint x)
        (fun t => ((deriv x t : ℝ) : ℂ)+Complex.I) a lo hi)
      (cauchyCurveArclengthTangent (fun t => ((deriv x t : ℝ) : ℂ)+Complex.I) a lo hi)
      (cauchyCurveArclength (fun t => ((deriv x t : ℝ) : ℂ)+Complex.I) a b)
      offset κ length) {s : ℝ} (hs : s ∈ A.support) :
    (A.tangent s).im ≠ 0 := by
  let v := fun t => ((deriv x t : ℝ) : ℂ)+Complex.I
  let t := cauchyCurveArclengthInv v a lo hi (offset+s)
  have ht : t ∈ Icc a b := D.inverse_mem (C.parentParameter_mem s hs)
  have hp : A.point s = LensHorizontalOverlap.graphPoint x t := C.point hs
  intro h
  have hV : (v t).im = 0 := (actual_native_arclength_child_jet_transfer D C hs).mp ⟨ht,hp,h⟩
  exact one_ne_zero (by simpa only [v,Complex.add_im,Complex.ofReal_im,Complex.I_im,zero_add] using hV : (1 : ℝ) = 0)

end Nuttall.DeficitI
