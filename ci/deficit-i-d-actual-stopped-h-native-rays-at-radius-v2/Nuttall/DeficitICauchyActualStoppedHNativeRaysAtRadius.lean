import Nuttall.DeficitICauchyActualStoppedHExteriorRaySequence

/-! The literal stopped H on the two native exterior rays uses one
physical Y₂ sequence, unchanged upper level, and exact arclength
shift. All inputs and conclusions are on the same supplied radius. -/
noncomputable section

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.PhysicalVerticalJumpBound Nuttall.DeficitI.PhysicalVerticalOuterBound
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.JumpAlgebra
open scoped Topology ENNReal Matrix

namespace Nuttall.DeficitI

set_option autoImplicit false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem actual_mellin_stoppedH_nativeRays_same_sequence_and_verticalDelta_at_radius
    {ι : Type*} (E : Bool → CauchyLensEndpointAssemblyData)
    (MM : Bool → ι → CauchyAnalyticSource) (RR : D8StoppedArcRefinement MM)
    (circle : Bool → ℝ) (kind : Bool → ι → D8StoppedContinuationDirection)
    (Q : Scales) (F F₁ F₂ Z₁ : Bool → ℂ → ℂ)
    (C : ∀ i : Bool, Chart Q (E i).chart.tip (F i) (F₁ i) (F₂ i)
      (E i).chart.Z (Z₁ i) (sideSign i))
    {q p : ℕ} (hq : 0<q) (hp : 0<p) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ Kmax L M ρ η B G : ℝ} {χ : ℝ→ℝ} {U V W : Set ℂ}
    (hDegree : (q:ℝ)*lam=(p:ℝ)) (c : Fin p → ℂ)
    (hTip : ∀ i, (E i).chart.tip = cauchyD8CircleCenter a (if i then b else -b))
    (hOut : ∀ i, (E i).o = if i then I else -I) (hRadius : ∀ i, (E i).ρ = ρ)
    (hρ : ρ∈Ioc 0 Q.ρmax) (hSmall : 2*Q.c₁≤Q.C₁)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q) (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    PhaseData a b u h R lam ε →
    (2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2))) →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight q d ε)) →
    (∃ RF KF : ℝ, 0<RF ∧ 0≤KF ∧
      ∀ w : ℂ, RF≤‖w‖ → w∉range (physicalMomentPoint a b χ) →
        ‖physicalMellinY₂ q p a b d ε χ c w‖≤KF/‖w‖^(p+1)) →
    let A := fun i => CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E MM RR)
      (d8NativeExteriorRayIndex E MM RR i)
    let e := fun i => d8StoppedContourOrientation circle kind (d8NativeExteriorRayIndex E MM RR i).1
    let Z (i : Bool) (s : ℝ) := physicalMellinTailPoint a b (physicalMellinBankSign i) 0 s
    let H₀ (i : Bool) := physicalMellinY₂HeightPart q p a b d ε χ c
      (physicalMellinOffRayHeights b (physicalMellinBankSign i))
    let Δ (i : Bool) (s : ℝ) :=
      let σ := physicalMellinBankSign i
      physicalVerticalDelta (verticalOuterModel a b σ χ (deriv χ) (weightLog d))
        (verticalOuterModelInv a b σ χ (deriv χ) (weightLog d)) a b u h R lam ε σ d (q:ℝ) s
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    ∃ v : Bool → Bool → CauchyArcL2, ∃ k : ℕ → ℝ, Tendsto k atTop (𝓝[>] (0:ℝ)) ∧
      let r (i j : Bool) (s : ℝ) := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
        (Z i s) (v i j s+H₀ i (Z i s))
      D8ExteriorNativeSequence A e H k
        (fun i j s => d8ExteriorPairRow (r i j (s+ρ))) (fun i s => Δ i (s+ρ)) := by
  intro ε d ell DP hsolve HT HS hDensity hFar A e Z H₀ Δ H
  have hSign (i : Bool) : physicalMellinBankSign i=1 ∨ physicalMellinBankSign i= -1 := by
    cases i <;> simp [physicalMellinBankSign]
  have hd : 0<d := mul_pos (mul_pos (by norm_num) (by exact_mod_cast hq))
    (inv_pos.mpr (mellinW_spec hq hX).1)
  have hRaw (i : Bool) : MemLp (fun s : ℝ =>
      physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (physicalMellinExpWeight q d ε) (physicalMellinBankSign i*(b+s)))
      2 (volume.restrict (Ioi (0:ℝ))) := by
    simpa only [pow_zero,one_mul] using
      actual_mellin_whole_vertical_ray_density_memLp_of_nonneg_radius
        (a:=a) (b:=b) (δ:=δ) (Kmax:=Kmax) (M:=M) (ρ:=ρ) (χ:=χ)
        hq t hX c 0 DP.b_pos.le (hSign i) hρ.1.le HT
  have hEnds : χ (-b)=a ∧ χ b=a := ⟨HS.graph.left_end,HS.graph.right_end⟩
  obtain ⟨v,k,hk,hY⟩ := actual_mellin_Y₂_fourBank_sequence_and_jump_of_height_data
    (q:=q) (a:=a) (b:=b) (d:=d) (ε:=ε) (χ:=χ)
    c DP.b_pos.le HS.graph.graph_cont hEnds hDensity hRaw
  let Y (i j : Bool) (s : ℝ) := v i j s+H₀ i (Z i s)
  let r (i j : Bool) (s : ℝ) := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
    (Z i s) (Y i j s)
  let Hext := physicalMellinExteriorRow q p a b u h R lam d ε χ c ell
  have hOff (i : Bool) := (actual_mellin_offRay_analytic_split_and_limit_of_integrable
    (q:=q) (a:=a) (b:=b) (d:=d) (ε:=ε) (χ:=χ)
    c (hSign i) HS.graph.graph_cont hEnds hDensity).1
  have hZ (i : Bool) : Continuous (Z i) := by
    unfold Z physicalMellinTailPoint cartPoint
    fun_prop
  have hZin (i : Bool) : MapsTo (Z i) (Ioi (0:ℝ)) {w : ℂ | b<physicalMellinBankSign i*w.im} := by
    intro s hs
    have hS : 0<s := hs
    change b<physicalMellinBankSign i*(physicalMellinTailPoint a b (physicalMellinBankSign i) 0 s).im
    rw [physicalMellinTailPoint,cartPoint_im]
    rcases hSign i with hi|hi <;> rw [hi] <;> norm_num <;> linarith only [hS]
  have hYMeas (i j : Bool) : AEStronglyMeasurable (Y i j) (volume.restrict (Ioi (0:ℝ))) := by
    have hC : ContinuousOn (fun s => H₀ i (Z i s)) (Ioi (0:ℝ)) :=
      (hOff i).continuousOn.comp (hZ i).continuousOn (hZin i)
    have hv : AEStronglyMeasurable (fun s : ℝ => v i j s) (volume.restrict (Ioi (0:ℝ))) :=
      (Lp.aestronglyMeasurable (v i j)).mono_measure Measure.restrict_le_self
    exact hv.add (hC.aestronglyMeasurable measurableSet_Ioi)
  have hAE := actual_mellin_exterior_fourBank_sequence_and_jump_of_scalar_traces
    (q:=q) c ell DP hd hρ.1.le HT HS k hk Y hY
  have hBank : ∀ᵐ s ∂volume.restrict (Ioi ρ),
      (∀ i j : Bool, Tendsto (fun n => Hext (physicalMellinTailPoint a b
        (physicalMellinBankSign i) (-physicalMellinBankSign j*k n) s)) atTop (𝓝 (r i j s))) ∧
      (∀ i : Bool, (![ (r i true s).1,(r i true s).2 ] : Fin 2 → ℂ) =
        (![ (r i false s).1,(r i false s).2 ] : Fin 2 → ℂ) ᵥ* (1+Δ i s)) := by
    filter_upwards [hAE,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=ρ))] with s hBoth hs
    refine ⟨hBoth.1,?_⟩
    intro i
    have hδ := physicalMellinExteriorRayJump_sub_one_eq_calibratedVerticalDelta
      (q:=q) (p:=p) (d:=d) (χ:=χ) DP (hρ.1.trans (mem_Ioi.mp hs)) (hSign i) hDegree hsolve
    have hJ : physicalMellinExteriorRayJump q a b u h R lam d ε χ ell (Z i s)=1+Δ i s := by
      change physicalMellinExteriorRayJump q a b u h R lam d ε χ
        (upperVerticalGConstant a u h R lam ε) (Z i s) = 1+Δ i s
      rw [physicalMellinExteriorRayJump_upper_level_eq_calibrated
        (q:=q) (p:=p) DP.u_pos DP.h_pos hDegree,add_comm]
      apply sub_eq_iff_eq_add.mp
      exact hδ
    exact (hBoth.2 i).trans (by rw [hJ] <;> rfl)
  have hLp (i j : Bool) :
      MemLp (fun s => (r i j s).1) 2 (volume.restrict (Ioi ρ)) ∧
        MemLp (fun s => (r i j s).2) 2 (volume.restrict (Ioi ρ)) := by
    have hOne := hY.mono (fun _ hy => hy.1 i j)
    obtain ⟨T,_,_,_,hT₁,hT₂⟩ :=
      actual_mellin_exterior_tail_memLp_of_Y₂_sequence (q:=q) hp DP hDegree
        hd hρ.1.le (hSign i) (hSign j) HT HS c ell hFar k hk (Y i j) (hYMeas i j) hOne
    obtain ⟨hF₁,hF₂⟩ :=
      actual_mellin_exterior_trace_compact_front_memLp_of_offRay_analytic
        (q:=q) (r:=ρ) (T:=T) c ell (hSign i) hρ.1 (v i j)
        DP hd hρ.1.le HT HS (hOff i)
    have hSub : Ioi ρ⊆Icc ρ T∪Ioi T := by
      intro s hs
      exact (le_or_gt s T).elim (fun h => Or.inl ⟨(mem_Ioi.mp hs).le,h⟩) Or.inr
    have hDom : volume.restrict (Ioi ρ) ≤ volume.restrict (Icc ρ T)+volume.restrict (Ioi T) :=
      (Measure.restrict_mono_set _ hSub).trans (Measure.restrict_union_le (Icc ρ T) (Ioi T))
    exact ⟨MemLp.mono_measure hDom (hF₁.add_measure hT₁),MemLp.mono_measure hDom (hF₂.add_measure hT₂)⟩
  have hNative := d8NativeExteriorRay_pullback_same_sequence E MM RR circle kind
    hTip hOut hRadius Hext k r Δ hBank hLp
  exact ⟨v,k,hk,d8ActualStoppedH_nativeRays_sameSequence E MM RR circle kind Q F F₁ F₂ Z₁ C
    χ c ell DP.b_pos hTip hOut hRadius hρ hSmall hPad hWidth hOrder hk hNative⟩

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_mellin_stoppedH_nativeRays_same_sequence_and_verticalDelta_at_radius
