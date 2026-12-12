import Nuttall.DeficitICauchyActualStoppedHCircle
import Nuttall.DeficitICauchyLensEndpointOffContour
import Nuttall.DeficitID8RowNorm
import Nuttall.DeficitIAiryActualCircleDelta

/-! Same literal stopped H on the actual native circle normals.
The finite-cell C limit is used only after D's ambient germ
identity; the common positive sequence comes from the rays. -/

noncomputable section

namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open LensCommonCollar LensHorizontalOverlap LensPhysicalOrientation LensEndpointAngles
open CurvedRoot LowerEndpointGraph OuterReflection Airy Airy.Saddle
open scoped Topology Matrix Matrix.Norms.Operator

set_option autoImplicit false

set_option maxHeartbeats 2300000 in
theorem d8ActualStoppedH_circle_sameSequence_of_local_normal
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales)
    (F F₁ F₂ Z₁ : Bool → ℂ → ℂ) (n p : ℕ)
    (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (tip : Bool) (circle : Bool → ℝ)
    (C : Chart Q (E tip).chart.tip (F tip) (F₁ tip) (F₂ tip) (E tip).chart.Z
      (Z₁ tip) (sideSign tip))
    (hρ₀ : 0 < ρ) (hρ : ∀ i, (E i).ρ=ρ) (hρR : ρ < Q.R)
    (hWidth : ρ < d8AxisFixedWidth Q)
    (hLower : (E false).chart.tip.im ≤ ((E false).chart.Z (-(Q.t₀:ℂ))).im)
    (hUpper : ((E true).chart.Z (-(Q.t₀:ℂ))).im ≤ (E true).chart.tip.im)
    (hOrder : d8ActualStoppedLensSeam E Q false ≤ d8ActualStoppedLensSeam E Q true)
    (hSeparate : 2*ρ < ‖(E tip).chart.tip-(E (!tip)).chart.tip‖)
    (hUC : Q.U < Q.C₁) (hCutρ : Q.C₁*ρ ≤ Q.S)
    (κ : ℕ → ℝ) (hκ : Tendsto κ atTop (𝓝[>] (0:ℝ))) :
    let φ := fun w : ℂ => phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
    let PU := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) (F true) φ
    let P := if tip then PU else lowerParametrixReflection PU
    let S := fun z : ℂ => physicalMellinLensRow (endpointCircleLensRegion tip (F tip z))
      n p a b u h R lam d ε χ c ell z
    let N := fun z : ℂ => (actualD7OuterUnit a b d χ (deriv χ) z : Mat)
    let Hloc := fun z : ℂ => if ‖z-(E tip).chart.tip‖<ρ then S z ᵥ* (P z)⁻¹ else S z ᵥ* (N z)⁻¹
    let bank (τ : ℝ) (z : ℂ) := if circle tip*τ=1 then S z ᵥ* (P z)⁻¹ else S z ᵥ* (N z)⁻¹
    let Δ := actualD7CircleDelta (n:ℝ) ρ a b d χ (F true) φ (!tip) (decide (circle tip=1))
    let Hstop := d8ActualStoppedH E Q F n p a b u h R lam d ε ρ χ c ell
    (∀ i : Fin 24, ∀ᵐ s ∂volume.restrict ((E tip).support (.inl i)),
      (∀ τ : ℝ, τ=1 ∨ τ= -1 →
        Tendsto (fun r : ℝ => Hloc ((E tip).point (.inl i) s+
          ((((circle tip*τ)*r:ℝ):ℂ)*Complex.I)*(E tip).velocity (.inl i) s))
          (𝓝[>] (0:ℝ)) (𝓝 (bank τ ((E tip).point (.inl i) s)))) ∧
      bank 1 ((E tip).point (.inl i) s)=bank (-1) ((E tip).point (.inl i) s) ᵥ*
        (Δ ((E tip).point (.inl i) s)+1)) →
    ∀ i : Fin 24,
      let A := (E tip).analyticSource (.inl i)
      let B (τ : ℝ) (s : ℝ) : D8Row := WithLp.toLp 2 (bank τ (A.point s))
      (∀ τ : ℝ, τ=1 ∨ τ= -1 → ∀ k : Fin 2, ∀ᵐ s ∂volume.restrict A.support,
        Tendsto (fun j => (Hstop (A.point s+((((circle tip*τ)*κ j:ℝ):ℂ)*Complex.I)*
          A.tangent s)).ofLp k) atTop (𝓝 ((B τ s).ofLp k))) ∧
      (∀ᵐ s ∂volume.restrict A.support,
        B 1 s=d8RowMul (B (-1) s) (1+Δ (A.point s))) := by
  intro φ PU P S N Hloc bank Δ Hstop hLocal i A B
  have hAsp : A.support=(E tip).support (.inl i) := (E tip).analyticSource_support (.inl i)
  have hLoc := hLocal i
  have hInv (z : ℂ) : (N z)⁻¹=physicalMellinOuterModelInv a b d χ z := by
    have hU : (N z)⁻¹=(↑(actualD7OuterUnit a b d χ (deriv χ) z)⁻¹ : Mat) := by
      apply Matrix.inv_eq_left_inv
      exact (actualD7OuterUnit a b d χ (deriv χ) z).inv_val
    exact hU.trans (actualD7OuterUnit_value a b d χ (deriv χ) z).2
  constructor
  · intro τ hτ k
    rw [hAsp]
    filter_upwards [hLoc,ae_restrict_mem (μ:=volume)
      (show MeasurableSet ((E tip).support (.inl i)) from measurableSet_Icc)] with s hs hSupp
    let v := (E tip).point (.inl i) s
    have hP : A.point s=v := (E tip).analyticSource_point (.inl i) hSupp
    have hV : A.tangent s=(E tip).velocity (.inl i) s := (E tip).analyticSource_tangent (.inl i) hSupp
    have hCircle : ‖v-(E tip).chart.tip‖=ρ := by
      change ‖cauchyLensCircleCellPatch (E tip).chart.tip (E tip).o (E tip).ρ
        (E tip).α (E tip).β i s-(E tip).chart.tip‖=ρ
      rw [cauchyLensCircleCellPatch_angular]
      simpa only [hρ] using
        (cauchyCirclePoint_norm_sub_center (E tip).o_unit (E tip).ρ_pos.le (E tip).chart.tip
          (cauchyLensCircleCut (E tip).α (E tip).β i.val+s/(E tip).ρ))
    have hSame : Hstop =ᶠ[𝓝 v] fun z => WithLp.toLp 2 (Hloc z) := by
      have hg := d8ActualStoppedH_eventually_eq_localCircle E Q F F₁ F₂ Z₁
        n p a b u h R lam d ε ρ χ c ell tip C hρ₀ hρ hρR hWidth hLower hUpper hOrder
        hSeparate hUC hCutρ hCircle
      filter_upwards [hg] with z hz
      simpa only [Hloc,hInv] using hz
    let probe (t : ℝ) := v+((((circle tip*τ)*t:ℝ):ℂ)*Complex.I)*(E tip).velocity (.inl i) s
    have hC : Continuous probe := by dsimp only [probe]; fun_prop
    have hz₀ : probe 0=v := by simp [probe]
    have hCp : Tendsto probe (𝓝 (0:ℝ)) (𝓝 (probe 0)) := hC.continuousAt.tendsto
    have hTp : Tendsto probe (𝓝[>] (0:ℝ)) (𝓝 v) := by
      simpa only [hz₀] using hCp.mono_left nhdsWithin_le_nhds
    have hEq : (fun t => (Hstop (probe t)).ofLp k) =ᶠ[𝓝[>] (0:ℝ)]
        fun t => Hloc (probe t) k :=
      (hTp.eventually hSame).mono (fun _ hz => congrArg (fun g : D8Row => g.ofLp k) hz)
    have heval : Continuous (fun row : Fin 2 → ℂ => row k) := continuous_apply k
    have hT : Tendsto (fun t => Hloc (probe t) k) (𝓝[>] (0:ℝ)) (𝓝 (bank τ v k)) :=
      heval.continuousAt.tendsto.comp (hs.1 τ hτ)
    have hK := (Tendsto.congr' hEq.symm hT).comp hκ
    simpa only [B,hP,hV,WithLp.ofLp_toLp,probe,Function.comp_def] using hK
  · rw [hAsp]
    filter_upwards [hLoc,ae_restrict_mem (μ:=volume)
      (show MeasurableSet ((E tip).support (.inl i)) from measurableSet_Icc)] with s hs hSupp
    have hP : A.point s=(E tip).point (.inl i) s :=
      (E tip).analyticSource_point (.inl i) hSupp
    have hJ := congrArg (WithLp.toLp 2) hs.2
    simpa only [B,d8RowMul,WithLp.ofLp_toLp,hP,add_comm] using hJ

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.d8ActualStoppedH_circle_sameSequence_of_local_normal
