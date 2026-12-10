import Nuttall.DeficitICauchyLensCollarParallelSeparated
import Nuttall.DeficitICauchySeparatedTraceLimits

/-!
The whole straight collar and the whole parallel lens arc form a
uniform Hilbert--Schmidt block in either order. The paper's radial
inverse-square integral is used via an equivalent majorant in the
physical arclength coordinate, not by summing short-cell bounds.
-/

namespace Nuttall.DeficitI
open Complex Set Metric MeasureTheory Filter
open Nuttall.DeficitI.LensEndpointAngles

noncomputable section

private theorem d8Arclength_shift_inv_sq_integral {b M : ℝ} (hb : 0 < b) (hM : 0 ≤ M) :
    IntegrableOn (fun t => ((b+t)^2)⁻¹) (Icc 0 M) volume ∧
      (∫ t in Icc 0 M, ((b+t)^2)⁻¹) ≤ b⁻¹ := by
  let g (t : ℝ) := ((b+t)^2)⁻¹
  let f (t : ℝ) := -((b+t)⁻¹)
  have hp (t : ℝ) (ht : t ∈ Icc 0 M) : 0 < b+t := by linarith only [hb, ht.1]
  have hg : ContinuousOn g (Icc 0 M) :=
    ((continuous_const.add continuous_id).pow 2).continuousOn.inv₀
      (fun t ht => pow_ne_zero 2 (hp t ht).ne')
  have hgi : IntervalIntegrable g volume 0 M := hg.intervalIntegrable_of_Icc hM
  have hD (t : ℝ) (ht : t ∈ uIcc 0 M) : HasDerivAt f (g t) t := by
    rw [uIcc_of_le hM] at ht
    have H := (((hasDerivAt_id' t).const_add b).inv (hp t ht).ne').neg
    have hFun : (-(fun x : ℝ => b+x)⁻¹) = f := by rfl
    rw [hFun] at H
    simpa only [g, neg_div, neg_neg, one_div] using H
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hgi
  have hI : (∫ t in Icc 0 M, g t) = f M - f 0 := by
    rw [intervalIntegral.integral_of_le hM] at H
    rwa [setIntegral_congr_set Ioc_ae_eq_Icc] at H
  refine ⟨hg.integrableOn_compact isCompact_Icc, ?_⟩
  rw [hI]
  have h : 0 ≤ (b+M)⁻¹ := inv_nonneg.mpr (add_nonneg hb.le hM)
  simp only [f, add_zero]
  linarith only [h]

/-- Quantitative square energy with an increasing gap in the source
arclength. The cap L≤b cancels the inverse length from the tail.
This only applies to separated pieces. -/
theorem d8Separated_arclength_envelope_energy
    {γ η v w : ℝ → ℂ} {L M b H : ℝ} {σ : ℂ}
    (A : CauchyFiniteArcData γ v L) (B : CauchyFiniteArcData η w M)
    (hb : 0 < b) (hH : 0 < H) (hL : L ≤ b) (hσ : ‖σ‖ = 1)
    (hgap : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 M, b+t ≤ H*‖η t-γ s‖) :
    CauchySquareKernelEnergy volume volume
      (cauchySeparatedKernel (Icc 0 L) (Icc 0 M) γ η w σ)
      ((2*Real.pi)⁻¹ * H) := by
  let K := cauchySeparatedKernel (Icc 0 L) (Icc 0 M) γ η w σ
  let c := (2*Real.pi)⁻¹ * H
  let X : ℝ → ℝ := (Icc 0 L).indicator (fun _ => 1)
  let Y : ℝ → ℝ := (Icc 0 M).indicator (fun t => ((b+t)^2)⁻¹)
  let Q (z : ℝ × ℝ) := c^2 * (X z.1 * Y z.2)
  have hc : 0 ≤ c := by unfold c; positivity
  have hK : Measurable K := by
    simpa only [K, cauchySeparatedShiftKernel_zero] using
      cauchySeparatedShiftKernel_measurable measurableSet_Icc measurableSet_Icc
        A.continuousOn B.continuousOn B.tangent_continuous
        (measurable_const (a := (0 : ℂ))) σ 0
  have hXi : Integrable X volume :=
    (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hX : (∫ t, X t) = L := by
    change (∫ t, (Icc 0 L).indicator (fun _ => (1 : ℝ)) t) = L
    rw [integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le A.length_nonneg, sub_zero, smul_eq_mul, mul_one]
  obtain ⟨hYi, hY⟩ := d8Arclength_shift_inv_sq_integral hb B.length_nonneg
  have hYi' : Integrable Y volume := (integrable_indicator_iff measurableSet_Icc).2 hYi
  have hQ : Integrable Q ((volume : Measure ℝ).prod volume) :=
    (hXi.mul_prod hYi').const_mul _
  have hPt (z : ℝ × ℝ) : ‖K z‖^2 ≤ Q z := by
    rcases z with ⟨s,t⟩
    by_cases hz : (s,t) ∈ Icc 0 L ×ˢ Icc 0 M
    · have ht : 0 < b+t := by linarith only [hb, hz.2.1]
      have hlow : (b+t)/H ≤ ‖η t-γ s‖ :=
        (div_le_iff₀ hH).2 (by simpa only [mul_comm] using hgap s hz.1 t hz.2)
      have hi := inv_anti₀ (div_pos ht hH) hlow
      rw [inv_div] at hi
      have hnorm : ‖K (s,t)‖ = (2*Real.pi)⁻¹ * ‖η t-γ s‖⁻¹ := by
        change ‖cauchySeparatedKernel (Icc 0 L) (Icc 0 M) γ η w σ (s,t)‖ = _
        rw [cauchySeparatedKernel, indicator_of_mem hz, norm_mul, norm_div,
          B.tangent_unit t hz.2, one_div, cauchyArcCauchyScale, norm_div, hσ,
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity : 0 < 2*Real.pi), one_div]
      have hle : ‖K (s,t)‖ ≤ c/(b+t) := by
        rw [hnorm]
        change (2*Real.pi)⁻¹ * ‖η t-γ s‖⁻¹ ≤ ((2*Real.pi)⁻¹*H)/(b+t)
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hi (by positivity)
      change ‖K (s,t)‖^2 ≤ c^2 * ((Icc 0 L).indicator (fun _ => (1 : ℝ)) s *
        (Icc 0 M).indicator (fun t => ((b+t)^2)⁻¹) t)
      rw [indicator_of_mem hz.1, indicator_of_mem hz.2, one_mul,
        ← div_eq_mul_inv, ← div_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    · have hx : s ∉ Icc 0 L ∨ t ∉ Icc 0 M := by
        by_contra! H'
        exact hz ⟨H'.1, H'.2⟩
      have hzero : K (s,t) = 0 := indicator_of_notMem hz _
      rw [hzero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      change 0 ≤ c^2*(X s * Y t)
      rcases hx with hs | ht
      · have hXs : X s = 0 := indicator_of_notMem hs _
        rw [hXs, zero_mul, mul_zero]
      · have hYt : Y t = 0 := indicator_of_notMem ht _
        rw [hYt, mul_zero, mul_zero]
  have hi : Integrable (fun z => ‖K z‖^2) ((volume : Measure ℝ).prod volume) :=
    hQ.mono' (hK.norm.pow_const _).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hPt z)
  have hw : (∫ t, Y t) ≤ b⁻¹ := by
    change (∫ t, (Icc 0 M).indicator (fun t => ((b+t)^2)⁻¹) t) ≤ b⁻¹
    rw [integral_indicator measurableSet_Icc]
    exact hY
  have hQint : (∫ z, Q z ∂((volume : Measure ℝ).prod volume)) ≤ c^2 := by
    change (∫ z, c^2*(X z.1 * Y z.2) ∂((volume : Measure ℝ).prod volume)) ≤ c^2
    rw [integral_const_mul, integral_prod_mul, hX]
    refine (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hw A.length_nonneg).trans ?_) (sq_nonneg _)).trans_eq (mul_one _)
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hb).2 (by simpa only [one_mul] using hL)
  exact ⟨hK, hi, hc, (integral_mono hi hQ hPt).trans hQint⟩

/-- Use the already proved h=0 row identification, not a new
orientation or a new zero-extension convention. -/
private theorem d8Separated_arclength_energy_physical_operator
    {S R : Set ℝ} (hR : MeasurableSet R) {γ η w : ℝ → ℂ} {σ : ℂ} {B : ℝ}
    (D : CauchySquareKernelEnergy volume volume (cauchySeparatedKernel S R γ η w σ) B) :
    ∃ T : CauchyArcOp, ‖T‖ ≤ B ∧ CauchyEndpointBlockRep S R γ η w σ T := by
  obtain ⟨T, hT, hrep⟩ := D.operator
  refine ⟨T, hT, fun f => (hrep f).2.trans (ae_of_all _ fun s => ?_)⟩
  simpa only [cauchySeparatedShiftKernel_zero, cauchySeparatedShiftPhysical_zero] using
    cauchySeparatedShiftKernel_integral_apply hR γ η (fun _ => 0) w σ 0 f s

/-- The radial separation becomes an increasing lower bound with
slope 1/V in the exact parallel arclength, via the checked radial
index. Both sides remain the actual finite arclength parameters. -/
theorem CauchyLensEndpointCollar.parallel_arclength_increasing_gap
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
    let V := d8LensTurnSpeedCap dlo
    let ψ := fun u => D.Z (lensTransition ρ c₁ C₁ side u)
    let w := d8PhysicalLensTurnD D.Z₁ ρ c₁ C₁ side
    V*d+t ≤ (((10/9 : ℝ)*dhi)*V) *
      ‖cauchyCurveArclengthParam ψ w (2*d) (d/2) S t - A.point s‖ := by
  intro d V ψ w
  let i := A.curveIndex s
  let j := cauchyCurveArclengthInv w (2*d) (d/2) S t
  let p := cauchyAiryLensDirection A.side * (i : ℂ)
  let q := lensTransition ρ c₁ C₁ side j
  let Uf := (10/9 : ℝ)*dhi
  have hV : 0 < V := by unfold V d8LensTurnSpeedCap; positivity
  have hUf : 0 < Uf := by unfold Uf; positivity
  have P := D.regular_lensParallel side hρ hc hC hsmall hdlo hdhi hE hES
  have hi : i ∈ Icc A.start A.stop := A.curveIndex_mem hs
  have hj : j ∈ Icc (2*d) E := P.inverse_mem ht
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
  have ht' : t ≤ V*(j-2*d) := (P.inverse_length_budgets ht).1
  have hG := D.model_radius_gap hdhi hpD hqD
  rw [hp, hq] at hG
  have hR : j-i ≤ ‖D.Z q - D.Z p‖ * Uf := (div_le_iff₀ hUf).1 hG
  calc
    _ ≤ V*d + V*(j-2*d) := add_le_add le_rfl ht'
    _ = V*(j-d) := by ring
    _ ≤ V*(j-i) := mul_le_mul_of_nonneg_left (sub_le_sub_left hid j) hV.le
    _ ≤ V*(‖D.Z q - D.Z p‖*Uf) := mul_le_mul_of_nonneg_left hR hV.le
    _ = _ := by
      rw [hA]
      change V*(‖D.Z q - D.Z p‖*Uf) = (Uf*V)*‖D.Z q - D.Z p‖
      ring

/-- The two whole finite-arc Cauchy operators, with exact a.e.
physical rows and unit source orientation signs chosen separately.
The Hilbert--Schmidt norm cap does not grow with the number of cells
or with the length of the parallel arc in model units. -/
theorem CauchyLensEndpointCollar.parallel_wholeArc_separatedOperators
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
    let η := cauchyCurveArclengthParam ψ w (2*d) (d/2) S
    let u := cauchyCurveArclengthTangent w (2*d) (d/2) S
    let B := (((10/9 : ℝ)*dhi)*d8LensTurnSpeedCap dlo)/(2*Real.pi)
    CauchySquareKernelEnergy volume volume
      (cauchySeparatedKernel (Icc 0 A.len) (Icc 0 L) A.point η u σ) B ∧
    CauchySquareKernelEnergy volume volume
      (cauchySeparatedKernel (Icc 0 L) (Icc 0 A.len) η A.point A.velocity τ) B ∧
    ∃ T U : CauchyArcOp, ‖T‖ ≤ B ∧ ‖U‖ ≤ B ∧
        CauchyEndpointBlockRep (Icc 0 A.len) (Icc 0 L) A.point η u σ T ∧
        CauchyEndpointBlockRep (Icc 0 L) (Icc 0 A.len) η A.point A.velocity τ U := by
  intro d ψ w L η u B
  let V := d8LensTurnSpeedCap dlo
  let Uf := (10/9 : ℝ)*dhi
  have hd : 0 < d := mul_pos hC hρ
  have hV : 0 < V := by unfold V d8LensTurnSpeedCap; positivity
  have hUf : 0 < Uf := by unfold Uf; positivity
  have hS : 0 < S := (by positivity : 0 < 2 * d).trans (hE.trans_lt hES)
  have P := D.regular_lensParallel side hρ hc hC hsmall hdlo hdhi hE hES
  have hA := A.finiteData
  have hP : CauchyFiniteArcData η u L := P.arclengthParam.toFiniteArcData
  have hgap (s : ℝ) (hs : s ∈ Icc 0 A.len) (t : ℝ) (ht : t ∈ Icc 0 L) :
      V*d+t ≤ (Uf*V)*‖η t-A.point s‖ :=
    A.parallel_arclength_increasing_gap D side hZ hstop hρ hc hC hsmall hdlo hdhi hE hES hs ht
  have H := d8Separated_arclength_envelope_energy hA hP (mul_pos hV hd) (mul_pos hUf hV)
    (A.len_le_turnSpeed_radius D hZ hstop hdlo hS) hσ hgap
  have hswap : Measurable (cauchySeparatedKernel (Icc 0 L) (Icc 0 A.len) η A.point A.velocity τ) := by
    simpa only [cauchySeparatedShiftKernel_zero] using
      cauchySeparatedShiftKernel_measurable measurableSet_Icc measurableSet_Icc
        hP.continuousOn hA.continuousOn hA.tangent_continuous
        (measurable_const (a := (0 : ℂ))) τ 0
  have hB : (2*Real.pi)⁻¹ * (Uf*V) = B := by
    change (2*Real.pi)⁻¹ * (Uf*V) = (Uf*V)/(2*Real.pi)
    rw [div_eq_inv_mul]
  rw [hB] at H
  have H' := cauchySeparatedTrace_energy_swap hσ hτ hA.tangent_unit hP.tangent_unit hswap H
  obtain ⟨T, hT, repT⟩ := d8Separated_arclength_energy_physical_operator measurableSet_Icc H
  obtain ⟨U, hU, repU⟩ := d8Separated_arclength_energy_physical_operator measurableSet_Icc H'
  exact ⟨H, H', T, U, hT, hU, repT, repU⟩

end
end Nuttall.DeficitI
