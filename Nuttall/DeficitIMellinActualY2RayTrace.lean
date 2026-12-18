import Nuttall.DeficitIMellinActualOffRayAnalytic
import Nuttall.DeficitIMellinActualRayDiagonalTrace
import Nuttall.DeficitIMellinActualRayDensityL2

/-! Glue the actual normalized same-ray Cauchy term and the
regular middle/opposite term. Only an a.e. limit along a canonical
positive normal sequence is claimed. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.OuterLog
open scoped Topology ENNReal

noncomputable section

set_option autoImplicit false

/-- The complementary strict height half-line is precisely the
normalized same-ray integral used by the padded diagonal. The
existing upward orientation conversion handles both signs. -/
theorem physicalMellinSameRayCauchy_eq_complHeightPart
    {q p : ℕ} {a b d ε σ τ : ℝ} {χ : ℝ→ℝ}
    (hb : 0≤b) (hσ : σ=1 ∨ σ= -1) (c : Fin p → ℂ) (h s : ℝ) :
    physicalMellinSameRayCauchy q p a b d ε σ τ c h s =
      physicalMellinY₂HeightPart q p a b d ε χ c (physicalMellinOffRayHeights b σ)ᶜ
        (physicalMellinTailPoint a b σ (-τ*h) s) := by
  let w := physicalMellinTailPoint a b σ (-τ*h) s
  let V (y : ℝ) := (a:ℂ)+(y:ℂ)*Complex.I
  let F (z : ℂ) := (kernelPolynomial c).eval z*physicalMellinExpWeight q d ε z
  let S := physicalMellinOffRayHeights b σ
  let Z := physicalMellinTailPoint a b σ 0
  let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c) (physicalMellinExpWeight q d ε)
  let γ := physicalMomentPoint a b χ
  let A := cauchyArcCauchyScale 1
  have hV (y : ℝ) : V y = cartPoint a y := by unfold V cartPoint; ring
  have hS : MeasurableSet S := by
    change MeasurableSet {y : ℝ | σ*y≤b}
    exact measurableSet_le (measurable_const.mul measurable_id) measurable_const
  have hNorm : physicalMellinSameRayCauchy q p a b d ε σ τ c h s =
      A*cauchySourceTransform cauchyRayMeasure Z (fun r => Complex.I*F (Z r)) w := by
    unfold physicalMellinSameRayCauchy cauchySourceTransform cauchyRayMeasure
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro r
    change A*(Complex.I/(Z r-w))*F (Z r) = A*(Complex.I*F (Z r)/(Z r-w))
    simp only [div_eq_mul_inv]
    ring
  have hHeight :
      (∫ y in Sᶜ, g y/(γ y-w)) =
        ∫ y in Sᶜ, Complex.I*F (V y)/(V y-w) := by
    apply setIntegral_congr_fun hS.compl
    intro y hy
    have hyS : ¬ (σ*y≤b) := hy
    have hyOut : y∉Ioo (-b) b := by
      intro hY
      apply hyS
      rcases hσ with hσ|hσ <;> rw [hσ] <;> linarith only [hY.1,hY.2]
    change g y/(γ y-w)=Complex.I*F (V y)/(V y-w)
    rw [hV]
    simp only [γ,g,F,physicalMomentPoint,physicalMomentDensity,physicalMomentTangent,hyOut,if_false]
    ring
  have hUp : cauchySeparatedLine (V b) Complex.I = physicalMellinTailPoint a b 1 0 := by
    funext r
    unfold V cauchySeparatedLine physicalMellinTailPoint cartPoint
    push_cast
    ring
  have hDown : cauchySeparatedLine (V (-b)) (-Complex.I) = physicalMellinTailPoint a b (-1) 0 := by
    funext r
    unfold V cauchySeparatedLine physicalMellinTailPoint cartPoint
    push_cast
    ring
  have hPair := cauchySourceTransform_upwardVerticalRay_pair a b F w
  rw [hNorm]
  change A*cauchySourceTransform cauchyRayMeasure Z (fun r => Complex.I*F (Z r)) w =
    A*(∫ y in Sᶜ, g y/(γ y-w))
  rw [hHeight]
  congr 1
  rcases hσ with hσ|hσ
  · have hSC : Sᶜ=Ioi b := by
      change (physicalMellinOffRayHeights b σ)ᶜ=Ioi b
      rw [hσ,physicalMellin_offRayHeights_upper,compl_Iic]
    rw [hSC]
    have hP := hPair.1
    change (∫ y in Ioi b, Complex.I*F (V y)/(V y-w)) =
      cauchySourceTransform cauchyRayMeasure (cauchySeparatedLine (V b) Complex.I)
        (cauchyRayPhysicalDensity (V b) 1 Complex.I F) w at hP
    unfold cauchyRayPhysicalDensity at hP
    simpa only [Z,hσ,Complex.ofReal_one,one_mul,hUp] using hP.symm
  · have hSC : Sᶜ=Iio (-b) := by
      change (physicalMellinOffRayHeights b σ)ᶜ=Iio (-b)
      rw [hσ,physicalMellin_offRayHeights_lower,compl_Ici]
    rw [hSC]
    have hP := hPair.2
    change (∫ y in Iio (-b), Complex.I*F (V y)/(V y-w)) =
      cauchySourceTransform cauchyRayMeasure (cauchySeparatedLine (V (-b)) (-Complex.I))
        (cauchyRayPhysicalDensity (V (-b)) (-1) Complex.I F) w at hP
    unfold cauchyRayPhysicalDensity at hP
    simpa only [Z,hσ,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,hDown] using hP.symm

/-- The actual second entry Y₂ of the selected D1 source has an
a.e. limit along an actual normal sequence on the chosen ray
and bank. The same-ray summand is the canonical padded L² trace;
the other summand is the actual holomorphic off-ray term. -/
theorem actual_mellin_Y₂_ae_normal_sequence
    {q : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b Xr δ L M σ τ : ℝ} {p : ℕ} {χ : ℝ→ℝ} (c : Fin p → ℂ)
    (hσ : σ=1 ∨ σ= -1) (hτ : τ=1 ∨ τ= -1) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    let S := physicalMellinOffRayHeights b σ
    let H := physicalMellinY₂HeightPart q p a b d ε χ c S
    ∃ v : CauchyArcL2, ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] (0:ℝ)) ∧
      ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))),
        Tendsto (fun n => physicalMellinY₂ q p a b d ε χ c
          (physicalMellinTailPoint a b σ (-τ*h n) s))
          atTop (𝓝 (v s+H (physicalMellinTailPoint a b σ 0 s))) := by
  intro ε d ρ Kmax U HT HS S H
  have hb : 0≤b := HS.graph.height_pos.le
  have hg : MemLp (fun s : ℝ =>
      physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (physicalMellinExpWeight q d ε) (σ*(b+s))) 2 (volume.restrict (Ioi (0:ℝ))) := by
    simpa only [pow_zero,one_mul] using
      actual_mellin_whole_vertical_ray_density_memLp (a:=a) (b:=b) (δ:=δ) (Kmax:=Kmax) (M:=M)
        (χ:=χ) hq t hX c 0 hb hσ HT
  obtain ⟨v,h,hh,hDiag⟩ :=
    physicalMellinSameRayCauchy_ae_normal_sequence (τ:=τ) hb hσ hτ c hg
  obtain ⟨_,hSplit,hOffLimit⟩ :=
    actual_mellin_offRay_analytic_split_and_limit (a:=a) (b:=b) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M)
      hq t hX c hσ HT HS
  have hτ₀ : τ≠0 := by rcases hτ with rfl|rfl <;> norm_num
  have hPos : ∀ᶠ n in atTop, 0<h n :=
    hh.eventually (self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0))
  have h0 : Tendsto h atTop (𝓝 (0:ℝ)) := hh.mono_right nhdsWithin_le_nhds
  have hOffset : Tendsto (fun n => -τ*h n) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using ((tendsto_const_nhds (x := -τ)).mul h0)
  refine ⟨v,h,hh,?_⟩
  filter_upwards [hDiag,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hD hs
  have hL := (hOffLimit s (mem_Ioi.mp hs)).comp hOffset
  apply (hD.add hL).congr'
  filter_upwards [hPos] with n hn
  let w := physicalMellinTailPoint a b σ (-τ*h n) s
  have hW : w∉range (physicalMomentPoint a b χ) :=
    physicalMellinTailPoint_not_mem_source hb (mem_Ioi.mp hs) hσ
      (mul_ne_zero (neg_ne_zero.mpr hτ₀) hn.ne') ⟨HS.graph.left_end,HS.graph.right_end⟩
  change physicalMellinSameRayCauchy q p a b d ε σ τ c (h n) s+H w =
    physicalMellinY₂ q p a b d ε χ c w
  rw [physicalMellinSameRayCauchy_eq_complHeightPart hb hσ,hSplit w hW]

end

#print axioms Nuttall.DeficitI.physicalMellinSameRayCauchy_eq_complHeightPart
#print axioms Nuttall.DeficitI.actual_mellin_Y₂_ae_normal_sequence

end Nuttall.DeficitI
