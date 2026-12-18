import Nuttall.DeficitIMellinActualRayFourBankTrace

/-! Exact scalar Y₂ jump on one shared sequence for both banks
of both actual vertical rays. The off-ray contribution cancels
because it has one ordinary pointwise continuation. -/
namespace Nuttall.DeficitI

open Set Filter MeasureTheory
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.HomogeneousRow
open scoped Topology ENNReal

noncomputable section

set_option autoImplicit false

/-- Combine both signed same-ray limits with their genuine off-ray
continuations, on one common approach sequence. The actual height
density and the original graph are used in both terms. No radius,
jump hypothesis, or ordinary boundary limit of the full source is
assumed. -/
theorem actual_mellin_Y₂_fourBank_sequence_and_jump_of_height_data
    {q p : ℕ} {a b d ε : ℝ} {χ : ℝ→ℝ} (c : Fin p → ℂ) (hb : 0≤b)
    (hGraph : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hDensity : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight q d ε)))
    (hRaw : ∀ i : Bool, MemLp (fun s : ℝ =>
      physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (physicalMellinExpWeight q d ε) (physicalMellinBankSign i*(b+s)))
      2 (volume.restrict (Ioi (0:ℝ)))) :
    let H (i : Bool) := physicalMellinY₂HeightPart q p a b d ε χ c
      (physicalMellinOffRayHeights b (physicalMellinBankSign i))
    ∃ v : Bool → Bool → CauchyArcL2, ∃ k : ℕ → ℝ,
      Tendsto k atTop (𝓝[>] (0:ℝ)) ∧
      let Y (i j : Bool) (s : ℝ) := v i j s+H i
        (physicalMellinTailPoint a b (physicalMellinBankSign i) 0 s)
      ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))),
        (∀ i j : Bool,
          Tendsto (fun n => physicalMellinY₂ q p a b d ε χ c
            (physicalMellinTailPoint a b (physicalMellinBankSign i)
              (-physicalMellinBankSign j*k n) s)) atTop (𝓝 (Y i j s))) ∧
        (∀ i : Bool, Y i true s-Y i false s=
          physicalMellinRayAmplitude q p a b d ε (physicalMellinBankSign i) c s) := by
  intro H
  have hSign (i : Bool) : physicalMellinBankSign i=1 ∨ physicalMellinBankSign i= -1 := by
    cases i <;> simp [physicalMellinBankSign]
  obtain ⟨v,k,hk,hD⟩ := actual_mellin_sameRay_fourBank_sequence_and_jump_of_height_memLp
    (q:=q) (a:=a) (b:=b) (d:=d) (ε:=ε) (χ:=χ) c hb hRaw
  have hOff (i : Bool) := actual_mellin_offRay_analytic_split_and_limit_of_integrable
    (q:=q) (a:=a) (b:=b) (d:=d) (ε:=ε) (χ:=χ) c (hSign i) hGraph hEnds hDensity
  have hkPos : ∀ᶠ n in atTop, 0<k n :=
    hk.eventually (self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0))
  have hk0 : Tendsto k atTop (𝓝 (0:ℝ)) := hk.mono_right nhdsWithin_le_nhds
  refine ⟨v,k,hk,?_⟩
  filter_upwards [hD,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with s hS hs
  obtain ⟨hDlim,hDjump⟩ := hS
  constructor
  · intro i j
    let σ := physicalMellinBankSign i
    let τ := physicalMellinBankSign j
    have hτ₀ : τ≠0 := by
      have h := hSign j
      change τ=1 ∨ τ= -1 at h
      rcases h with h|h <;> rw [h] <;> norm_num
    have hx0 : Tendsto (fun n => -τ*k n) atTop (𝓝 (0:ℝ)) := by
      simpa only [mul_zero] using ((tendsto_const_nhds (x := -τ)).mul hk0)
    have hReg := ((hOff i).2.2 s (mem_Ioi.mp hs)).comp hx0
    apply ((hDlim i j).add hReg).congr'
    filter_upwards [hkPos] with n hn
    let w := physicalMellinTailPoint a b σ (-τ*k n) s
    have hw : w∉range (physicalMomentPoint a b χ) :=
      physicalMellinTailPoint_not_mem_source hb (mem_Ioi.mp hs) (hSign i)
        (mul_ne_zero (neg_ne_zero.mpr hτ₀) hn.ne') hEnds
    change physicalMellinSameRayCauchy q p a b d ε σ τ c (k n) s+H i w =
      physicalMellinY₂ q p a b d ε χ c w
    rw [physicalMellinSameRayCauchy_eq_complHeightPart hb (hSign i),(hOff i).2.1 w hw]
  · intro i
    change (v i true s+H i (physicalMellinTailPoint a b (physicalMellinBankSign i) 0 s))-
      (v i false s+H i (physicalMellinTailPoint a b (physicalMellinBankSign i) 0 s)) = _
    rw [add_sub_add_right_eq_sub]
    exact hDjump i

/-- Simultaneous physical scalar traces on both banks of both
rays along one positive sequence, with exact west−east jump.
This does not assert a full nontangential boundary limit. -/
theorem actual_mellin_Y₂_fourBank_sequence_and_jump
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b Xr δ L M : ℝ} {χ : ℝ→ℝ} (c : Fin p → ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    let H (i : Bool) := physicalMellinY₂HeightPart q p a b d ε χ c
      (physicalMellinOffRayHeights b (physicalMellinBankSign i))
    ∃ v : Bool → Bool → CauchyArcL2, ∃ k : ℕ → ℝ,
      Tendsto k atTop (𝓝[>] (0:ℝ)) ∧
      let Y (i j : Bool) (s : ℝ) := v i j s+H i
        (physicalMellinTailPoint a b (physicalMellinBankSign i) 0 s)
      ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))),
        (∀ i j : Bool,
          Tendsto (fun n => physicalMellinY₂ q p a b d ε χ c
            (physicalMellinTailPoint a b (physicalMellinBankSign i)
              (-physicalMellinBankSign j*k n) s)) atTop (𝓝 (Y i j s))) ∧
        (∀ i : Bool, Y i true s-Y i false s=
          physicalMellinRayAmplitude q p a b d ε (physicalMellinBankSign i) c s) := by
  intro ε d ρ Kmax U HT HS
  have hb : 0≤b := HS.graph.height_pos.le
  have hDensity : Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight q d ε)) := by
    simpa only [pow_zero,one_mul] using
      physicalMellin_weightedSource_integrable_of_tube (a:=a) (b:=b) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M)
        hq t hX c HT HS 0
  have hRaw (i : Bool) : MemLp (fun s : ℝ =>
      physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
        (physicalMellinExpWeight q d ε) (physicalMellinBankSign i*(b+s)))
      2 (volume.restrict (Ioi (0:ℝ))) := by
    have hSign : physicalMellinBankSign i=1 ∨ physicalMellinBankSign i= -1 := by
      cases i <;> simp [physicalMellinBankSign]
    simpa only [pow_zero,one_mul] using
      actual_mellin_whole_vertical_ray_density_memLp (a:=a) (b:=b) (δ:=δ) (Kmax:=Kmax) (M:=M)
        (χ:=χ) hq t hX c 0 hb hSign HT
  exact actual_mellin_Y₂_fourBank_sequence_and_jump_of_height_data (q:=q) (a:=a) (b:=b) (d:=d) (ε:=ε) (χ:=χ) c hb
    HS.graph.graph_cont ⟨HS.graph.left_end,HS.graph.right_end⟩ hDensity hRaw

end

#print axioms Nuttall.DeficitI.actual_mellin_Y₂_fourBank_sequence_and_jump_of_height_data
#print axioms Nuttall.DeficitI.actual_mellin_Y₂_fourBank_sequence_and_jump

end Nuttall.DeficitI
