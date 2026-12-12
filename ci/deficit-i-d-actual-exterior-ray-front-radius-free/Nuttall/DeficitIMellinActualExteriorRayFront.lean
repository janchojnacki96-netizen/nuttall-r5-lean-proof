import Nuttall.DeficitIMellinActualD1ExteriorRayTrace

/-! Finite regular front of either exterior vertical D8 ray.
The compact interval begins strictly outside the endpoint;
no singular estimate at s=0 is used. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.OuterLog
open scoped Topology ENNReal

noncomputable section

set_option autoImplicit false

/-- The same upper normal parametrization as D's outward ray,
translated in arclength by the disk radius. -/
theorem physicalMellinTailPoint_D8Upper (a b ρ x t : ℝ) :
    physicalMellinTailPoint a b 1 x (ρ+t)=cauchyD8UpperOutRay a b ρ t+(x:ℂ) := by
  apply Complex.ext <;>
    simp [physicalMellinTailPoint,cartPoint_re,cartPoint_im,cauchyD8UpperOutRay,
      cauchyCircleOutRay,cauchyD8CircleCenter,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im] <;> ring

/-- The lower equality is proved in its own physical coordinates;
no reflection identity for the analytic row is used. -/
theorem physicalMellinTailPoint_D8Lower (a b ρ x t : ℝ) :
    physicalMellinTailPoint a b (-1) x (ρ+t)=cauchyD8LowerOutRay a b ρ t+(x:ℂ) := by
  apply Complex.ext <;>
    simp [physicalMellinTailPoint,cartPoint_re,cartPoint_im,cauchyD8LowerOutRay,
      cauchyCircleOutRay,cauchyD8CircleCenter,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im] <;> ring

private theorem continuous_affine_in_Lp_on_compact
    {r T : ℝ} {A B : ℝ→ℂ} (hA : ContinuousOn A (Icc r T)) (hB : ContinuousOn B (Icc r T))
    (v : CauchyArcL2) :
    MemLp (fun s => A s+v s*B s) 2 (volume.restrict (Icc r T)) := by
  let μ := volume.restrict (Icc r T)
  obtain ⟨CA,hCA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨CB,hCB⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  have hALp : MemLp A 2 μ := by
    apply MemLp.of_bound (hA.aestronglyMeasurable measurableSet_Icc) CA
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=r) (b:=T))] with s hs
    exact hCA s hs
  have hV : MemLp (fun s : ℝ => v s) 2 μ :=
    MemLp.mono_measure Measure.restrict_le_self (Lp.memLp v)
  have hVBound : MemLp (fun s : ℝ => CB*‖v s‖) 2 μ := hV.norm.const_mul CB
  have hVBLp : MemLp (fun s : ℝ => v s*B s) 2 μ := by
    apply hVBound.mono'
      (hV.aestronglyMeasurable.mul (hB.aestronglyMeasurable measurableSet_Icc))
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=r) (b:=T))] with s hs
    change ‖(v : ℝ → ℂ) s * B s‖ ≤ CB * ‖(v : ℝ → ℂ) s‖
    rw [norm_mul,mul_comm CB]
    exact mul_le_mul_of_nonneg_left (hCB s hs) (norm_nonneg _)
  exact hALp.add hVBLp

private theorem physicalFront_entry_continuousAt
    {N : ℂ→Matrix (Fin 2) (Fin 2) ℂ} {w : ℂ} (hN : ContinuousAt N w) (i j : Fin 2) :
    ContinuousAt (fun z => N z i j) w := by
  have hRow : ContinuousAt (fun z => N z i) w := (continuousAt_pi.mp hN) i
  exact (continuousAt_pi.mp hRow) j

/-- On the actual compact front, the scalar bank is the supplied
L² representative plus the same analytic off-ray part. Positive
front start keeps the path off the cut. The radius in HT and HS
does not need to be the logarithmic square. -/
theorem actual_mellin_exterior_trace_compact_front_memLp_of_offRay_analytic
    {q p : ℕ} {a b u h R lam d ε Xr δ Kmax ρ M L η B G σ r T : ℝ}
    {χ : ℝ→ℝ} {U V W : Set ℂ}
    (c : Fin p → ℂ) (ell : ℂ) (hσ : σ=1 ∨ σ= -1) (hr : 0<r) (v : CauchyArcL2)
    (DP : PhaseData a b u h R lam ε) (hd : 0<d) (hρ : 0≤ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W) :
    let H := physicalMellinY₂HeightPart q p a b d ε χ c (physicalMellinOffRayHeights b σ)
    AnalyticOnNhd ℂ H {w : ℂ | b<σ*w.im} →
    let A (s : ℝ) := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
      (physicalMellinTailPoint a b σ 0 s) (v s+H (physicalMellinTailPoint a b σ 0 s))
    MemLp (fun s => (A s).1) 2 (volume.restrict (Icc r T)) ∧
      MemLp (fun s => (A s).2) 2 (volume.restrict (Icc r T)) := by
  intro H hHol A
  let Q := Icc r T
  let Z := physicalMellinTailPoint a b σ 0
  let E := physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell
  let N := physicalMellinOuterModelInv a b d χ
  let P (w : ℂ) := (kernelPolynomial c).eval w/E w
  have hZ : Continuous Z := by unfold Z physicalMellinTailPoint cartPoint; fun_prop
  have hZcut (s : ℝ) (hs : s∈Q) : Z s∉curvedCut b χ := by
    intro hK
    have H₀ : |(Z s).im|≤b := abs_le.mpr hK.1
    have hS₀ : 0<s := hr.trans_le hs.1
    have H₁ : |(Z s).im|=b+s := physicalMellinTailPoint_abs_im DP.b_pos.le hS₀.le hσ
    rw [H₁] at H₀
    linarith only [H₀,hS₀]
  have hE (s : ℝ) (hs : s∈Q) : ContinuousAt E (Z s) :=
    physicalMellinOuterExponential_continuousAt_tail DP hσ (hr.trans_le hs.1)
      HS.graph.graph_cont HS.graph.left_end HS.graph.right_end
      (fun y hy => (HS.graph.graph_value y hy).1) ell
  have hN (s : ℝ) (hs : s∈Q) : ContinuousAt N (Z s) :=
    (actual_mellin_outerModelInv_continuousAt_off_cut hd hρ HT HS (hZcut s hs)).1
  have hEZ : ContinuousOn (fun s => E (Z s)) Q := fun s hs =>
    ((hE s hs).comp hZ.continuousAt).continuousWithinAt
  have hPZ : ContinuousOn (fun s => P (Z s)) Q := by
    intro s hs
    have hNo : E (Z s)≠0 := Complex.exp_ne_zero _
    have hP : ContinuousAt P (Z s) := (kernelPolynomial c).differentiableAt.continuousAt.div (hE s hs) hNo
    exact (hP.comp hZ.continuousAt).continuousWithinAt
  have hNZ (i j : Fin 2) : ContinuousOn (fun s => N (Z s) i j) Q := fun s hs =>
    ((physicalFront_entry_continuousAt (hN s hs) i j).comp hZ.continuousAt).continuousWithinAt
  have hZin : MapsTo Z Q {w : ℂ | b<σ*w.im} := by
    intro s hs
    have hS₀ : 0<s := hr.trans_le hs.1
    change b<σ*(physicalMellinTailPoint a b σ 0 s).im
    rw [physicalMellinTailPoint,cartPoint_im]
    rcases hσ with hσ|hσ <;> rw [hσ] <;> norm_num <;> linarith only [hS₀]
  have hHZ : ContinuousOn (fun s => H (Z s)) Q := hHol.continuousOn.comp hZ.continuousOn hZin
  have hLp (j : Fin 2) : MemLp
      (fun s => P (Z s)*N (Z s) 0 j+(v s+H (Z s))*(E (Z s)*N (Z s) 1 j))
      2 (volume.restrict Q) := by
    let B (s : ℝ) := E (Z s)*N (Z s) 1 j
    let C (s : ℝ) := P (Z s)*N (Z s) 0 j+H (Z s)*B s
    have hB : ContinuousOn B Q := hEZ.mul (hNZ 1 j)
    have hC : ContinuousOn C Q := (hPZ.mul (hNZ 0 j)).add (hHZ.mul hB)
    have h := continuous_affine_in_Lp_on_compact hC hB v
    apply (memLp_congr_ae ?_).mp h
    apply Filter.Eventually.of_forall
    intro s
    change (P (Z s)*N (Z s) 0 j+H (Z s)*B s)+v s*B s =
      P (Z s)*N (Z s) 0 j+(v s+H (Z s))*B s
    ring
  exact ⟨hLp 0,hLp 1⟩

/-- The very same canonical diagonal representative, plus the
regular actual off-ray term, gives an L² exterior row on every
compact arclength front separated from the endpoint. -/
theorem actual_mellin_exterior_trace_compact_front_memLp
    {q p : ℕ} (hq : 0<q) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ L M σ r T : ℝ} {χ : ℝ→ℝ}
    (c : Fin p → ℂ) (ell : ℂ) (hσ : σ=1 ∨ σ= -1) (hr : 0<r) (v : CauchyArcL2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*t)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ρ := 1/(Real.log (q:ℝ))^2
    let Kmax := Xr+endpointRMax (9/4-2*Real.log 2)
    let U := physicalCutTube (curvedCut b χ) (M*ρ)
    PhaseData a b u h R lam ε →
    PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ) →
    SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      U (physicalWeightLogDomain d) (physicalSzegoGuard a) →
    let H := physicalMellinY₂HeightPart q p a b d ε χ c (physicalMellinOffRayHeights b σ)
    let A (s : ℝ) := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
      (physicalMellinTailPoint a b σ 0 s) (v s+H (physicalMellinTailPoint a b σ 0 s))
    MemLp (fun s => (A s).1) 2 (volume.restrict (Icc r T)) ∧
      MemLp (fun s => (A s).2) 2 (volume.restrict (Icc r T)) := by
  intro ε d ρ Kmax U DP HT HS
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) hε
  have hρ : 0≤ρ := by dsimp only [ρ]; positivity
  obtain ⟨hHol,_,_⟩ :=
    actual_mellin_offRay_analytic_split_and_limit (a:=a) (b:=b) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M)
      hq t hX c hσ HT HS
  exact actual_mellin_exterior_trace_compact_front_memLp_of_offRay_analytic (q:=q) (r:=r) (T:=T)
    c ell hσ hr v DP hd hρ HT HS hHol

end

#print axioms Nuttall.DeficitI.physicalMellinTailPoint_D8Upper
#print axioms Nuttall.DeficitI.physicalMellinTailPoint_D8Lower
#print axioms Nuttall.DeficitI.actual_mellin_exterior_trace_compact_front_memLp_of_offRay_analytic
#print axioms Nuttall.DeficitI.actual_mellin_exterior_trace_compact_front_memLp

end Nuttall.DeficitI
