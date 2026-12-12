import Nuttall.DeficitIMellinActualExteriorRayFront

/-! Stitch the regular compact front to the tail of the actual
D8 exterior ray. The end disk has positive radius, so no
unproved zero-radius tip bound is inserted. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.OuterLog
open scoped Topology ENNReal

noncomputable section

set_option autoImplicit false

private theorem memLp_Ioi_from_compact_front_and_tail
    {r T : ℝ} {f : ℝ→ℂ}
    (hFront : MemLp f 2 (volume.restrict (Icc r T)))
    (hTail : MemLp f 2 (volume.restrict (Ioi T))) :
    MemLp f 2 (volume.restrict (Ioi r)) := by
  have hSub : Ioi r⊆Icc r T∪Ioi T := by
    intro s hs
    exact (le_or_gt s T).elim (fun h => Or.inl ⟨(mem_Ioi.mp hs).le,h⟩) Or.inr
  have hDom : volume.restrict (Ioi r) ≤
      volume.restrict (Icc r T)+volume.restrict (Ioi T) :=
    (Measure.restrict_mono_set _ hSub).trans (Measure.restrict_union_le (Icc r T) (Ioi T))
  exact MemLp.mono_measure hDom (hFront.add_measure hTail)

private theorem physicalMellinExteriorRow_tendsto_given_Y₂
    {q p : ℕ} {a b u h R lam d ε : ℝ} {χ : ℝ→ℝ}
    (c : Fin p → ℂ) (ell : ℂ) {w : ℂ} {z : ℕ→ℂ} {Y : ℂ}
    (hz : Tendsto z atTop (𝓝 w))
    (hY : Tendsto (fun n => physicalMellinY₂ q p a b d ε χ c (z n)) atTop (𝓝 Y))
    (hE : ContinuousAt (physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell) w)
    (hN : ContinuousAt (physicalMellinOuterModelInv a b d χ) w) :
    Tendsto (fun n => physicalMellinExteriorRow q p a b u h R lam d ε χ c ell (z n))
      atTop (𝓝 (physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell w Y)) := by
  let E := physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell
  let N := physicalMellinOuterModelInv a b d χ
  let P (z : ℂ) := (kernelPolynomial c).eval z/E z
  have hE₀ : E w≠0 := Complex.exp_ne_zero _
  have hP : ContinuousAt P w := (kernelPolynomial c).differentiableAt.continuousAt.div hE hE₀
  have hPE := hP.tendsto.comp hz
  have hEE := hE.tendsto.comp hz
  have hEntry (i j : Fin 2) : ContinuousAt (fun z => N z i j) w := by
    have hRow : ContinuousAt (fun z => N z i) w := (continuousAt_pi.mp hN) i
    exact (continuousAt_pi.mp hRow) j
  have hNT (i j : Fin 2) := (hEntry i j).tendsto.comp hz
  have hJ (j : Fin 2) := (hPE.mul (hNT 0 j)).add (hY.mul (hEE.mul (hNT 1 j)))
  have H := (hJ 0).prodMk_nhds (hJ 1)
  change Tendsto (fun n => physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
      (z n) (physicalMellinY₂ q p a b d ε χ c (z n))) atTop
      (𝓝 (physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell w Y)) at H
  simpa only [physicalMellinExteriorRowWithY₂_eq_literal] using H

/-- The physical exterior D8 vertical ray begins at radius ρ>0.
For the same D1 row, the actual boundary representative on the
whole exterior ray is L² in D's positive outward arclength. Its
limit is asserted only a.e. along the exact same positive normal
sequence, not for all approaches and not within the tip disk. -/
theorem actual_mellin_exterior_D8ray_memLp_of_D1_moments
    {q p : ℕ} (hq : 0<q) (hq₁ : 1<q) (hp : 0<p) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ L M σ τ : ℝ} {χ : ℝ→ℝ}
    (hDegree : (q:ℝ)*lam=(p:ℝ)) (c : Fin p → ℂ) (ell : ℂ)
    (hσ : σ=1 ∨ σ= -1) (hτ : τ=1 ∨ τ= -1) :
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
    let γ := physicalMomentPoint a b χ
    let g := physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (physicalMellinExpWeight q d ε)
    (∀ j < p, Integrable (fun y => (γ y)^j*g y) ∧ (∫ y, (γ y)^j*g y)=0) →
    let H := physicalMellinY₂HeightPart q p a b d ε χ c (physicalMellinOffRayHeights b σ)
    let ZD (s : ℝ) := if σ=1 then cauchyD8UpperOutRay a b ρ s else cauchyD8LowerOutRay a b ρ s
    ∃ v : CauchyArcL2, ∃ k : ℕ → ℝ, Tendsto k atTop (𝓝[>] (0:ℝ)) ∧
      let Y (s : ℝ) := v s+H (physicalMellinTailPoint a b σ 0 s)
      let r (s : ℝ) := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
        (ZD s) (Y (s+ρ))
      (∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))),
        Tendsto (fun n => physicalMellinExteriorRow q p a b u h R lam d ε χ c ell
          (ZD s+((-τ*k n:ℝ):ℂ))) atTop (𝓝 (r s))) ∧
      MemLp (fun s => (r s).1) 2 (volume.restrict (Ioi (0:ℝ))) ∧
      MemLp (fun s => (r s).2) 2 (volume.restrict (Ioi (0:ℝ))) := by
  intro ε d ρ Kmax U DP HT HS γ g hMom H ZD
  obtain ⟨v,k,hk,_,hY,T,_,_,_,hFar₁,hFar₂⟩ :=
    actual_mellin_exterior_tail_memLp_of_D1_moments (a:=a) (b:=b) (Xr:=Xr)
      (δ:=δ) (L:=L) (M:=M) hq hp t hX hDegree c ell hσ hτ DP HT HS hMom
  let Y (s : ℝ) := v s+H (physicalMellinTailPoint a b σ 0 s)
  let R₀ (s : ℝ) := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
    (physicalMellinTailPoint a b σ 0 s) (Y s)
  have hqR : (1:ℝ)<q := by exact_mod_cast hq₁
  have hlog := Real.log_pos hqR
  have hρ : 0<ρ := div_pos zero_lt_one (sq_pos_of_pos hlog)
  obtain ⟨hC₁,hC₂⟩ :=
    actual_mellin_exterior_trace_compact_front_memLp (a:=a) (b:=b) (Xr:=Xr)
      (δ:=δ) (L:=L) (M:=M) (r:=ρ) (T:=T) hq t hX c ell hσ hρ v DP HT HS
  have hLp₁ : MemLp (fun s => (R₀ s).1) 2 (volume.restrict (Ioi ρ)) :=
    memLp_Ioi_from_compact_front_and_tail hC₁ hFar₁
  have hLp₂ : MemLp (fun s => (R₀ s).2) 2 (volume.restrict (Ioi ρ)) :=
    memLp_Ioi_from_compact_front_and_tail hC₂ hFar₂
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hd : 0<d := mul_pos (mul_pos (by norm_num) (by exact_mod_cast hq)) hε
  have hk0 : Tendsto k atTop (𝓝 (0:ℝ)) := hk.mono_right nhdsWithin_le_nhds
  have hx0 : Tendsto (fun n => -τ*k n) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using ((tendsto_const_nhds (x := -τ)).mul hk0)
  have hSsub : Ioi ρ⊆Ioi (0:ℝ) := fun _ hs => hρ.trans (mem_Ioi.mp hs)
  have hLim : ∀ᵐ s ∂(volume.restrict (Ioi ρ)),
      Tendsto (fun n => physicalMellinExteriorRow q p a b u h R lam d ε χ c ell
        (physicalMellinTailPoint a b σ (-τ*k n) s)) atTop (𝓝 (R₀ s)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSsub hY,
      ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=ρ))] with s hy hs
    have hs₀ : 0<s := hSsub hs
    let Z := physicalMellinTailPoint a b σ 0 s
    have hOff : Z∉curvedCut b χ := by
      intro hK
      have H₀ : |Z.im|≤b := abs_le.mpr hK.1
      have H₁ : |Z.im|=b+s := physicalMellinTailPoint_abs_im DP.b_pos.le hs₀.le hσ
      rw [H₁] at H₀
      linarith only [H₀,hs₀]
    have hE := physicalMellinOuterExponential_continuousAt_tail (q:=(q:ℝ)) DP hσ hs₀
      HS.graph.graph_cont HS.graph.left_end HS.graph.right_end
      (fun y hy => (HS.graph.graph_value y hy).1) ell
    have hN := (actual_mellin_outerModelInv_continuousAt_off_cut hd hρ.le HT HS hOff).1
    have hZ : Continuous (fun x : ℝ => physicalMellinTailPoint a b σ x s) := by
      unfold physicalMellinTailPoint cartPoint
      fun_prop
    exact physicalMellinExteriorRow_tendsto_given_Y₂ c ell
      ((hZ.tendsto (0:ℝ)).comp hx0) hy hE hN
  let S (s : ℝ) := s+ρ
  have hShift : MeasurePreserving S (volume.restrict (Ioi (0:ℝ))) (volume.restrict (Ioi ρ)) := by
    have hPre : S ⁻¹' Ioi ρ = Ioi (0:ℝ) := by
      ext s
      change (ρ<s+ρ) ↔ 0<s
      constructor <;> intro h <;> linarith only [h]
    have hP := (measurePreserving_add_right (volume : Measure ℝ) ρ).restrict_preimage
      (measurableSet_Ioi (a:=ρ))
    change MeasurePreserving S (volume.restrict (S ⁻¹' Ioi ρ)) (volume.restrict (Ioi ρ)) at hP
    rwa [hPre] at hP
  have hCoord (x s : ℝ) : physicalMellinTailPoint a b σ x (S s)=ZD s+(x:ℂ) := by
    rcases hσ with hσ|hσ
    · simpa [S,ZD,hσ,add_comm s ρ] using physicalMellinTailPoint_D8Upper a b ρ x s
    · have hn : (-1:ℝ)≠1 := by norm_num
      simpa [S,ZD,hσ,hn,add_comm s ρ] using physicalMellinTailPoint_D8Lower a b ρ x s
  refine ⟨v,k,hk,?_,?_,?_⟩
  · have hShiftLim := hShift.quasiMeasurePreserving.ae hLim
    filter_upwards [hShiftLim] with s hs
    change Tendsto (fun n => physicalMellinExteriorRow q p a b u h R lam d ε χ c ell
      (physicalMellinTailPoint a b σ (-τ*k n) (S s))) atTop (𝓝 (R₀ (S s))) at hs
    simp only [R₀,hCoord,Complex.ofReal_zero,add_zero] at hs
    exact hs
  · have hShift₁ : MemLp (fun s => (R₀ (S s)).1) 2 (volume.restrict (Ioi (0:ℝ))) :=
      hLp₁.comp_measurePreserving hShift
    simp only [R₀,hCoord,Complex.ofReal_zero,add_zero] at hShift₁
    exact hShift₁
  · have hShift₂ : MemLp (fun s => (R₀ (S s)).2) 2 (volume.restrict (Ioi (0:ℝ))) :=
      hLp₂.comp_measurePreserving hShift
    simp only [R₀,hCoord,Complex.ofReal_zero,add_zero] at hShift₂
    exact hShift₂

end

#print axioms Nuttall.DeficitI.actual_mellin_exterior_D8ray_memLp_of_D1_moments

end Nuttall.DeficitI
