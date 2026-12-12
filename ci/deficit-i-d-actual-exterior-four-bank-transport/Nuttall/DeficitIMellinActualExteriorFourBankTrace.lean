import Nuttall.DeficitIMellinActualExteriorRayJump
import Nuttall.DeficitIMellinActualY2FourBankJump

/-! The same measured four-bank sequence from the actual scalar
Cauchy transform, now transported to the actual exterior rows
on both exterior vertical rays. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.JumpAlgebra
open scoped Topology ENNReal Matrix

noncomputable section

set_option autoImplicit false

private theorem physicalMellinExteriorRow_tendsto_given_common_Y₂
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

private theorem memLp_Ioi_from_exterior_front_tail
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

/-- Transport the two signed scalar banks on each actual exterior ray
through the literal exponential gauge and inverse outer model. The
approach sequence is the supplied `k` and the bank parameter is the
unchanged height coordinate `s > ρ`. This is the a.e. trace and jump
only: square-integrability of the normalized row is a separate step. -/
theorem actual_mellin_exterior_fourBank_sequence_and_jump_of_scalar_traces
    {q p : ℕ} {a b u h R lam d ε Xr δ Kmax ρ M L η B G : ℝ}
    {χ : ℝ→ℝ} {U V W : Set ℂ} (c : Fin p → ℂ) (ell : ℂ)
    (DP : PhaseData a b u h R lam ε) (hd : 0<d) (hρ : 0≤ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    (k : ℕ→ℝ) (hk : Tendsto k atTop (𝓝[>] (0:ℝ))) (Y : Bool → Bool → ℝ → ℂ)
    (hY : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))),
      (∀ i j : Bool, Tendsto (fun n => physicalMellinY₂ q p a b d ε χ c
        (physicalMellinTailPoint a b (physicalMellinBankSign i) (-physicalMellinBankSign j*k n) s))
        atTop (𝓝 (Y i j s))) ∧
      (∀ i : Bool, Y i true s-Y i false s=
        physicalMellinRayAmplitude q p a b d ε (physicalMellinBankSign i) c s)) :
    let Z (i : Bool) (s : ℝ) := physicalMellinTailPoint a b (physicalMellinBankSign i) 0 s
    let r (i j : Bool) (s : ℝ) := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
      (Z i s) (Y i j s)
    let rv (i j : Bool) (s : ℝ) := physicalMellinExteriorVecWithY₂ q p a b u h R lam d ε χ c ell
      (Z i s) (Y i j s)
    ∀ᵐ s ∂(volume.restrict (Ioi ρ)),
      (∀ i j : Bool, Tendsto (fun n => physicalMellinExteriorRow q p a b u h R lam d ε χ c ell
          (physicalMellinTailPoint a b (physicalMellinBankSign i) (-physicalMellinBankSign j*k n) s))
          atTop (𝓝 (r i j s))) ∧
      (∀ i : Bool, rv i true s = rv i false s ᵥ*
        physicalMellinExteriorRayJump q a b u h R lam d ε χ ell (Z i s)) := by
  intro Z r rv
  have hSign (i : Bool) : physicalMellinBankSign i=1 ∨ physicalMellinBankSign i= -1 := by
    cases i <;> simp [physicalMellinBankSign]
  have hk0 : Tendsto k atTop (𝓝 (0:ℝ)) := hk.mono_right nhdsWithin_le_nhds
  have hSub : Ioi ρ⊆Ioi (0:ℝ) := fun _ hs => hρ.trans_lt (mem_Ioi.mp hs)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub hY,
    ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=ρ))] with s hy hs
  have hS : 0<s := hSub hs
  refine ⟨?_,?_⟩
  · intro i j
    let z (n : ℕ) := physicalMellinTailPoint a b (physicalMellinBankSign i)
      (-physicalMellinBankSign j*k n) s
    have hx0 : Tendsto (fun n => -physicalMellinBankSign j*k n) atTop (𝓝 (0:ℝ)) := by
      simpa only [mul_zero] using
        ((tendsto_const_nhds (x := -physicalMellinBankSign j)).mul hk0)
    have hPath : Continuous (fun x : ℝ => physicalMellinTailPoint a b (physicalMellinBankSign i) x s) := by
      unfold physicalMellinTailPoint cartPoint
      fun_prop
    have hz : Tendsto z atTop (𝓝 (Z i s)) := (hPath.tendsto (0:ℝ)).comp hx0
    have hK : Z i s∉curvedCut b χ := by
      intro Hk
      have h₀ : |(Z i s).im|≤b := abs_le.mpr Hk.1
      have h₁ : |(Z i s).im|=b+s := physicalMellinTailPoint_abs_im DP.b_pos.le hS.le (hSign i)
      rw [h₁] at h₀
      linarith only [h₀,hS]
    have hE := physicalMellinOuterExponential_continuousAt_tail (q:=(q:ℝ)) DP (hSign i) hS
      HS.graph.graph_cont HS.graph.left_end HS.graph.right_end
      (fun y hy => (HS.graph.graph_value y hy).1) ell
    have hN := (actual_mellin_outerModelInv_continuousAt_off_cut hd hρ HT HS hK).1
    exact physicalMellinExteriorRow_tendsto_given_common_Y₂ c ell hz (hy.1 i j) hE hN
  · intro i
    exact physicalMellinExteriorVecWithY₂_ray_jump q p a b u h R lam d ε χ c ell (Z i s)
      (Y i true s) (Y i false s) (hy.2 i)

/-- On the exact source row, both banks of both exterior rays use
the one positive normal sequence from the scalar theorem. Their
literal matrix row jump has the physical exterior multiplier,
and each entry lies in L² on the entire exterior arclength
s>ρ. Nothing is claimed for the endpoint disks or for other
nontangential approaches. -/
theorem actual_mellin_exterior_fourBank_sequence_and_jump
    {q p : ℕ} (hq : 0<q) (hq₁ : 1<q) (hp : 0<p) (t : ℝ) (hX : 0<Real.pi*Real.exp (4*t))
    {a b u h R lam Xr δ L M : ℝ} {χ : ℝ→ℝ}
    (hDegree : (q:ℝ)*lam=(p:ℝ)) (c : Fin p → ℂ) (ell : ℂ) :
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
    let Z (i : Bool) (s : ℝ) := physicalMellinTailPoint a b (physicalMellinBankSign i) 0 s
    let H (i : Bool) := physicalMellinY₂HeightPart q p a b d ε χ c
      (physicalMellinOffRayHeights b (physicalMellinBankSign i))
    ∃ v : Bool → Bool → CauchyArcL2, ∃ k : ℕ → ℝ, Tendsto k atTop (𝓝[>] (0:ℝ)) ∧
      let Y (i j : Bool) (s : ℝ) := v i j s+H i (Z i s)
      let r (i j : Bool) (s : ℝ) := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
        (Z i s) (Y i j s)
      let rv (i j : Bool) (s : ℝ) := physicalMellinExteriorVecWithY₂ q p a b u h R lam d ε χ c ell
        (Z i s) (Y i j s)
      (∀ᵐ s ∂(volume.restrict (Ioi ρ)),
        (∀ i j : Bool, Tendsto (fun n => physicalMellinExteriorRow q p a b u h R lam d ε χ c ell
            (physicalMellinTailPoint a b (physicalMellinBankSign i) (-physicalMellinBankSign j*k n) s))
            atTop (𝓝 (r i j s))) ∧
        (∀ i : Bool, rv i true s = rv i false s ᵥ*
          physicalMellinExteriorRayJump q a b u h R lam d ε χ ell (Z i s))) ∧
      ∀ i j : Bool, MemLp (fun s => (r i j s).1) 2 (volume.restrict (Ioi ρ)) ∧
        MemLp (fun s => (r i j s).2) 2 (volume.restrict (Ioi ρ)) := by
  intro ε d ρ Kmax U DP HT HS γ g hMom Z H
  have hSign (i : Bool) : physicalMellinBankSign i=1 ∨ physicalMellinBankSign i= -1 := by
    cases i <;> simp [physicalMellinBankSign]
  obtain ⟨v,k,hk,hY⟩ := actual_mellin_Y₂_fourBank_sequence_and_jump
    (a:=a) (b:=b) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M) hq t hX c HT HS
  let Y (i j : Bool) (s : ℝ) := v i j s+H i (Z i s)
  let r (i j : Bool) (s : ℝ) := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
    (Z i s) (Y i j s)
  have hε : 0<ε := inv_pos.mpr (mellinW_spec hq hX).1
  have hd : 0<d := mul_pos (mul_pos (by norm_num) (by exact_mod_cast hq)) hε
  have hqR : (1:ℝ)<q := by exact_mod_cast hq₁
  have hρ : 0<ρ := div_pos zero_lt_one (sq_pos_of_pos (Real.log_pos hqR))
  have hZ (i : Bool) : Continuous (Z i) := by
    unfold Z physicalMellinTailPoint cartPoint
    fun_prop
  have hZin (i : Bool) : MapsTo (Z i) (Ioi (0:ℝ)) {w : ℂ | b<physicalMellinBankSign i*w.im} := by
    intro s hs
    have hS : 0<s := hs
    change b<physicalMellinBankSign i*(physicalMellinTailPoint a b (physicalMellinBankSign i) 0 s).im
    rw [physicalMellinTailPoint,cartPoint_im]
    rcases hSign i with hi|hi <;> rw [hi] <;> norm_num <;> linarith only [hS]
  have hOff (i : Bool) := actual_mellin_offRay_analytic_split_and_limit
    (a:=a) (b:=b) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M) hq t hX c (hSign i) HT HS
  have hYMeas (i j : Bool) : AEStronglyMeasurable (Y i j) (volume.restrict (Ioi (0:ℝ))) := by
    have hHol := (hOff i).1
    have hC : ContinuousOn (fun s => H i (Z i s)) (Ioi (0:ℝ)) :=
      hHol.continuousOn.comp (hZ i).continuousOn (hZin i)
    have hv : AEStronglyMeasurable (fun s : ℝ => v i j s) (volume.restrict (Ioi (0:ℝ))) :=
      (Lp.aestronglyMeasurable (v i j)).mono_measure Measure.restrict_le_self
    exact hv.add (hC.aestronglyMeasurable measurableSet_Ioi)
  have hFar := actual_mellin_source_D7_farField
    (a:=a) (b:=b) (Xr:=Xr) (δ:=δ) (L:=L) (M:=M) hq t hX c HT HS hMom
  refine ⟨v,k,hk,?_,?_⟩
  · exact actual_mellin_exterior_fourBank_sequence_and_jump_of_scalar_traces
      (q:=q) c ell DP hd hρ.le HT HS k hk Y hY
  · intro i j
    have hOne := hY.mono (fun _ hy => hy.1 i j)
    obtain ⟨T,_,_,_,hF₁,hF₂⟩ :=
      actual_mellin_exterior_tail_memLp_of_Y₂_sequence (q:=q) hp DP hDegree
        hd hρ.le (hSign i) (hSign j) HT HS c ell hFar k hk (Y i j) (hYMeas i j) hOne
    obtain ⟨hC₁,hC₂⟩ :=
      actual_mellin_exterior_trace_compact_front_memLp (a:=a) (b:=b) (Xr:=Xr)
        (δ:=δ) (L:=L) (M:=M) (r:=ρ) (T:=T) hq t hX c ell (hSign i) hρ (v i j) DP HT HS
    exact ⟨memLp_Ioi_from_exterior_front_tail hC₁ hF₁,memLp_Ioi_from_exterior_front_tail hC₂ hF₂⟩

end

#print axioms Nuttall.DeficitI.actual_mellin_exterior_fourBank_sequence_and_jump_of_scalar_traces
#print axioms Nuttall.DeficitI.actual_mellin_exterior_fourBank_sequence_and_jump

end Nuttall.DeficitI
