import Nuttall.DeficitIMellinActualGaugeContinuity
import Nuttall.DeficitIMellinActualOuterInverseContinuity

/-! Conditional conversion of one literal Y₂ sequence limit to
the normalized exterior row. No assertion about other approaches
or the finite contour is needed for its far-tail L² conclusion. -/
namespace Nuttall.DeficitI

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.HomogeneousRow Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.OuterLog
open scoped Topology ENNReal

noncomputable section

set_option autoImplicit false

/-- The literal exterior right product with a supplied value for
Y₂, used only to pass to a bank limit. -/
def physicalMellinExteriorRowWithY₂ (q p : ℕ) (a b u h R lam d ε : ℝ)
    (χ : ℝ→ℝ) (c : Fin p → ℂ) (ell w Y₂ : ℂ) : ℂ × ℂ :=
  let E := physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell w
  let N := physicalMellinOuterModelInv a b d χ w
  let P := (kernelPolynomial c).eval w/E
  (P*N 0 0+Y₂*(E*N 1 0),P*N 0 1+Y₂*(E*N 1 1))

theorem physicalMellinExteriorRowWithY₂_eq_literal
    (q p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ→ℝ)
    (c : Fin p → ℂ) (ell w : ℂ) :
    physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell w
      (physicalMellinY₂ q p a b d ε χ c w) =
      physicalMellinExteriorRow q p a b u h R lam d ε χ c ell w := by
  simp only [physicalMellinExteriorRowWithY₂,physicalMellinExteriorRow,
    physicalMellinNormalizedRow,mul_assoc]

private theorem physicalMatrixEntry_continuousAt
    {N : ℂ→Matrix (Fin 2) (Fin 2) ℂ} {w : ℂ} (hN : ContinuousAt N w) (i j : Fin 2) :
    ContinuousAt (fun z => N z i j) w := by
  have hRow : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i) :=
    continuous_apply i
  have hCoord : Continuous (fun f : Fin 2 → ℂ => f j) := continuous_apply j
  have hEntry : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) :=
    hCoord.comp hRow
  have hEntryT : Tendsto (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j)
      (𝓝 (N w)) (𝓝 (N w i j)) := hEntry.continuousAt.tendsto
  exact hEntryT.comp hN.tendsto

/-- With the same fixed physical data and exterior D7 row,
a measurable a.e. sequential normal limit of the literal Y₂
becomes an a.e. sequential limit of the literal exterior row.
The resulting far-ray representative is L² in actual arclength.
A nontangential or unrestricted trace is not claimed. -/
theorem actual_mellin_exterior_tail_memLp_of_Y₂_sequence
    {q p : ℕ} (hp : 0<p) {a b u h R lam d ε Xr δ Kmax ρ M L η B G σ τ : ℝ}
    {χ : ℝ→ℝ} {U V W : Set ℂ}
    (DP : PhaseData a b u h R lam ε) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hd : 0<d) (hρ : 0≤ρ) (hσ : σ=1 ∨ σ= -1) (hτ : τ=1 ∨ τ= -1)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    (c : Fin p → ℂ) (ell : ℂ)
    (hFar : ∃ RF KF : ℝ, 0<RF ∧ 0≤KF ∧
      ∀ w : ℂ, RF≤‖w‖ → w∉range (physicalMomentPoint a b χ) →
        ‖physicalMellinY₂ q p a b d ε χ c w‖≤KF/‖w‖^(p+1))
    (k : ℕ→ℝ) (hk : Tendsto k atTop (𝓝[>] (0:ℝ)))
    (Y : ℝ→ℂ) (hMeas : AEStronglyMeasurable Y (volume.restrict (Ioi (0:ℝ))))
    (hY : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))),
      Tendsto (fun n => physicalMellinY₂ q p a b d ε χ c
        (physicalMellinTailPoint a b σ (-τ*k n) s)) atTop (𝓝 (Y s))) :
    let r (s : ℝ) := physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
      (physicalMellinTailPoint a b σ 0 s) (Y s)
    ∃ T : ℝ, 1≤T ∧
      AEStronglyMeasurable r (volume.restrict (Ioi T)) ∧
      (∀ᵐ s ∂(volume.restrict (Ioi T)),
        Tendsto (fun n => physicalMellinExteriorRow q p a b u h R lam d ε χ c ell
          (physicalMellinTailPoint a b σ (-τ*k n) s)) atTop (𝓝 (r s))) ∧
      MemLp (fun s => (r s).1) 2 (volume.restrict (Ioi T)) ∧
      MemLp (fun s => (r s).2) 2 (volume.restrict (Ioi T)) := by
  intro r
  obtain ⟨C,T,_,hT,hEnv⟩ :=
    actual_mellin_exterior_tail_envelope_of_D7 (q:=q) hp DP hDegree HS c ell hFar
  let Q := Ioi T
  let μ := volume.restrict Q
  let E := physicalMellinOuterExponential a b u h R lam ε (q:ℝ) χ ell
  let N := physicalMellinOuterModelInv a b d χ
  let P (z : ℂ) := (kernelPolynomial c).eval z/E z
  let Z (s : ℝ) := physicalMellinTailPoint a b σ 0 s
  have hZ : Continuous Z := by unfold Z physicalMellinTailPoint cartPoint; fun_prop
  have hFactors (s : ℝ) (hs : 0<s) :
      ContinuousAt E (Z s) ∧ ContinuousAt N (Z s) ∧ ContinuousAt P (Z s) := by
    have hE : ContinuousAt E (Z s) :=
      physicalMellinOuterExponential_continuousAt_tail DP hσ hs HS.graph.graph_cont
        HS.graph.left_end HS.graph.right_end (fun y hy => (HS.graph.graph_value y hy).1) ell
    have hOff : Z s∉curvedCut b χ := by
      intro hK
      have H : |(Z s).im|≤b := abs_le.mpr hK.1
      have He : |(Z s).im|=b+s := physicalMellinTailPoint_abs_im DP.b_pos.le hs.le hσ
      rw [He] at H
      linarith only [H,hs]
    have hN : ContinuousAt N (Z s) :=
      (actual_mellin_outerModelInv_continuousAt_off_cut hd hρ HT HS hOff).1
    have hEne : E (Z s)≠0 := Complex.exp_ne_zero _
    have hP : ContinuousAt P (Z s) :=
      (kernelPolynomial c).differentiableAt.continuousAt.div hE hEne
    exact ⟨hE,hN,hP⟩
  have hQpos : Q⊆Ioi (0:ℝ) := fun _ hs => zero_lt_one.trans_le (hT.trans (mem_Ioi.mp hs).le)
  have hYm : AEStronglyMeasurable Y μ := hMeas.mono_measure (Measure.restrict_mono hQpos le_rfl)
  have hEZ : ContinuousOn (fun s => E (Z s)) Q := fun s hs =>
    ((hFactors s (hQpos hs)).1.comp hZ.continuousAt).continuousWithinAt
  have hPZ : ContinuousOn (fun s => P (Z s)) Q := fun s hs =>
    ((hFactors s (hQpos hs)).2.2.comp hZ.continuousAt).continuousWithinAt
  have hNZ (i j : Fin 2) : ContinuousOn (fun s => N (Z s) i j) Q := fun s hs =>
    ((physicalMatrixEntry_continuousAt (hFactors s (hQpos hs)).2.1 i j).comp
      hZ.continuousAt).continuousWithinAt
  have hMe (j : Fin 2) :
      AEStronglyMeasurable (fun s => P (Z s)*N (Z s) 0 j+Y s*(E (Z s)*N (Z s) 1 j)) μ :=
    (((hPZ.mul (hNZ 0 j)).aestronglyMeasurable measurableSet_Ioi).add
      (hYm.mul ((hEZ.mul (hNZ 1 j)).aestronglyMeasurable measurableSet_Ioi)))
  have hRm : AEStronglyMeasurable r μ := (hMe 0).prodMk (hMe 1)
  have hKpos : ∀ᶠ n in atTop, 0<k n :=
    hk.eventually (self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0))
  have hτ₀ : τ≠0 := by rcases hτ with rfl|rfl <;> norm_num
  have hx : ∀ᶠ n in atTop, -τ*k n≠0 :=
    hKpos.mono fun _ h => mul_ne_zero (neg_ne_zero.mpr hτ₀) h.ne'
  have hK₀ : Tendsto k atTop (𝓝 (0:ℝ)) := hk.mono_right nhdsWithin_le_nhds
  have hX₀ : Tendsto (fun n => -τ*k n) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using ((tendsto_const_nhds (x := -τ)).mul hK₀)
  have hLim : ∀ᵐ s ∂μ,
      Tendsto (fun n => physicalMellinExteriorRow q p a b u h R lam d ε χ c ell
        (physicalMellinTailPoint a b σ (-τ*k n) s)) atTop (𝓝 (r s)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQpos hY,
      ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=T))] with s hSY hs
    let z (n : ℕ) := physicalMellinTailPoint a b σ (-τ*k n) s
    have hZcont : Continuous (fun x : ℝ => physicalMellinTailPoint a b σ x s) := by
      unfold physicalMellinTailPoint cartPoint
      fun_prop
    have hz : Tendsto z atTop (𝓝 (Z s)) := (hZcont.tendsto (0:ℝ)).comp hX₀
    obtain ⟨hEc,hNc,hPc⟩ := hFactors s (hQpos hs)
    have hEAt := hEc.tendsto.comp hz
    have hPAt := hPc.tendsto.comp hz
    have hNAt (i j : Fin 2) := (physicalMatrixEntry_continuousAt hNc i j).tendsto.comp hz
    have he (j : Fin 2) :=
      (hPAt.mul (hNAt 0 j)).add (hSY.mul (hEAt.mul (hNAt 1 j)))
    have hBoth := (he 0).prodMk_nhds (he 1)
    change Tendsto (fun n => physicalMellinExteriorRowWithY₂ q p a b u h R lam d ε χ c ell
      (z n) (physicalMellinY₂ q p a b d ε χ c (z n))) atTop (𝓝 (r s)) at hBoth
    simpa only [physicalMellinExteriorRowWithY₂_eq_literal] using hBoth
  have hL := actual_mellin_exterior_tail_memLp_of_ae_normal_limit c ell
    (zero_lt_one.trans_le hT) (hEnv σ hσ) (fun n => -τ*k n) hx r hRm hLim
  exact ⟨T,hT,hRm,hLim,hL.1,hL.2⟩

end

#print axioms Nuttall.DeficitI.physicalMellinExteriorRowWithY₂_eq_literal
#print axioms Nuttall.DeficitI.actual_mellin_exterior_tail_memLp_of_Y₂_sequence

end Nuttall.DeficitI
