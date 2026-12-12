import Nuttall.DeficitIComplexActualMellinExteriorRow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Far tails of the two actual vertical rays. The offset is only
used to approach a bank; it does not move the D1 source. -/
namespace Nuttall.DeficitI

open Complex Set Filter Bornology MeasureTheory
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.OuterLog
open scoped Topology ENNReal

noncomputable section

set_option autoImplicit false

/-- s is positive arclength out from either of the two ray tips,
while x is the actual horizontal normal offset. -/
def physicalMellinTailPoint (a b σ x s : ℝ) : ℂ :=
  cartPoint (a+x) (σ*(b+s))

/-- Both rays have height magnitude b+s in the outward parameter. -/
theorem physicalMellinTailPoint_abs_im {a b σ x s : ℝ}
    (hb : 0≤b) (hs : 0 ≤ s) (hσ : σ=1 ∨ σ= -1) :
    |(physicalMellinTailPoint a b σ x s).im|=b+s := by
  rw [physicalMellinTailPoint,cartPoint_im]
  rcases hσ with hσ|hσ
  · rw [hσ,one_mul,abs_of_nonneg (add_nonneg hb hs)]
  · rw [hσ,neg_one_mul,abs_neg,abs_of_nonneg (add_nonneg hb hs)]

/-- Actual normal approach points with nonzero displacement are off
both the literal graph and its two unchanged vertical tails. -/
theorem physicalMellinTailPoint_not_mem_source
    {a b σ x s : ℝ} {χ : ℝ→ℝ} (hb : 0≤b) (hs : 0<s)
    (hσ : σ=1 ∨ σ= -1) (hx : x≠0)
    (hEnds : χ (-b)=a ∧ χ b=a) :
    physicalMellinTailPoint a b σ x s∉range (physicalMomentPoint a b χ) := by
  rw [physicalMomentPoint_range_eq hEnds]
  intro h
  rcases h with hc|hr
  · have him : |(physicalMellinTailPoint a b σ x s).im|≤b := abs_le.mpr hc.1
    rw [physicalMellinTailPoint_abs_im hb hs.le hσ] at him
    linarith only [hs,him]
  · have he : (physicalMellinTailPoint a b σ x s).re=a := hr.1
    rw [physicalMellinTailPoint,cartPoint_re] at he
    exact hx (by linarith only [he])

/-- The same D7 row gives a common inverse-arclength envelope on
both ends, on either bank and at every nonzero normal displacement.
This is an off-source bound, not a value assigned to the row on
its Cauchy source. -/
theorem actual_mellin_exterior_tail_envelope_of_D7
    {q p : ℕ} (hp : 0<p) {a b u h R lam d ε Xr L η B G : ℝ}
    {χ : ℝ→ℝ} {U V W : Set ℂ} (DP : PhaseData a b u h R lam ε)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    (c : Fin p → ℂ) (ell : ℂ)
    (hFar : ∃ RF KF : ℝ, 0<RF ∧ 0≤KF ∧
      ∀ w : ℂ, RF≤‖w‖ → w∉range (physicalMomentPoint a b χ) →
        ‖physicalMellinY₂ q p a b d ε χ c w‖≤KF/‖w‖^(p+1)) :
    ∃ C T : ℝ, 0≤C ∧ 1≤T ∧
      ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∀ s>T, ∀ x≠0,
        let F := physicalMellinExteriorRow q p a b u h R lam d ε χ c ell
          (physicalMellinTailPoint a b σ x s)
        ‖F.1‖≤C/s ∧ ‖F.2‖≤C/s := by
  obtain ⟨C,hC,hR⟩ := actual_mellin_exteriorRow_decay_of_D7 (q:=q) hp DP hDegree HS c ell hFar
  rw [← Metric.cobounded_eq_cocompact] at hR
  obtain ⟨r,_,hr⟩ := (Metric.hasBasis_cobounded_compl_ball (0:ℂ)).eventually_iff.mp hR
  refine ⟨C,max 1 r,hC,le_max_left _ _,?_⟩
  intro σ hσ s hs x hx F
  let w := physicalMellinTailPoint a b σ x s
  have hPos : 0<s := zero_lt_one.trans_le ((le_max_left (1:ℝ) r).trans hs.le)
  have hNorm : s≤‖w‖ := by
    have H := Complex.abs_im_le_norm w
    have he : |w.im|=b+s := physicalMellinTailPoint_abs_im DP.b_pos.le hPos.le hσ
    rw [he] at H
    linarith only [H,DP.b_pos]
  have hLarge : w ∈ (Metric.ball (0:ℂ) r)ᶜ := by
    rw [Set.mem_compl_iff,Metric.mem_ball,dist_zero_right,not_lt]
    exact (le_max_right _ _).trans (hs.le.trans hNorm)
  obtain ⟨h₁,h₂⟩ := hr hLarge (physicalMellinTailPoint_not_mem_source
    DP.b_pos.le hPos hσ hx ⟨HS.graph.left_end,HS.graph.right_end⟩)
  have hle : C/‖w‖≤C/s := div_le_div_of_nonneg_left hC hPos hNorm
  exact ⟨h₁.trans hle,h₂.trans hle⟩

theorem physicalMellin_inv_tail_memLp (C : ℝ) {T : ℝ} (hT : 0<T) :
    MemLp (fun s : ℝ => C/s) 2 (volume.restrict (Ioi T)) := by
  have hm : Measurable (fun s : ℝ => C/s) := measurable_const.div measurable_id
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  have hrpow : IntegrableOn (fun s : ℝ => C^2*s^(-2:ℝ)) (Ioi T) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hT).const_mul (C^2)
  refine IntegrableOn.congr_fun hrpow ?_ measurableSet_Ioi
  intro s hs
  have hs₀ : 0 ≤ s := hT.le.trans (mem_Ioi.mp hs).le
  change C^2*s^(-2:ℝ) = (C/s)^2
  rw [show (-2:ℝ) = -(2:ℝ) by norm_num,Real.rpow_neg hs₀,Real.rpow_two,div_pow,div_eq_mul_inv]

/-- Any genuine a.e. normal bank limit of the literal exterior row
is L² on the far ray. One may use the subsequence from a strong
trace theorem. Existence of the actual limit and measurable
representative are explicit inputs; no tip regularity is asserted. -/
theorem actual_mellin_exterior_tail_memLp_of_ae_normal_limit
    {q p : ℕ} {a b u h R lam d ε σ C T : ℝ} {χ : ℝ→ℝ}
    (c : Fin p → ℂ) (ell : ℂ) (hT : 0<T)
    (hEnv : ∀ s>T, ∀ x≠0,
      let F := physicalMellinExteriorRow q p a b u h R lam d ε χ c ell
        (physicalMellinTailPoint a b σ x s)
      ‖F.1‖≤C/s ∧ ‖F.2‖≤C/s)
    (x : ℕ→ℝ) (hx : ∀ᶠ n in atTop, x n≠0)
    (v : ℝ → ℂ × ℂ) (hv : AEStronglyMeasurable v (volume.restrict (Ioi T)))
    (hLim : ∀ᵐ s ∂(volume.restrict (Ioi T)), Tendsto
      (fun n => physicalMellinExteriorRow q p a b u h R lam d ε χ c ell
        (physicalMellinTailPoint a b σ (x n) s)) atTop (𝓝 (v s))) :
    MemLp (fun s => (v s).1) 2 (volume.restrict (Ioi T)) ∧
    MemLp (fun s => (v s).2) 2 (volume.restrict (Ioi T)) := by
  have hE : ∀ᵐ s ∂(volume.restrict (Ioi T)), ‖(v s).1‖≤C/s ∧ ‖(v s).2‖≤C/s := by
    filter_upwards [hLim,ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=T))] with s hS hs
    constructor
    · apply le_of_tendsto ((continuous_norm.tendsto ((v s).1)).comp
        ((continuous_fst.tendsto (v s)).comp hS))
      exact hx.mono (fun n hn => (hEnv s hs (x n) hn).1)
    · apply le_of_tendsto ((continuous_norm.tendsto ((v s).2)).comp
        ((continuous_snd.tendsto (v s)).comp hS))
      exact hx.mono (fun n hn => (hEnv s hs (x n) hn).2)
  have hM := physicalMellin_inv_tail_memLp C hT
  exact ⟨hM.mono' (continuous_fst.comp_aestronglyMeasurable hv) (hE.mono fun _ h => h.1),
    hM.mono' (continuous_snd.comp_aestronglyMeasurable hv) (hE.mono fun _ h => h.2)⟩

end

#print axioms Nuttall.DeficitI.physicalMellinTailPoint_not_mem_source
#print axioms Nuttall.DeficitI.actual_mellin_exterior_tail_envelope_of_D7
#print axioms Nuttall.DeficitI.actual_mellin_exterior_tail_memLp_of_ae_normal_limit

end Nuttall.DeficitI
