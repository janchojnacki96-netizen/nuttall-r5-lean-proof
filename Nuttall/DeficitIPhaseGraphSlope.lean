import Nuttall.DeficitIDeformationDensity
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Nuttall.DeficitI.PhaseGraphSlope

open Complex Set MeasureTheory
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.DeformationDensity
open scoped Interval

noncomputable section

/-! Block 1: the actual phase multiplier. -/

def phaseDenom (u h : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  ((1-t)*(u+h*t) : ℝ) + (t : ℂ)*w

def phaseM (u h R ε : ℝ) (w : ℂ) : ℂ :=
  ((2/R : ℝ) : ℂ)*w⁻¹ +
    (ε : ℂ) *
      (∫ t in (0:ℝ)..1, (phaseDenom u h w t)⁻¹)

theorem phaseM_signs
    {u h R ε : ℝ} {w : ℂ}
    (hu : 0 < u)
    (hh : 0 ≤ h)
    (hR : 0 < R)
    (he : 0 ≤ ε)
    (hw : 0 < w.re) :
    0 < (phaseM u h R ε w).re ∧
      w.im*(phaseM u h R ε w).im ≤ 0 := by

  let D := phaseDenom u h w

  have hDre (t : ℝ)
      (ht : t ∈ Icc (0:ℝ) 1) :
      0 < (D t).re := by
    change 0 < (phaseDenom u h w t).re
    simp only [phaseDenom, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    by_cases H : t = 0
    · simp [H, hu]
    · have hp : 0 < t :=
        lt_of_le_of_ne ht.1 (Ne.symm H)
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2)
          (add_nonneg hu.le
            (mul_nonneg hh ht.1)))
        (mul_pos hp hw)

  have hDim (t : ℝ) :
      (D t).im = t*w.im := by
    simp [D, phaseDenom, Complex.mul_im]

  have hD0 (t : ℝ)
      (ht : t ∈ Icc (0:ℝ) 1) :
      D t ≠ 0 := by
    intro H
    have H' := hDre t ht
    rw [H, Complex.zero_re] at H'
    exact (lt_irrefl _ H')

  have hc : ContinuousOn D (Icc (0:ℝ) 1) := by
    unfold D phaseDenom
    fun_prop

  have hi : IntervalIntegrable
      (fun t => (D t)⁻¹) volume 0 1 :=
    (hc.inv₀ hD0).intervalIntegrable_of_Icc
      (by norm_num)

  let J : ℂ := ∫ t in (0:ℝ)..1, (D t)⁻¹

  have hJre : J.re =
      ∫ t in (0:ℝ)..1, ((D t)⁻¹).re := by
    symm
    simpa only [J, Complex.reCLM_apply] using
      Complex.reCLM.intervalIntegral_comp_comm hi

  have hJim : J.im =
      ∫ t in (0:ℝ)..1, ((D t)⁻¹).im := by
    symm
    simpa only [J, Complex.imCLM_apply] using
      Complex.imCLM.intervalIntegral_comp_comm hi

  have hJR : 0 ≤ J.re := by
    rw [hJre]
    apply intervalIntegral.integral_nonneg
      (by norm_num)
    intro t ht
    rw [Complex.inv_re]
    exact div_nonneg
      (hDre t ht).le
      (Complex.normSq_nonneg _)

  have hJI : 0 ≤ (-w.im)*J.im := by
    rw [hJim, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_nonneg
      (by norm_num)
    intro t ht
    rw [Complex.inv_im, hDim, ← mul_div_assoc]
    apply div_nonneg
    · rw [show (-w.im)*(-(t*w.im)) =
        t*w.im^2 by ring]
      exact mul_nonneg ht.1 (sq_nonneg _)
    · exact Complex.normSq_nonneg _

  have hw0 : w ≠ 0 := by
    intro H
    rw [H, Complex.zero_re] at hw
    exact (lt_irrefl _ hw)

  have hwR : 0 < w⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos hw
      (Complex.normSq_pos.mpr hw0)

  have hwI : 0 ≤ (-w.im)*w⁻¹.im := by
    rw [Complex.inv_im, ← mul_div_assoc]
    exact div_nonneg
      (mul_self_nonneg _)
      (Complex.normSq_nonneg _)

  have hq : 0 < 2/R := by positivity

  change
    0 < (((2/R : ℝ) : ℂ)*w⁻¹ +
      (ε : ℂ)*J).re ∧
    w.im*(((2/R : ℝ) : ℂ)*w⁻¹ +
      (ε : ℂ)*J).im ≤ 0

  constructor
  · simp only [Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact add_pos_of_pos_of_nonneg
      (mul_pos hq hwR)
      (mul_nonneg he hJR)

  · simp only [Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    have H₁ := mul_nonneg hq.le hwI
    have H₂ := mul_nonneg he hJI
    nlinarith only [H₁, H₂]

/-- Positivity of the horizontal phase derivative,
derived rather than assumed. -/
theorem physical_phase_re_pos
    {a b u h R ε : ℝ} {w : ℂ}
    (ha : 0 ≤ a)
    (hx : a < w.re)
    (hy : w.im ∈ Ioo (-b) b)
    (hu : 0 < u)
    (hh : 0 ≤ h)
    (hR : 0 < R)
    (he : 0 ≤ ε) :
    0 < (stripRoot a b w *
      phaseM u h R ε w).re := by

  let T := stripRoot a b w
  let M := phaseM u h R ε w

  obtain ⟨hsq, hT⟩ :=
    stripRoot_data (a := a) hy

  obtain ⟨hM, hsign⟩ :=
    phaseM_signs hu hh hR he (ha.trans_lt hx)

  have H := congrArg Complex.im hsq
  simp only [radicand, pow_two,
    Complex.mul_im, Complex.add_im,
    Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im,
    sub_zero, mul_zero, zero_mul, add_zero] at H

  have hrel :
      T.re*T.im = (w.re-a)*w.im := by
    change (stripRoot a b w).re *
      (stripRoot a b w).im = _
    nlinarith only [H]

  have hprod :
      T.re*(T.im*M.im) =
        (w.re-a)*(w.im*M.im) := by
    calc
      _ = (T.re*T.im)*M.im := by ring
      _ = _ := by rw [hrel]; ring

  have hn : T.im*M.im ≤ 0 := by
    by_contra! H'
    have hp := mul_pos
      (show 0 < T.re from hT) H'
    rw [hprod] at hp
    exact (not_lt_of_ge
      (mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr hx.le) hsign)) hp

  change 0 < (T*M).re
  rw [Complex.mul_re]
  exact sub_pos.mpr
    (hn.trans_lt (mul_pos hT hM))

/-! Block 2: endpoint chart direction. -/

/-- The precise upper-chart angle yields a
vertical component of at least half the norm. -/
theorem endpoint_angle_bound
    {v : ℂ} {t : ℝ}
    (ht : t ∈ Icc 0 (Real.pi/3))
    (hv : v.im = -(t+Real.pi/2)) :
    ‖Complex.exp v‖/2 ≤
      |(Complex.exp v).im| := by

  have hc : 1/2 ≤ Real.cos t := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi
      ht.1 (by linarith [Real.pi_pos]) ht.2

  rw [Complex.norm_exp, Complex.exp_im,
    hv, Real.sin_neg, Real.sin_add_pi_div_two,
    abs_mul,
    abs_of_pos (Real.exp_pos _),
    abs_neg, abs_of_nonneg (by linarith)]

  nlinarith [
    mul_le_mul_of_nonneg_left hc
      (Real.exp_pos v.re).le]

/-- A quarter-norm derivative perturbation,
combined with the real-axis tangency condition,
gives the absolute graph slope bound 5. -/
theorem endpoint_chart_slope
    {L C : ℂ} {d : ℝ}
    (hL : 0 < ‖L‖)
    (hdir : ‖L‖/2 ≤ |L.im|)
    (hclose : ‖C-L‖ ≤ ‖L‖/4)
    (htan : (C*((d : ℂ)+Complex.I)).im = 0) :
    C ≠ 0 ∧ |d| ≤ 5 := by

  have him : |L.im| ≤ |C.im|+‖C-L‖ := by
    calc
      _ = |C.im+(L-C).im| := by
        rw [Complex.sub_im,
          show C.im+(L.im-C.im)=L.im by ring]
      _ ≤ |C.im|+|(L-C).im| := by
        simpa only [Real.norm_eq_abs] using
          norm_add_le C.im (L-C).im
      _ ≤ _ := by
        rw [norm_sub_rev C L]
        exact add_le_add le_rfl (Complex.abs_im_le_norm _)

  have hlow : ‖L‖/4 ≤ |C.im| := by
    linarith

  have hC0 : C ≠ 0 := by
    intro H
    simp [H] at hlow
    linarith

  have hnorm : ‖C‖ ≤ ‖L‖+‖C-L‖ := by
    calc
      ‖C‖ = ‖L+(C-L)‖ := by
        rw [show L+(C-L)=C by ring]
      _ ≤ _ := norm_add_le _ _

  have hup : |C.re| ≤ 5*‖L‖/4 :=
    (Complex.abs_re_le_norm C).trans
      (by linarith)

  simp only [Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re,
    Complex.I_im, add_zero, zero_add,
    mul_one] at htan

  have H : d*C.im = -C.re := by
    linarith

  have HA := congrArg abs H
  rw [abs_mul, abs_neg] at HA

  refine ⟨hC0, ?_⟩
  apply (mul_le_mul_iff_left₀
    (show 0 < ‖L‖/4 by positivity)).mp

  calc
    |d| * (‖L‖/4) ≤ |d| * |C.im| :=
      mul_le_mul_of_nonneg_left hlow
        (abs_nonneg _)
    _ = |C.re| := HA
    _ ≤ 5*(‖L‖/4) := by linarith

/-! Block 3: compact middle and uniform gluing. -/

/-- A genuine positive real-part minimum is
used on the compact middle.
No assertion is made at the branch endpoints. -/
theorem compact_phase_sector
    {ι : Type*} [TopologicalSpace ι]
    {S : Set ι} {A : ι → ℂ}
    (hS : IsCompact S)
    (hc : ContinuousOn A S)
    (hp : ∀ z ∈ S, 0 < (A z).re) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ S, |(A z).im| ≤ B*(A z).re := by

  by_cases hn : S.Nonempty

  · obtain ⟨p, hpS, hmin⟩ :=
      hS.exists_isMinOn hn
        (Complex.continuous_re.comp_continuousOn'
          hc)

    obtain ⟨q, hqS, hmax⟩ :=
      hS.exists_isMaxOn hn hc.norm

    let m := (A p).re
    let N := ‖A q‖

    have hm : 0 < m := hp p hpS
    have hN : 0 ≤ N := norm_nonneg _

    refine ⟨N/m, div_nonneg hN hm.le, ?_⟩
    intro z hz

    have hl : m ≤ (A z).re :=
      isMinOn_iff.mp hmin z hz

    have hu : ‖A z‖ ≤ N :=
      isMaxOn_iff.mp hmax z hz

    calc
      _ ≤ ‖A z‖ := Complex.abs_im_le_norm _
      _ ≤ N := hu
      _ = (N/m)*m := by
        field_simp [hm.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hl
        (div_nonneg hN hm.le)

  · refine ⟨0, le_rfl, ?_⟩
    intro z hz
    exact (hn ⟨z,hz⟩).elim

/-- Uniform slope from the actual phase-sector
certificate on the middle and chart certificates
at the endpoints.

This is a geometric adapter, not yet the
construction of the physical D5 graph. -/
theorem uniform_slope_of_cover
    {ι : Type*} [TopologicalSpace ι]
    {S middle : Set ι}
    {A : ι → ℂ} {d : ι → ℝ}
    (hcompact : IsCompact middle)
    (hcont : ContinuousOn A middle)
    (hpos : ∀ z ∈ middle, 0 < (A z).re)
    (hchain : ∀ z ∈ middle,
      d z*(A z).re = (A z).im)
    (hcover : ∀ z ∈ S,
      z ∈ middle ∨
      ∃ L C : ℂ,
        0 < ‖L‖ ∧
        ‖L‖/2 ≤ |L.im| ∧
        ‖C-L‖ ≤ ‖L‖/4 ∧
        (C*((d z : ℂ)+Complex.I)).im = 0) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ S, |d z| ≤ B := by

  obtain ⟨B,hB,hsector⟩ :=
    compact_phase_sector
      hcompact hcont hpos

  refine ⟨max B 5, hB.trans
    (le_max_left _ _), ?_⟩

  intro z hz
  rcases hcover z hz with hm | hend

  · exact (phase_graph_slope_bound
      (hpos z hm)
      (hchain z hm)
      (hsector z hm)).trans
        (le_max_left _ _)

  · obtain ⟨L,C,hL,hdir,hclose,htan⟩ :=
      hend
    exact (endpoint_chart_slope
      hL hdir hclose htan).2.trans
        (le_max_right _ _)

#print axioms phaseM_signs
#print axioms physical_phase_re_pos
#print axioms endpoint_angle_bound
#print axioms endpoint_chart_slope
#print axioms compact_phase_sector
#print axioms uniform_slope_of_cover

end

end Nuttall.DeficitI.PhaseGraphSlope

