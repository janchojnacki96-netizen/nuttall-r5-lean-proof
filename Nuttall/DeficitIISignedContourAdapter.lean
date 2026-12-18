import Nuttall.DeficitIITuningParameterGuards
import Nuttall.DeficitIIAdjacentSaddle
import Nuttall.DeficitIPhysicalMomentSourceGeometry
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedGraphComplement
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.RightStripBoundary
open Nuttall.DeficitI.RightStripGlobalGraph
open Nuttall.DeficitI.RightStripGlobalGraphEnds
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- A16 cubic band implies the generalized B5 budget. -/
theorem a17_vertical_budget
    {a C ε : ℝ}
    (he : 0 < ε)
    (ha : |a| ≤ C*ε^3)
    (hsmall : 384*C*ε^2 ≤ 1) :
    384*|a| ≤ ε := by
  have H :=
    mul_le_mul_of_nonneg_left
      ha (by norm_num : (0:ℝ) ≤ 384)
  have H' :=
    mul_le_mul_of_nonneg_right hsmall he.le
  nlinarith only [H,H']

/-- Common scalar threshold on every A15 tuning window.
    T is a fixed geometric enlargement of rho = epsilon^8. -/
theorem eventually_a17_window_guards
    (t₀ M C T δ : ℝ)
    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hC : 0 ≤ C)
    (hT : 0 < T)
    (hδ : 0 < δ) :
    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (ec ε : ℝ),
      let ε₀ := tempoPhysicalEps q hq t₀
      |ec-ε₀| ≤ M*ε₀^3 →
      ε ∈ Icc (ec-10/(q:ℝ)) (ec+10/(q:ℝ)) →
      let d := 4*(q:ℝ)*ε
      0 < ε ∧
      ε ≤ 1/100 ∧
      0 < d ∧
      384*C*ε^2 ≤ 1 ∧
      T*ε^8 ≤ δ/2 ∧
      2*(C*ε^3+T*ε^8) ≤ δ/2 ∧
      144 ≤ d*(δ/2) := by

  let σ : ℝ :=
    min (1/100)
      (min (1/(384*(C+1)))
        (δ/(4*(C+T))))

  have hσ : 0 < σ := by
    dsimp only [σ]
    exact lt_min (by norm_num)
      (lt_min (by positivity) (by positivity))

  filter_upwards [
    eventually_tempo_tuning_parameter_guards
      t₀ M 128 1 (1/2)
      ht₀ hM (by norm_num)
      (by norm_num) (by norm_num),
    eventually_tempo_physicalEps_small
      t₀ (half_pos hσ),
    eventually_mellin_quartic_buffer
      (72/δ) (by positivity)]
    with q H15 Hsmall Hquartic

  intro hq ec ε ε₀ hcenter hwin d

  obtain ⟨he,ht,_,_,_,_,hupper,hE,_⟩ :=
    H15 hq ec ε hcenter hwin

  have he₀ := tempo_physicalEps_pos q hq t₀

  have hratio :=
    (div_le_iff₀ he₀).mp hupper

  have hs : ε ≤ σ := by
    have H := Hsmall hq
    linarith only [hratio,H,hσ]

  have he100 : ε ≤ 1/100 :=
    hs.trans (min_le_left _ _)

  have he1 : ε ≤ 1 := by linarith

  have hb :
      ε ≤ 1/(384*(C+1)) :=
    hs.trans
      ((min_le_right _ _).trans
        (min_le_left _ _))

  have hr :
      ε ≤ δ/(4*(C+T)) :=
    hs.trans
      ((min_le_right _ _).trans
        (min_le_right _ _))

  have hp (n : ℕ) : ε^(n+1) ≤ ε := by
    rw [pow_succ]
    calc
      _ ≤ (1:ℝ)^n*ε :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ he.le he1 n)
          he.le
      _ = _ := by simp

  have hb' :=
    (le_div_iff₀
      (show 0 < 384*(C+1) by positivity)).mp hb

  have hBudget : 384*C*ε^2 ≤ 1 := by
    have H :=
      mul_le_mul_of_nonneg_left
        (hp 1) (show 0 ≤ 384*C by positivity)
    nlinarith only [H,hb',he.le]

  have hr' :=
    (le_div_iff₀
      (show 0 < 4*(C+T) by positivity)).mp hr

  have hSum :=
    add_le_add
      (mul_le_mul_of_nonneg_left (hp 2) hC)
      (mul_le_mul_of_nonneg_left (hp 7) hT.le)

  have hRoom :
      2*(C*ε^3+T*ε^8) ≤ δ/2 := by
    norm_num at hSum
    nlinarith only [hSum,hr']

  have hRadius : T*ε^8 ≤ δ/2 := by
    nlinarith only [
      hRoom,hδ.le,
      mul_nonneg hC (pow_nonneg he.le 3)]

  let t := tempoPhysicalTime q ε

  have hX : 0 < Real.pi*Real.exp (4*t) :=
    mul_pos Real.pi_pos (Real.exp_pos _)

  have hExp : 1 ≤ Real.exp (4*t) := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    linarith only [show 0 < t from ht]

  have hπ : Real.pi ≤ Real.pi*Real.exp (4*t) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left
        hExp Real.pi_pos.le

  have hbuf : 72/δ ≤ (q:ℝ)*ε^4 := by
    have H := Hquartic hq hX hπ
    change 72/δ ≤
      (q:ℝ)*(tempoCommonEps q hq t)^4 at H
    simpa only [
      show tempoCommonEps q hq t = ε from hE]
      using H

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have hscaled :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (hp 3) hqR.le) hδ.le

  have hbuf' := (div_le_iff₀ hδ).mp hbuf

  have hd : 0 < d := by
    dsimp only [d]
    positivity

  refine ⟨he,he100,hd,hBudget,hRadius,hRoom,?_⟩

  dsimp only [d]
  norm_num at hscaled
  nlinarith only [hscaled,hbuf']

/-- The literal Part I coordinate has the correct horizontal
    range even for negative a. This does not assert continuity
    or that the selected zero exists. -/
theorem a17_closed_coordinate_mem
    {a b u h R lam ε X y : ℝ}
    (hX : a ≤ X) :
    closedZeroCoordinate a b u h R lam ε X y
      ∈ Icc a X := by

  classical

  by_cases hy : y = -b ∨ y = b

  · rw [closedZeroCoordinate,if_pos hy]
    exact ⟨le_rfl,hX⟩

  · by_cases H :
      ∃ x ∈ Ioo a X,
        boundaryRePhase a b u h R lam ε x y = 0

    · rw [closedZeroCoordinate,if_neg hy,
        zeroCoordinate,dif_pos H]
      exact Ioo_subset_Icc_self H.choose_spec.1

    · rw [closedZeroCoordinate,if_neg hy,
        zeroCoordinate,dif_neg H]
      exact ⟨le_rfl,hX⟩

/-- Transfer the central clearance from the reference
    a = 0 geometry of Part I. -/
theorem a17_center_from_reference
    {b₀ δ₀ Kmax : ℝ}
    {χ₀ χ : ℝ → ℝ}
    (G : PhysicalCutGeometry
      0 δ₀ Kmax (curvedCut b₀ χ₀))
    (hb₀ : 0 ≤ b₀)
    (hNear : |χ 0-χ₀ 0| ≤ δ₀/2) :
    δ₀/2 ≤ χ 0 := by

  have hz : cartPoint (χ₀ 0) 0 ∈ curvedCut b₀ χ₀ := by
    change
      (cartPoint (χ₀ 0) 0).im ∈ Icc (-b₀) b₀ ∧
      (cartPoint (χ₀ 0) 0).re =
        χ₀ (cartPoint (χ₀ 0) 0).im
    rw [cartPoint_re,cartPoint_im]
    exact ⟨⟨by linarith,hb₀⟩,rfl⟩

  obtain ⟨hr,hn,_⟩ := G.pointwise _ hz
  rw [cartPoint_re] at hr

  have hnorm :
      ‖cartPoint (χ₀ 0) 0‖ = χ₀ 0 := by
    simpa [cartPoint] using Complex.norm_of_nonneg hr

  rw [hnorm] at hn
  linarith only [hn,(abs_le.mp hNear).1]

/-- Construct the required geometric receipt from the
    literal signed graph, not from an assumed cut geometry.

    Only continuity, a positive central sample and a
    one-point Lipschitz estimate remain as graph inputs. -/
theorem a17_actual_signed_cut_geometry
    {a b u h R lam ε X B L s δ : ℝ}
    (hb : 0 ≤ b)
    (hB : b ≤ B)
    (ha : |a| ≤ X)
    (hL : 0 ≤ L)
    (hδ : 0 < δ)
    (hscale : (1+L)*δ ≤ s) :
    let χ :=
      closedZeroCoordinate a b u h R lam ε X
    ContinuousOn χ (Icc (-b) b) →
    s ≤ χ 0 →
    (∀ y ∈ Icc (-b) b,
      |χ 0-χ y| ≤ L*|y|) →
    PhysicalCutGeometry a δ (X+B)
      (curvedCut b χ) := by

  intro χ hc h0 hLip

  refine ⟨?_,?_,?_⟩

  · rw [curvedCut_eq_horizontalGraph]
    exact isCompact_horizontalGraph hc

  · refine ⟨cartPoint (χ 0) 0,?_⟩
    change
      (cartPoint (χ 0) 0).im ∈ Icc (-b) b ∧
      (cartPoint (χ 0) 0).re =
        χ (cartPoint (χ 0) 0).im
    rw [cartPoint_re,cartPoint_im]
    exact ⟨⟨by linarith,hb⟩,rfl⟩

  · intro w hw

    change
      w.im ∈ Icc (-b) b ∧
      w.re = χ w.im at hw

    have hr : χ w.im ∈ Icc a X := by
      exact a17_closed_coordinate_mem
        ((le_abs_self a).trans ha)

    have hre : a ≤ w.re := by
      rw [hw.2]
      exact hr.1

    have hdiff :
        χ 0-χ w.im ≤ L*|w.im| :=
      (le_abs_self _).trans (hLip _ hw.1)

    have him :=
      mul_le_mul_of_nonneg_left
        (Complex.abs_im_le_norm w) hL

    have hnorm :
        (1+L)*δ ≤ (1+L)*‖w‖ := by
      nlinarith only [
        hscale,h0,hdiff,him,
        Complex.re_le_norm w,hw.2]

    have hlo : δ ≤ ‖w‖ :=
      by
        by_contra! hlt
        have hs := mul_lt_mul_of_pos_left hlt (show 0 < 1+L by linarith)
        nlinarith only [hs, hnorm]

    have hreAbs : |w.re| ≤ X := by
      apply abs_le.mpr
      constructor
      · linarith only [neg_abs_le a,ha,hre]
      · rw [hw.2]
        exact hr.2

    have hhi : ‖w‖ ≤ X+B :=
      (Complex.norm_le_abs_re_add_abs_im w).trans
        (add_le_add hreAbs
          ((abs_le.mpr hw.1).trans hB))

    exact ⟨hre,hlo,hhi⟩

/-- The logarithm domain covers the compact physical cut,
    both complete vertical rays, and their closed
    T * epsilon^8 neighborhoods.

    No Dirichlet series and no nonsingularity assumption. -/
theorem a17_firstMode_domains
    {a b d C ε T δ Kmax : ℝ}
    {χ : ℝ → ℝ}
    (G : PhysicalCutGeometry
      a δ Kmax (curvedCut b χ))
    (hends : χ (-b) = a ∧ χ b = a)
    (hδb : δ ≤ b)
    (hd : 0 < d)
    (he : 0 < ε)
    (hT : 0 < T)
    (ha : |a| ≤ C*ε^3)
    (hRadius : T*ε^8 ≤ δ/2)
    (hRoom : 2*(C*ε^3+T*ε^8) ≤ δ/2)
    (hLarge : 144 ≤ d*(δ/2)) :
    physicalCutTube (curvedCut b χ) (T*ε^8)
      ⊆ firstModeLogDomain d ∧
    ∀ z ∈ range (physicalMomentPoint a b χ),
      ∀ w ∈ closedBall z (T*ε^8),
        w ∈ firstModeLogDomain d := by

  refine ⟨?_,?_⟩

  · exact
      (firstModeLogDomain_on_cubic_tube
        G hd he hT ha
        (show δ/2 ≤ δ-T*ε^8 by linarith)
        hRoom hLarge).2

  · intro z hz w hw

    rw [physicalMomentPoint_range_eq hends] at hz

    have hZ : a ≤ z.re ∧ δ ≤ ‖z‖ := by
      rcases hz with hz | hz

      · exact
          ⟨(G.pointwise z hz).1,
           (G.pointwise z hz).2.1⟩

      · have hy : b ≤ |z.im| := by
          rcases hz.2 with h | h
          · linarith only [h,neg_abs_le z.im]
          · exact h.trans (le_abs_self _)

        exact
          ⟨le_of_eq hz.1.symm,
           hδb.trans
             (hy.trans (Complex.abs_im_le_norm z))⟩

    have hwz : ‖w-z‖ ≤ T*ε^8 := by
      simpa only [dist_eq_norm] using
        mem_closedBall.mp hw

    have hRe : z.re-w.re ≤ ‖w-z‖ := by
      rw [← Complex.sub_re,norm_sub_rev w z]
      exact Complex.re_le_norm _

    have hNorm := norm_sub_norm_le z w
    rw [norm_sub_rev z w] at hNorm

    exact firstModeLogDomain_of_cubic_clearance
      (M := T) (δ := δ/2)
      hd ha
      (by linarith only [hZ.1,hRe,hwz])
      (by linarith only [hZ.2,hNorm,hwz,hRadius])
      hRoom hLarge

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.a17_vertical_budget
#print axioms Nuttall.DeficitII.eventually_a17_window_guards
#print axioms Nuttall.DeficitII.a17_closed_coordinate_mem
#print axioms Nuttall.DeficitII.a17_center_from_reference
#print axioms Nuttall.DeficitII.a17_actual_signed_cut_geometry
#print axioms Nuttall.DeficitII.a17_firstMode_domains
