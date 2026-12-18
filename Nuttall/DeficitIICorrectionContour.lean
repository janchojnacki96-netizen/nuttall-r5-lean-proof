import Nuttall.DeficitIIDirichletDomain
import Nuttall.DeficitIPhysicalCutClearance
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.PhysicalCutClearance
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- Projection of the imaginary coordinate onto
    the height interval of the compact cut. -/
def correctionHeight (b y : ℝ) : ℝ :=
  max (-b) (min b y)

theorem correctionHeight_mem
    {b : ℝ} (hb : 0 ≤ b) (y : ℝ) :
    correctionHeight b y ∈ Icc (-b) b := by
  unfold correctionHeight
  exact
    ⟨le_max_left _ _,
     max_le (by linarith) (min_le_left _ _)⟩

theorem correctionHeight_eq
    {b y : ℝ}
    (hy : y ∈ Icc (-b) b) :
    correctionHeight b y = y := by
  unfold correctionHeight
  rw [min_eq_right hy.2, max_eq_right hy.1]

theorem correctionHeight_lipschitz
    (b : ℝ) :
    LipschitzWith 1 (correctionHeight b) := by
  unfold correctionHeight
  exact
    ((LipschitzWith.id.const_min b).const_max (-b))

theorem correctionHeight_abs_sub_le
    (b y z : ℝ) :
    |correctionHeight b y -
        correctionHeight b z| ≤ |y-z| := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul]
    using
      (correctionHeight_lipschitz b).dist_le_mul y z

/-- The horizontal coordinate of the correction
    contour, in its globally clipped form. -/
def correctionX
    (b xstar ε : ℝ)
    (χ : ℝ → ℝ) (y : ℝ) : ℝ :=
  max xstar (χ (correctionHeight b y)+ε^6)

def correctionPoint
    (b xstar ε : ℝ)
    (χ : ℝ → ℝ) (y : ℝ) : ℂ :=
  cartPoint (correctionX b xstar ε χ y) y

def correctionContour
    (b xstar ε : ℝ)
    (χ : ℝ → ℝ) : Set ℂ :=
  Set.range (correctionPoint b xstar ε χ)

/-- The clipped representation is exactly the
    piecewise contour of Tempo section 6,
    provided both endpoints have sufficient room. -/
theorem correctionX_eq_tempo
    {b xstar ε : ℝ} {χ : ℝ → ℝ}
    (hb : 0 ≤ b)
    (hlo : χ (-b)+ε^6 ≤ xstar)
    (hhi : χ b+ε^6 ≤ xstar)
    (y : ℝ) :
    correctionX b xstar ε χ y =
      if |y| ≤ b then
        max xstar (χ y+ε^6)
      else xstar := by

  by_cases hy : |y| ≤ b

  · rw [if_pos hy, correctionX,
      correctionHeight_eq (abs_le.mp hy)]

  · rw [if_neg hy]

    by_cases hleft : y < -b

    · have hclip :
          correctionHeight b y = -b := by
        unfold correctionHeight
        exact max_eq_left
          ((min_le_right b y).trans hleft.le)

      rw [correctionX, hclip, max_eq_left hlo]

    · have hright : b < y := by
        by_contra! H
        exact hy
          (abs_le.mpr
            ⟨le_of_not_gt hleft, H⟩)

      have hclip :
          correctionHeight b y = b := by
        unfold correctionHeight
        rw [min_eq_left hright.le,
          max_eq_right (by linarith)]

      rw [correctionX, hclip, max_eq_left hhi]

/-- A cubic displacement from the original
    endpoint absorbs the sixth-order buffer. -/
theorem correction_endpoint_room
    {a xstar ε κ : ℝ} {b : ℝ}
    {χ : ℝ → ℝ}
    (he : 0 < ε)
    (hsmall : ε^3 ≤ κ)
    (hmove : κ*ε^3 ≤ xstar-a)
    (hlo : χ (-b) = a)
    (hhi : χ b = a) :
    χ (-b)+ε^6 ≤ xstar ∧
      χ b+ε^6 ≤ xstar := by

  have h6 : ε^6 ≤ κ*ε^3 := by
    calc
      _ = ε^3*ε^3 := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          hsmall (by positivity)

  rw [hlo, hhi]
  exact ⟨by linarith, by linarith⟩

private theorem abs_max_const_sub_le
    (c x y : ℝ) :
    |max c x-max c y| ≤ |x-y| := by

  have H : LipschitzWith 1
      (fun z : ℝ => max c z) :=
    LipschitzWith.id.const_max c

  simpa only [Real.dist_eq, NNReal.coe_one, one_mul]
    using H.dist_le_mul x y

/-- No slope increase is introduced by the
    clipping or the maximum defining Gamma. -/
theorem correctionX_lipschitz
    {b xstar ε L : ℝ} {χ : ℝ → ℝ}
    (hb : 0 ≤ b)
    (hL : 0 ≤ L)
    (hχ : ∀ u ∈ Icc (-b) b,
      ∀ v ∈ Icc (-b) b,
        |χ u-χ v| ≤ L*|u-v|)
    (y z : ℝ) :
    |correctionX b xstar ε χ y -
        correctionX b xstar ε χ z|
      ≤ L*|y-z| := by

  unfold correctionX

  calc
    _ ≤
      |(χ (correctionHeight b y)+ε^6) -
        (χ (correctionHeight b z)+ε^6)| :=
      abs_max_const_sub_le _ _ _

    _ = |χ (correctionHeight b y) -
          χ (correctionHeight b z)| := by
      congr 1 <;> ring

    _ ≤ L*|correctionHeight b y -
          correctionHeight b z| :=
      hχ _ (correctionHeight_mem hb y)
        _ (correctionHeight_mem hb z)

    _ ≤ L*|y-z| :=
      mul_le_mul_of_nonneg_left
        (correctionHeight_abs_sub_le b y z) hL

theorem correctionPoint_re_lower
    (b xstar ε : ℝ)
    (χ : ℝ → ℝ) (y : ℝ) :
    xstar ≤ (correctionPoint b xstar ε χ y).re := by
  rw [correctionPoint, cartPoint_re]
  exact le_max_left _ _

/-- Uniform separation from every point of the
    compact physical cut, at every real height.

    In particular, y need not belong to [-b,b]. -/
theorem correctionPoint_cut_separation
    {b xstar ε L : ℝ} {χ : ℝ → ℝ}
    (hb : 0 ≤ b)
    (hL : 0 ≤ L)
    (hχ : ∀ u ∈ Icc (-b) b,
      ∀ v ∈ Icc (-b) b,
        |χ u-χ v| ≤ L*|u-v|)
    (y : ℝ) {z : ℂ}
    (hz : z ∈ curvedCut b χ) :
    ε^6/(1+L) ≤
      ‖correctionPoint b xstar ε χ y-z‖ := by

  let w := correctionPoint b xstar ε χ y
  let k := correctionHeight b y

  change z.im ∈ Icc (-b) b ∧
    z.re = χ z.im at hz

  have hk : k ∈ Icc (-b) b :=
    correctionHeight_mem hb y

  have hproj : |z.im-k| ≤ |z.im-y| := by
    have H :=
      correctionHeight_abs_sub_le b z.im y
    rw [correctionHeight_eq hz.1] at H
    exact H

  have hχdiff :
      χ z.im-χ k ≤ L*|z.im-k| :=
    (le_abs_self _).trans
      (hχ z.im hz.1 k hk)

  have hgap :
      χ k+ε^6 ≤ w.re := by
    change χ k+ε^6 ≤
      (cartPoint
        (correctionX b xstar ε χ y) y).re
    rw [cartPoint_re]
    exact le_max_right _ _

  have hRe :
      (w-z).re = w.re-χ z.im := by
    rw [Complex.sub_re, hz.2]

  have hIm :
      (w-z).im = y-z.im := by
    simp [w, correctionPoint, Complex.sub_im]

  have hRbound :
      w.re-χ z.im ≤ ‖w-z‖ := by
    rw [← hRe]
    exact Complex.re_le_norm _

  have hIbound : |z.im-y| ≤ ‖w-z‖ := by
    rw [abs_sub_comm z.im y, ← hIm]
    exact Complex.abs_im_le_norm _

  have hLbound :
      L*|z.im-k| ≤ L*‖w-z‖ :=
    mul_le_mul_of_nonneg_left
      (hproj.trans hIbound) hL

  change ε^6/(1+L) ≤ ‖w-z‖

  apply (div_le_iff₀
    (show 0 < 1+L by linarith)).2

  nlinarith only
    [hgap, hχdiff, hRbound, hLbound]

/-- Distance from Gamma to the entire compact K. -/
theorem correctionPoint_infDist_cut
    {b xstar ε L : ℝ} {χ : ℝ → ℝ}
    (hb : 0 ≤ b)
    (hL : 0 ≤ L)
    (hχ : ∀ u ∈ Icc (-b) b,
      ∀ v ∈ Icc (-b) b,
        |χ u-χ v| ≤ L*|u-v|)
    (y : ℝ) :
    ε^6/(1+L) ≤
      infDist (correctionPoint b xstar ε χ y)
        (curvedCut b χ) := by

  have hzero : (0 : ℝ) ∈ Icc (-b) b :=
    ⟨by linarith, hb⟩

  have hK : (curvedCut b χ).Nonempty := by
    refine ⟨cartPoint (χ 0) 0, ?_⟩
    change
      (cartPoint (χ 0) 0).im ∈ Icc (-b) b ∧
      (cartPoint (χ 0) 0).re =
        χ (cartPoint (χ 0) 0).im
    simp [hzero]

  apply (le_infDist hK).mpr

  intro z hz
  rw [dist_eq_norm]

  exact correctionPoint_cut_separation
    hb hL hχ y hz

/-- Separation from both original vertical tails.

    Stronger: separation from the entire line
    Re z = a, without any condition on its height. -/
theorem correctionPoint_vertical_separation
    {b xstar ε a : ℝ} {χ : ℝ → ℝ}
    (hgap : a+ε^6 ≤ xstar)
    (y : ℝ) {z : ℂ}
    (hz : z.re = a) :
    ε^6 ≤
      ‖correctionPoint b xstar ε χ y-z‖ := by

  have hx :=
    correctionPoint_re_lower b xstar ε χ y

  calc
    _ ≤
      (correctionPoint b xstar ε χ y).re-a :=
      by linarith

    _ =
      (correctionPoint b xstar ε χ y-z).re :=
      by rw [Complex.sub_re, hz]

    _ ≤ _ := Complex.re_le_norm _

/-- The sixth-order separation dominates a fixed
    multiple of the eighth-order tube radius. -/
theorem correctionPoint_outside_cutTube
    {b xstar ε L M : ℝ} {χ : ℝ → ℝ}
    (hb : 0 ≤ b)
    (hL : 0 ≤ L)
    (hχ : ∀ u ∈ Icc (-b) b,
      ∀ v ∈ Icc (-b) b,
        |χ u-χ v| ≤ L*|u-v|)
    (hroom : (1+L)*M*ε^2 ≤ 1)
    (y : ℝ) :
    correctionPoint b xstar ε χ y ∉
      physicalCutTube (curvedCut b χ)
        (M*ε^8) := by

  have hmargin :
      M*ε^8 ≤ ε^6/(1+L) := by

    apply (le_div_iff₀
      (show 0 < 1+L by linarith)).2

    calc
      _ = ((1+L)*M*ε^2)*ε^6 := by ring
      _ ≤ 1*ε^6 :=
        mul_le_mul_of_nonneg_right
          hroom (by positivity)
      _ = _ := by ring

  intro H

  change
    infDist (correctionPoint b xstar ε χ y)
      (curvedCut b χ) < M*ε^8 at H

  exact
    (not_lt_of_ge
      (hmargin.trans
        (correctionPoint_infDist_cut
          hb hL hχ y))) H

/-- Exact fourth-order Mellin clearance on Gamma,
    using the third-order positive saddle location. -/
theorem correction_scaled_clearance
    {q : ℕ} {b xstar ε c : ℝ}
    {χ : ℝ → ℝ}
    (he : 0 ≤ ε)
    (hx : c*ε^3 ≤ xstar)
    (y : ℝ) :
    4*(q:ℝ)*c*ε^4 ≤
      (4*(q:ℝ)*ε)*
        (correctionPoint b xstar ε χ y).re :=
  scaled_clearance_of_saddle_lower he hx
    (correctionPoint_re_lower b xstar ε χ y)

/-- Uniform quartic Mellin buffer. This is
    independent of the adjacent-rank module B6. -/
theorem eventually_mellin_quartic_buffer
    (K : ℝ) (hK : 0 < K) :
    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) {X : ℝ}
        (hX : 0 < X),
        Real.pi ≤ X →
        K ≤ (q:ℝ)*
          ((mellinW q X hq hX)⁻¹)^4 := by

  have hL :
      Tendsto
        (fun q : ℕ => Real.log (q:ℝ))
        atTop atTop :=
    Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop

  have hLq :
      Tendsto
        (fun q : ℕ =>
          Real.log (q:ℝ)^4/(q:ℝ))
        atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop
      (n := 4)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop

  obtain ⟨Q, _, hQ⟩ :=
    mellinW_inv_mul_log_eventually
      (κ := (1/2:ℝ)) (by norm_num)

  filter_upwards
    [eventually_ge_atTop Q,
     hL.eventually
       (eventually_gt_atTop (0:ℝ)),
     (tendsto_order.1 hLq).2
       (1/(16*K)) (by positivity)]
    with q hRank hl hsmall

  intro hq X hX hπ

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  let ε : ℝ := (mellinW q X hq hX)⁻¹
  let L : ℝ := Real.log (q:ℝ)

  have hεL : (1/2:ℝ) ≤ ε*L :=
    hQ q hRank hq hX hπ

  have hpw :
      (1/2:ℝ)^4 ≤ (ε*L)^4 :=
    pow_le_pow_left₀
      (by norm_num) hεL 4

  rw [mul_pow] at hpw

  have hpowQ :=
    mul_le_mul_of_nonneg_left hpw hqR.le

  change L^4/(q:ℝ) < 1/(16*K) at hsmall

  have hcross :=
    (div_lt_div_iff₀ hqR
      (show 0 < 16*K by positivity)).mp
      hsmall

  have hKL : K*L^4 ≤ (q:ℝ)/16 := by
    nlinarith only [hcross]

  have hcompare :
      K*L^4 ≤ ((q:ℝ)*ε^4)*L^4 := by
    calc
      _ ≤ (q:ℝ)/16 := hKL
      _ = (q:ℝ)*(1/2:ℝ)^4 := by ring
      _ ≤ (q:ℝ)*(ε^4*L^4) := hpowQ
      _ = _ := by ring

  change K ≤ (q:ℝ)*ε^4

  by_contra! hbad
  exact (not_lt_of_ge hcompare) (mul_lt_mul_of_pos_right hbad (pow_pos hl 4))

/-- Every fixed Mellin threshold is eventually
    exceeded uniformly over the entire Gamma,
    and both actual Dirichlet tails are summable.

    No conclusion about Dirichlet convergence
    is drawn on the first-mode base contour. -/
theorem eventually_correction_dirichlet
    {c : ℝ} (hc : 0 < c) (P : ℝ) :
    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) {X : ℝ}
        (hX : 0 < X),
        Real.pi ≤ X →
        let ε := (mellinW q X hq hX)⁻¹
        let d := 4*(q:ℝ)*ε
        ∀ {b xstar : ℝ}
          (χ : ℝ → ℝ) (y : ℝ),
          c*ε^3 ≤ xstar →
          max P 1 <
            d*(correctionPoint b xstar ε χ y).re ∧
          Summable
            (fun n : ℕ =>
              dirichletTerm (n+1)
                ((d:ℂ)*
                  correctionPoint b xstar ε χ y)) ∧
          Summable
            (fun n : ℕ =>
              dirichletTerm (n+2)
                ((d:ℂ)*
                  correctionPoint b xstar ε χ y)) := by

  let K := (max P 1+1)/(4*c)

  have hK : 0 < K := by
    unfold K
    exact div_pos
      (by linarith only
        [le_max_right P (1:ℝ)])
      (by positivity)

  filter_upwards
    [eventually_mellin_quartic_buffer K hK]
    with q hQ

  intro hq X hX hπ ε d b xstar χ y hx

  have he : 0 < ε :=
    inv_pos.mpr (mellinW_spec hq hX).1

  have hbuf : K ≤ (q:ℝ)*ε^4 :=
    hQ hq hX hπ

  have hScale :
      max P 1+1 ≤ 4*(q:ℝ)*c*ε^4 := by

    calc
      _ = (4*c)*K := by
        unfold K
        field_simp [hc.ne'] <;> ring

      _ ≤ (4*c)*((q:ℝ)*ε^4) :=
        mul_le_mul_of_nonneg_left
          hbuf (by positivity)

      _ = _ := by ring

  have hpoint :=
    correction_scaled_clearance
      (q := q) (b := b) (χ := χ)
      he.le hx y

  change
    4*(q:ℝ)*c*ε^4 ≤
      d*(correctionPoint b xstar ε χ y).re
    at hpoint

  have hlarge :
      max P 1 <
        d*(correctionPoint b xstar ε χ y).re :=
    by linarith only [hScale, hpoint]

  have hdom :
      1 < d*(correctionPoint b xstar ε χ y).re :=
    (le_max_right P (1:ℝ)).trans_lt hlarge

  exact
    ⟨hlarge,
     dirichletTail_summable hdom,
     dirichletRest_summable hdom⟩

end
end Nuttall.DeficitII
