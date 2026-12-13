import Nuttall.DeficitIIVerticalPhaseDecay
import Nuttall.DeficitIILiteralWindowTransport
import Nuttall.DeficitIPhysicalCurvedGOffCut
import Nuttall.DeficitIMellinActualExteriorWeightPhase
import Nuttall.DeficitIIAnalyticAverage
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.RightStripPhase
open scoped Topology Interval

noncomputable section

/-- Uniform denominator clearance on the signed
exterior. The real coordinate may be negative. -/
theorem c21_denom_lower
    {u h : ℝ} {w : ℂ} {s : ℝ}
    (hu : 1/2 ≤ u)
    (hh : 0 ≤ h)
    (hw : -(1/8 : ℝ) ≤ w.re)
    (hy : 1 ≤ |w.im|)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    1/8 ≤ ‖phaseDenom u h w s‖ := by

  by_cases hs' : s ≤ 1/2

  · have H₁ :
        1/4 ≤ (1-s)*u := by

      calc
        (1/4 : ℝ) = (1/2)*(1/2) := by norm_num
        _ ≤ (1-s)*u :=
          mul_le_mul
            (by linarith only [hs'])
            hu (by norm_num)
            (by linarith only [hs'])

    have H₂ :
        0 ≤ (1-s)*(h*s) :=
      mul_nonneg (sub_nonneg.mpr hs.2)
        (mul_nonneg hh hs.1)

    have H₃ : -(1/16 : ℝ) ≤ s*w.re := by

      have H :=
        mul_le_mul_of_nonneg_left hw hs.1

      nlinarith only [H,hs']

    have H :
        1/8 ≤ (phaseDenom u h w s).re := by
      simp [phaseDenom,Complex.mul_re]
      nlinarith only [H₁,H₂,H₃]

    exact H.trans (Complex.re_le_norm _)

  · have H :
        1/2 ≤ s*|w.im| := by

      calc
        (1/2 : ℝ) = (1/2)*1 := by norm_num
        _ ≤ _ :=
          mul_le_mul
            (le_of_not_ge hs') hy
            zero_le_one hs.1

    have him :
        |(phaseDenom u h w s).im| =
          s*|w.im| := by
      simp [phaseDenom,Complex.mul_im,
        abs_mul,abs_of_nonneg hs.1]

    rw [← him] at H

    exact (by norm_num : (1/8 : ℝ) ≤ 1/2).trans
      (H.trans (Complex.abs_im_le_norm _))

/-- A deliberately coarse bound is sufficient.
No logarithmic growth estimate is needed. -/
theorem c21_multiplier_cap
    {u h R e : ℝ} {w : ℂ}
    (hu : 1/2 ≤ u)
    (hh : 0 ≤ h)
    (hR : 1 ≤ R)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (hw : -(1/8 : ℝ) ≤ w.re)
    (hy : 1 ≤ |w.im|) :
    ‖phaseM u h R e w‖ ≤ 10 := by

  have hn : 1 ≤ ‖w‖ :=
    hy.trans (Complex.abs_im_le_norm w)

  have hI :
      ‖∫ s in (0 : ℝ)..1,
        (phaseDenom u h w s)⁻¹‖ ≤ 8 := by

    have H :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := 8)
        (f := fun s => (phaseDenom u h w s)⁻¹)
        (fun s hs => by
          have hs' : s ∈ Icc (0 : ℝ) 1 := by
            rw [uIoc_of_le (by norm_num)] at hs
            exact Ioc_subset_Icc_self hs

          have hd :=
            c21_denom_lower hu hh hw hy hs'

          rw [norm_inv, ← one_div]

          apply (div_le_iff₀
            (by linarith only [hd])).mpr

          linarith only [hd])

    simpa using H

  have hRcap : 2/R ≤ 2 := by
    apply (div_le_iff₀
      (by linarith only [hR])).mpr
    linarith only [hR]

  have hi : ‖w⁻¹‖ ≤ 1 := by
    rw [norm_inv,← one_div]
    exact (div_le_one
      (by linarith only [hn])).mpr hn

  unfold phaseM

  calc
    _ ≤
        ‖((2/R : ℝ) : ℂ)*w⁻¹‖ +
          ‖(e : ℂ)*
            (∫ s in (0 : ℝ)..1,
              (phaseDenom u h w s)⁻¹)‖ :=
      norm_add_le _ _
    _ = (2/R)*‖w⁻¹‖ +
          e*‖∫ s in (0 : ℝ)..1,
            (phaseDenom u h w s)⁻¹‖ := by
      rw [norm_mul,norm_mul,
        Complex.norm_of_nonneg
          (by positivity),
        Complex.norm_of_nonneg he]
    _ ≤ 2*1+1*8 := by gcongr
    _ = _ := by norm_num

/-- Actual selected curved root: its norm is
controlled by the two physical endpoints.

This estimate does not depend on the shape
of chi inside the cut. -/
theorem c21_shifted_root_cap
    (a b σ t ξ : ℝ)
    (χ : ℝ → ℝ)
    (hb : 0 < b)
    (hb3 : b ≤ 3)
    (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 < t)
    (hξ : 0 ≤ ξ)
    (hξ₁ : ξ ≤ 1)
    (hξt : ξ ≤ t) :

    ‖curvedRoot a b χ
      (exteriorPhaseRayPoint
        (a+ξ) b σ t)‖ ≤
      4*(if t ≤ 1 then Real.sqrt t else t) := by

  let w := exteriorPhaseRayPoint (a+ξ) b σ t
  let T := curvedRoot a b χ w

  have hdist (y : ℝ) :
      ‖w-cartPoint a y‖ ≤
        ξ+|σ*(b+t)-y| := by

    have he :
        w-cartPoint a y =
          (ξ : ℂ)+I*((σ*(b+t)-y : ℝ) : ℂ) := by
      unfold w exteriorPhaseRayPoint cartPoint
      push_cast
      ring

    rw [he]

    calc
      _ ≤ ‖(ξ : ℂ)‖ +
          ‖I*((σ*(b+t)-y : ℝ) : ℂ)‖ :=
        norm_add_le _ _
      _ = _ := by
        simp [norm_mul,Complex.norm_real,
          Real.norm_eq_abs,abs_of_nonneg hξ]

  have hA : w ≠ cartPoint a b := by
    intro H
    have H' := congrArg Complex.im H
    rcases hσ with hσ' | hσ'
    all_goals
      simp [w,exteriorPhaseRayPoint,
        Complex.mul_im,hσ'] at H'
      linarith only [H',ht,hb]

  have hB : w ≠ cartPoint a (-b) := by
    intro H
    have H' := congrArg Complex.im H
    rcases hσ with hσ' | hσ'
    all_goals
      simp [w,exteriorPhaseRayPoint,
        Complex.mul_im,hσ'] at H'
      linarith only [H',ht,hb]

  have hprod :
      ‖T‖^2 ≤
        (ξ+t)*(ξ+2*b+t) := by

    rw [show ‖T‖^2 =
      ‖w-cartPoint a b‖ *
        ‖w-cartPoint a (-b)‖ from
          curvedRoot_norm_sq hb hA hB]

    rcases hσ with hσ' | hσ'

    · have hp := hdist b
      have hm := hdist (-b)

      rw [hσ',one_mul,
        show b+t-b=t by ring,
        abs_of_nonneg ht.le] at hp

      rw [hσ',one_mul,
        show b+t-(-b)=2*b+t by ring,
        abs_of_nonneg (by positivity)] at hm

      exact mul_le_mul hp hm
        (norm_nonneg _) (by positivity)

    · have hp := hdist b
      have hm := hdist (-b)

      rw [hσ',
        show (-1:ℝ)*(b+t)-b =
          -(2*b+t) by ring,
        abs_neg,
        abs_of_nonneg (by positivity)] at hp

      rw [hσ',
        show (-1:ℝ)*(b+t)-(-b) =
          -t by ring,
        abs_neg,abs_of_nonneg ht.le] at hm

      calc
        _ ≤ (ξ+(2*b+t))*(ξ+t) :=
          mul_le_mul hp hm
            (norm_nonneg _) (by positivity)
        _ = _ := by ring

  have hprod' :
      ‖T‖^2 ≤ (2*t)*(2*b+t+1) :=
    hprod.trans
      (mul_le_mul
        (by linarith only [hξt])
        (by linarith only [hξ₁])
        (by positivity)
        (by positivity))

  change ‖T‖ ≤
    4*(if t ≤ 1 then Real.sqrt t else t)

  by_cases ht₁ : t ≤ 1

  · rw [if_pos ht₁]

    have H :
        2*b+t+1 ≤ 8 := by linarith

    have H' :=
      mul_le_mul_of_nonneg_left H
        (show 0 ≤ 2*t by positivity)

    apply (sq_le_sq₀
      (norm_nonneg _) (by positivity)).mp

    rw [mul_pow,Real.sq_sqrt ht.le]
    nlinarith only [hprod',H']

  · rw [if_neg ht₁]

    have H :
        2*b+t+1 ≤ 8*t := by
      linarith only [hb3,lt_of_not_ge ht₁]

    have H' :=
      mul_le_mul_of_nonneg_left H
        (show 0 ≤ 2*t by positivity)

    apply (sq_le_sq₀
      (norm_nonneg _) (by positivity)).mp

    nlinarith only [hprod',H']

/-- The literal A11 phase with its actual
calibrated Mellin level. -/
def c21LiteralPhi
    (a b u h R lam e : ℝ)
    (χ : ℝ → ℝ) : ℂ → ℂ :=
  c14Phase e
    (fun w => localG u h R lam e w
      (rootSheet a u w (curvedRoot a b χ w)))
    (calibratedMellinLevel a u h R lam e)

/-- Exact calibration on the B5 ray.

Reuse the two existing Part I sheet identities.
The upper full period is not discarded
before taking the real part. -/
theorem c21_ray_phase
    {a b u h R lam e σ t : ℝ}
    (χ : ℝ → ℝ)
    (hu : 0 < u)
    (hh : 0 < h)
    (hb : 0 < b)
    (ht : 0 < t)
    (hσ : σ = 1 ∨ σ = -1)
    (ha : a = u-h)
    (hb₂ : b^2 = 4*u*h)
    (hsolve :
      2/R = 1+e*(Real.log u+1-
        (9/4-2*Real.log 2))) :

    let w := exteriorPhaseRayPoint a b σ t

    (c21LiteralPhi a b u h R lam e χ w).re =
      (exteriorPhysicalPhase
        a b u h R lam e σ w).re := by

  intro w

  let T := exteriorPhaseRoot a b σ w
  let p := rootSheet a u w T
  let m := rootSheet a u w (-T)
  let G := localG u h R lam e w p
  let Gm := orientedG u h R lam e (-1) w m
  let Φ := exteriorPhysicalPhase a b u h R lam e σ w

  have hRoot :
      curvedRoot a b χ w = T :=
    curvedRoot_eq_exteriorPhaseRoot_on_ray
      hb ht hσ

  have hGp :
      orientedG u h R lam e 1 w p = G := by
    simp only [orientedG,G,localG,one_mul]

  have hSum :
      G+Gm =
        physicalMellinPotential e w+
          (orientedMellinLevel
            a u h R lam e : ℂ) := by

    rw [← hGp]

    exact physical_exterior_orientedG_sum_eq_mellin_potential
      hu hh hb ht.le hσ ha hb₂ hsolve

  have hDiff :
      Φ = G-Gm-
        ((lam*σ*Real.pi : ℝ) : ℂ)*I := by

    rw [← hGp]

    exact exteriorPhysicalPhase_eq_oriented_sub_period
      hu hb ht.le hσ

  have hPhase :
      c21LiteralPhi a b u h R lam e χ w =
        Φ+((σ : ℂ)+1)*(lam : ℂ)*
          (Real.pi : ℂ)*I := by

    unfold c21LiteralPhi c14Phase
    rw [hRoot]

    change
      2*G-physicalMellinPotential e w-
        calibratedMellinLevel a u h R lam e =
      _

    unfold calibratedMellinLevel
    push_cast at hDiff

    linear_combination hSum-hDiff

  rw [hPhase]
  simp [Complex.mul_re,Complex.mul_im]

/-- Horizontal FTC on the genuine shifted ray.

hRate is the literal derivative identity,
not a derivative bound or a phase-decay
assumption. The latter is derived here. -/
theorem c21_horizontal_shift
    (a b u h R lam e σ t d : ℝ)
    (χ : ℝ → ℝ)
    (hu : 1/2 ≤ u)
    (hh : 0 ≤ h)
    (hR : 1 ≤ R)
    (hb : 1 ≤ b)
    (hb3 : b ≤ 3)
    (he : 0 ≤ e)
    (he1 : e ≤ 1)
    (ha : -(1/8 : ℝ) ≤ a)
    (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 < t)
    (hd : 0 ≤ d)
    (hd₁ : d ≤ 1)
    (hdt : d ≤ t)

    (hRate : ∀ ξ ∈ Icc (0 : ℝ) d,
      let w := exteriorPhaseRayPoint
        (a+ξ) b σ t
      HasDerivAt
        (c21LiteralPhi a b u h R lam e χ)
        (curvedRoot a b χ w *
          phaseM u h R e w) w) :

    ‖c21LiteralPhi a b u h R lam e χ
        (exteriorPhaseRayPoint (a+d) b σ t) -
      c21LiteralPhi a b u h R lam e χ
        (exteriorPhaseRayPoint a b σ t)‖ ≤
      40*(if t ≤ 1 then Real.sqrt t else t)*d := by

  let w₀ := exteriorPhaseRayPoint a b σ t
  let W (z : ℂ) := w₀+z
  let F (ξ : ℝ) :=
    c21LiteralPhi a b u h R lam e χ
      (W (ξ : ℂ))

  have hW (ξ : ℝ) :
      W (ξ : ℂ) =
        exteriorPhaseRayPoint (a+ξ) b σ t := by
    unfold W w₀ exteriorPhaseRayPoint
    push_cast
    ring

  have hD (ξ : ℝ) (hξ : ξ ∈ Icc (0 : ℝ) d) :
      HasDerivAt F
        (curvedRoot a b χ (W (ξ : ℂ)) *
          phaseM u h R e (W (ξ : ℂ))) ξ := by

    have hw :
        HasDerivAt W 1 (ξ : ℂ) := by
      simpa [W] using
        (hasDerivAt_id' (ξ : ℂ)).const_add w₀

    have H := hRate ξ hξ

    rw [← hW] at H

    simpa [F] using (H.comp _ hw).comp_ofReal

  have hBound (ξ : ℝ)
      (hξ : ξ ∈ Icc (0 : ℝ) d) :
      ‖curvedRoot a b χ (W (ξ : ℂ)) *
        phaseM u h R e (W (ξ : ℂ))‖ ≤
        40*(if t ≤ 1 then Real.sqrt t else t) := by

    let w := W (ξ : ℂ)

    have hre : -(1/8 : ℝ) ≤ w.re := by
      dsimp [w]
      rw [hW]
      simp [exteriorPhaseRayPoint,Complex.mul_re]
      linarith only [ha,hξ.1]

    have him : 1 ≤ |w.im| := by
      dsimp [w]
      rw [hW]

      rcases hσ with hσ' | hσ'
      all_goals
        simp [exteriorPhaseRayPoint,
          Complex.mul_im,hσ',
          abs_of_nonneg (show 0 ≤ b+t by linarith)]
        linarith only [hb,ht]

    have hM :=
      c21_multiplier_cap hu hh hR he he1 hre him

    have hT :
        ‖curvedRoot a b χ w‖ ≤
          4*(if t ≤ 1 then Real.sqrt t else t) := by

      dsimp [w]
      rw [hW]

      exact c21_shifted_root_cap a b σ t ξ χ
        (by linarith) hb3 hσ ht hξ.1
        (hξ.2.trans hd₁) (hξ.2.trans hdt)

    rw [norm_mul]

    calc
      _ ≤ (4*(if t ≤ 1 then Real.sqrt t else t))*10 :=
        mul_le_mul hT hM
          (norm_nonneg _) (by positivity)
      _ = _ := by ring

  have H :=
    (convex_Icc (0 : ℝ) d).
      norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ξ hξ => (hD ξ hξ).hasDerivWithinAt)
      hBound
      (show (0 : ℝ) ∈ Icc 0 d from ⟨le_rfl,hd⟩)
      (show d ∈ Icc 0 d from ⟨hd,le_rfl⟩)

  simpa [F,hW,Real.norm_eq_abs,
    abs_of_nonneg hd] using H

/-- The actual B5 decay absorbs the horizontal
displacement in BOTH exterior regimes. -/
theorem c21_shift_absorb
    (base shifted : ℂ)
    (e t D V : ℝ)
    (he : 0 < e)
    (ht : 0 < t)
    (hD : 0 ≤ D)
    (hV : 38400*D ≤ V)
    (htV : V*e^2 ≤ t)
    (hsmall : 38400*D*e^2 ≤ 1)

    (hbase :
      base.re ≤
        -(e/480)*min (t^(3/2 : ℝ)) t)

    (hshift :
      ‖shifted-base‖ ≤
        40*D*e^3*
          (if t ≤ 1 then Real.sqrt t else t)) :

    shifted.re ≤
      -(e/960)*min (t^(3/2 : ℝ)) t := by

  have hp :
      t^(3/2 : ℝ) = t*Real.sqrt t := by

    rw [Real.sqrt_eq_rpow]

    calc
      _ = t^(1 : ℝ)*t^(1/2 : ℝ) := by
        rw [← Real.rpow_add ht]
        norm_num
      _ = _ := by rw [Real.rpow_one]

  have H₁ :
      38400*D*e^2 ≤ t :=
    (mul_le_mul_of_nonneg_right
      hV (sq_nonneg e)).trans htV

  have hc₁ :
      40*D*e^3 ≤ (e/960)*t := by

    have H :=
      mul_le_mul_of_nonneg_right H₁ he.le
    nlinarith only [H]

  have hc₂ :
      40*D*e^3 ≤ e/960 := by

    have H :=
      mul_le_mul_of_nonneg_right hsmall he.le
    nlinarith only [H]

  have hcost :
      40*D*e^3*
        (if t ≤ 1 then Real.sqrt t else t) ≤
          (e/960)*min (t^(3/2 : ℝ)) t := by

    by_cases h : t ≤ 1

    · have hs : Real.sqrt t ≤ 1 := by
        simpa using Real.sqrt_le_sqrt h

      have ht' : t*Real.sqrt t ≤ t :=
        mul_le_of_le_one_right ht.le hs

      rw [if_pos h,hp,min_eq_left ht']

      calc
        _ ≤ ((e/960)*t)*Real.sqrt t :=
          mul_le_mul_of_nonneg_right
            hc₁ (Real.sqrt_nonneg _)
        _ = _ := by ring

    · have hs : 1 ≤ Real.sqrt t := by
        simpa using
          Real.sqrt_le_sqrt (le_of_not_ge h)

      have ht' : t ≤ t*Real.sqrt t :=
        le_mul_of_one_le_right ht.le hs

      rw [if_neg h,hp,min_eq_right ht']

      exact mul_le_mul_of_nonneg_right hc₂ ht.le

  have hre :=
    (Complex.re_le_norm
      (shifted-base)).trans
        (hshift.trans hcost)

  rw [Complex.sub_re] at hre

  linarith only [hre,hbase]

/-- Terminal signed decay on the correction
vertical xstar = a+d.

The physical action includes the second
theta mode. No local Gaussian or ring
calculation enters this theorem. -/
theorem c21_correction_vertical_decay
    (a b u h R lam e σ t d D V : ℝ)
    (χ : ℝ → ℝ)
    (hu : 1/2 ≤ u)
    (hu' : u ≤ 2)
    (hh : 0 < h)
    (hh' : h ≤ 2)
    (hR : 1 ≤ R)
    (hb : 1 ≤ b)
    (hb3 : b ≤ 3)
    (he : 0 < e)
    (hemax : e ≤ 1/100)
    (ha : a = u-h)
    (hab : |a| ≤ 20*e^3)
    (hb₂ : b^2 = 4*u*h)
    (hs : R = u+h)
    (hl : lam = h*(2/R+e))
    (hsolve :
      2/R = 1+e*(Real.log u+1-
        (9/4-2*Real.log 2)))
    (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 < t)
    (hD : 0 ≤ D)
    (hd : 0 ≤ d)
    (hdisp : d ≤ D*e^3)
    (hx : 0 ≤ a+d)
    (hV : 38400*D ≤ V)
    (htV : V*e^2 ≤ t)
    (hsmall : 38400*D*e^2 ≤ 1)

    (hRate : ∀ ξ ∈ Icc (0 : ℝ) d,
      let w := exteriorPhaseRayPoint
        (a+ξ) b σ t
      HasDerivAt
        (c21LiteralPhi a b u h R lam e χ)
        (curvedRoot a b χ w *
          phaseM u h R e w) w) :

    (c13Action e
      (c21LiteralPhi a b u h R lam e χ)
      (exteriorPhaseRayPoint
        (a+d) b σ t)).re ≤

      -(e/960)*min (t^(3/2 : ℝ)) t := by

  let Φ := c21LiteralPhi a b u h R lam e χ
  let w₀ := exteriorPhaseRayPoint a b σ t
  let w₁ := exteriorPhaseRayPoint (a+d) b σ t

  have he₁ : e ≤ 1 := by linarith

  have ha₁ : -(1/8 : ℝ) ≤ a := by

    have H :=
      pow_le_pow_left₀
        he.le hemax 3

    linarith only [
      (abs_le.mp hab).1,H]

  have hde : D*e^3 ≤ D*e^2 := by

    calc
      _ = (D*e^2)*e := by ring
      _ ≤ _ :=
        mul_le_of_le_one_right
          (by positivity) he₁

  have hd₁ : d ≤ 1 := by

    have H : 0 ≤ D*e^2 := by positivity

    linarith only [hdisp,hde,hsmall,H]

  have hdt : d ≤ t := by

    have H :=
      mul_le_mul_of_nonneg_right
        hV (sq_nonneg e)

    have H' : 0 ≤ D*e^2 := by positivity

    linarith only [hdisp,hde,H,htV,H']

  have hB5 :=
    exteriorPhysicalPhase_decay_signed
      hu hu' hh.le hh' hR hb hb3
      he.le hemax ha hab hb₂ hs hl hσ ht.le

  have hCal :=
    c21_ray_phase χ
      (show 0 < u by linarith)
      hh (show 0 < b by linarith)
      ht hσ ha hb₂ hsolve

  have hbase :
      (Φ w₀).re ≤
        -(e/480)*min (t^(3/2 : ℝ)) t :=
    hCal.trans_le hB5

  have hShift :=
    c21_horizontal_shift
      a b u h R lam e σ t d χ
      hu hh.le hR hb hb3 he.le he₁
      ha₁ hσ ht hd hd₁ hdt hRate

  have hShift' :
      ‖Φ w₁-Φ w₀‖ ≤
        40*D*e^3*
          (if t ≤ 1 then Real.sqrt t else t) := by

    calc
      _ ≤ 40*(if t ≤ 1 then Real.sqrt t else t)*d :=
        hShift
      _ ≤ 40*(if t ≤ 1 then Real.sqrt t else t)*
          (D*e^3) :=
        mul_le_mul_of_nonneg_left
          hdisp (by positivity)
      _ = _ := by ring

  have hΦ :=
    c21_shift_absorb
      (Φ w₀) (Φ w₁) e t D V
      he ht hD hV htV hsmall hbase hShift'

  have hw : w₁.re = a+d := by
    simp [w₁,exteriorPhaseRayPoint,Complex.mul_re]

  have hpen :
      0 ≤ 2*Real.log 2*e*(a+d) := by
    positivity

  change (c13Action e Φ w₁).re ≤ _

  unfold c13Action

  simp only [Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,hw]

  linarith only [hΦ,hpen]

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.c21_denom_lower
#print axioms Nuttall.DeficitII.c21_multiplier_cap
#print axioms Nuttall.DeficitII.c21_shifted_root_cap
#print axioms Nuttall.DeficitII.c21_ray_phase
#print axioms Nuttall.DeficitII.c21_horizontal_shift
#print axioms Nuttall.DeficitII.c21_shift_absorb
#print axioms Nuttall.DeficitII.c21_correction_vertical_decay
