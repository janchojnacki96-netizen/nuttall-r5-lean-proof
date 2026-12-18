import Nuttall.DeficitIIAnalyticAverage
import Nuttall.DeficitIILiteralWindowTransport
import Nuttall.DeficitIPhysicalCurvedGOffCut
import Nuttall.DeficitIMellinActualExteriorWeightPhase
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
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
open scoped Topology Interval Filter

noncomputable section

/-! C22: analytic continuation of the literal
calibrated phase derivative to both exterior
half-planes. No global derivative identity
is assumed. -/

/-- The B5 denominator never vanishes at a
nonreal physical argument. -/
theorem c22_denom_ne
    {u h : ℝ} {w : ℂ} (s : ℝ)
    (hu : 0 < u)
    (him : w.im ≠ 0) :
    phaseDenom u h w s ≠ 0 := by

  by_cases hs : s = 0

  · subst s
    simpa [phaseDenom] using
      (Complex.ofReal_ne_zero.mpr hu.ne')

  · intro H
    have H' := congrArg Complex.im H

    have he : s*w.im = 0 := by
      simpa only [
        phaseDenom, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, mul_zero,
        zero_mul, add_zero, zero_add, Complex.zero_im]
        using H'

    exact (mul_ne_zero hs him) he

/-- D13a at an arbitrary nonreal point.

The minimum of the literal denominator on
[0,1] supplies the normalization. No uniform
radius on the infinite wing is assumed. -/
theorem c22_multiplier_analytic
    {u h R e : ℝ} {w₀ : ℂ}
    (hu : 0 < u)
    (him : w₀.im ≠ 0) :
    AnalyticAt ℂ (phaseM u h R e) w₀ := by

  let Q : ℝ → ℂ :=
    fun s => phaseDenom u h w₀ s

  have hQ (s : ℝ) : Q s ≠ 0 :=
    c22_denom_ne s hu him

  have hQc : Continuous Q := by
    unfold Q phaseDenom
    fun_prop

  obtain ⟨s₀, hs₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn
      (show (Icc (0 : ℝ) 1).Nonempty from
        ⟨0, by norm_num⟩)
      hQc.norm.continuousOn

  let m := ‖Q s₀‖

  have hm : 0 < m :=
    norm_pos_iff.mpr (hQ s₀)

  have hmC : (m : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hm.ne'

  have hmle (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) 1) :
      m ≤ ‖Q s‖ :=
    isMinOn_iff.mp hmin s hs

  let ω (s : ℝ) : ℂ :=
    (m : ℂ)/Q s

  let L (s : ℝ) : ℂ →L[ℂ] ℂ :=
    ((s : ℂ)*ω s) •
      ContinuousLinearMap.id ℂ ℂ

  let f (z : ℂ) : ℂ :=
    (1+(m : ℂ)⁻¹*z)⁻¹

  have hωc :
      ContinuousOn ω (Icc (0 : ℝ) 1) :=
    continuousOn_const.div₀
      hQc.continuousOn
      (fun s _ => hQ s)

  have hLc :
      ContinuousOn L (Icc (0 : ℝ) 1) := by
    unfold L
    exact
      (Complex.continuous_ofReal.continuousOn.mul
        hωc).smul continuousOn_const

  have hωn (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖ω s‖ ≤ 1 := by

    unfold ω

    rw [norm_div,
      Complex.norm_of_nonneg hm.le]

    exact
      (div_le_one
        (norm_pos_iff.mpr (hQ s))).mpr
        (hmle s hs)

  have hLn (s : ℝ)
      (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖L s‖ ≤ 1 := by

    have hprod :
        ‖(s : ℂ)*ω s‖ ≤ 1 := by

      rw [norm_mul,
        Complex.norm_of_nonneg hs.1]

      calc
        _ ≤ 1*1 :=
          mul_le_mul hs.2 (hωn s hs)
            (norm_nonneg _) zero_le_one
        _ = _ := by ring

    unfold L
    rw [norm_smul]

    calc
      _ ≤ 1*1 :=
        mul_le_mul
          hprod
          (show ‖ContinuousLinearMap.id ℂ ℂ‖ ≤ 1
            from ContinuousLinearMap.norm_id_le)
          (norm_nonneg _) zero_le_one
      _ = _ := by ring

  have hf₀ :
      AnalyticAt ℂ
        (fun z : ℂ => 1+(m : ℂ)⁻¹*z) 0 :=
    analyticAt_const.add
      (analyticAt_const.mul analyticAt_id)

  have hf : AnalyticAt ℂ f 0 :=
    hf₀.inv (by simp)

  have havg :=
    analyticAt_interval_linear_average
      f w₀ (0 : ℂ) L ω
      hf hLc hωc hLn hωn

  -- Recover the exact literal denominator.
  -- This is an identity of functions, not
  -- an asymptotic approximation.

  have hEq :
      (fun w : ℂ =>
        ∫ s in (0 : ℝ)..1,
          ω s • f (0+L s (w-w₀))) =

      (fun w : ℂ =>
        (m : ℂ)*
          (∫ s in (0 : ℝ)..1,
            (phaseDenom u h w s)⁻¹)) := by

    funext w

    rw [← intervalIntegral.integral_const_mul]

    apply intervalIntegral.integral_congr

    intro s hs

    have hden :
        phaseDenom u h w s =
          Q s+(s : ℂ)*(w-w₀) := by
      unfold Q phaseDenom
      ring

    have harg :
        1+(m : ℂ)⁻¹*(L s (w-w₀)) =
          phaseDenom u h w s/Q s := by

      rw [hden]

      simp only [
        L, ω, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply,
        smul_eq_mul]

      field_simp [hmC, hQ s] <;> ring

    simp only [f, zero_add, harg, smul_eq_mul, ω]

    calc
      _ = (m : ℂ)*((Q s)⁻¹*Q s)*
          (phaseDenom u h w s)⁻¹ := by

        simp only [
          div_eq_mul_inv, mul_inv_rev, inv_inv]

        ring

      _ = _ := by
        rw [inv_mul_cancel₀ (hQ s), mul_one]

  rw [hEq] at havg

  have hI :
      AnalyticAt ℂ
        (fun w : ℂ =>
          ∫ s in (0 : ℝ)..1,
            (phaseDenom u h w s)⁻¹)
        w₀ := by

    have H :=
      (show AnalyticAt ℂ
        (fun _ : ℂ => (m : ℂ)⁻¹) w₀
        from analyticAt_const).mul havg

    apply H.congr

    filter_upwards with w

    change
      (m : ℂ)⁻¹ *
        ((m : ℂ)*
          (∫ s in (0 : ℝ)..1,
            (phaseDenom u h w s)⁻¹)) = _

    rw [← mul_assoc,inv_mul_cancel₀ hmC,one_mul]

  have hw₀ : w₀ ≠ 0 := by
    intro H
    exact him (by simp [H])

  have hInv :
      AnalyticAt ℂ (fun w : ℂ => w⁻¹) w₀ :=
    analyticAt_id.inv hw₀

  unfold phaseM

  exact
    (analyticAt_const.mul hInv).add
      (analyticAt_const.mul hI)

/-! The actual two exterior domains. -/

def c22Wing (b σ : ℝ) : Set ℂ :=
  if σ = 1 then
    {w : ℂ | b < w.im}
  else
    {w : ℂ | w.im < -b}

theorem c22_wing_open (b σ : ℝ) :
    IsOpen (c22Wing b σ) := by

  unfold c22Wing

  split
  · exact isOpen_lt continuous_const
      Complex.continuous_im
  · exact isOpen_lt Complex.continuous_im
      continuous_const

theorem c22_wing_preconnected (b σ : ℝ) :
    IsPreconnected (c22Wing b σ) := by

  unfold c22Wing

  split
  · exact (convex_halfSpace_im_gt b).isPreconnected
  · exact (convex_halfSpace_im_lt (-b)).isPreconnected

private theorem c22_wing_clear
    {b σ : ℝ} {χ : ℝ → ℝ} {w : ℂ}
    (hb : 0 < b)
    (hw : w ∈ c22Wing b σ) :
    w ∉ curvedCut b χ ∧ w.im ≠ 0 := by

  by_cases hσ : σ = 1

  · have hi : b < w.im := by
      simpa [c22Wing,hσ] using hw

    refine ⟨?_,(hb.trans hi).ne'⟩

    intro H

    exact (not_lt_of_ge H.1.2) hi

  · have hi : w.im < -b := by
      simpa [c22Wing,hσ] using hw

    refine ⟨?_,?_⟩

    · intro H
      exact (not_lt_of_ge H.1.1) hi

    · intro H
      linarith only [H,hi,hb]

theorem c22_ray_mem
    (a b σ t : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 < t) :
    exteriorPhaseRayPoint a b σ t ∈
      c22Wing b σ := by

  rcases hσ with rfl | rfl <;>
    norm_num [
      c22Wing, exteriorPhaseRayPoint,
      Complex.mul_im] <;>
    linarith only [ht]

/-- Exactly the same literal phase as
c21LiteralPhi, not a new gauge. -/
def c22LiteralPhi
    (a b u h R lam e : ℝ)
    (χ : ℝ → ℝ) : ℂ → ℂ :=
  c14Phase e
    (fun w => localG u h R lam e w
      (rootSheet a u w (curvedRoot a b χ w)))
    (calibratedMellinLevel a u h R lam e)

/-- Analyticity of the actual calibrated
A11 phase on either complete exterior wing. -/
theorem c22_literal_analytic
    {a b u h R lam e σ : ℝ}
    {χ : ℝ → ℝ} {w : ℂ}
    (hu : 0 < u)
    (hb : 0 < b)
    (hχc : ContinuousOn χ (Icc (-b) b))
    (hL : χ (-b) = a)
    (hRχ : χ b = a)
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y)
    (hw : w ∈ c22Wing b σ) :
    AnalyticAt ℂ
      (c22LiteralPhi a b u h R lam e χ) w := by

  obtain ⟨hOff,him⟩ :=
    c22_wing_clear (χ := χ) hb hw

  have hG :=
    (actual_curvedG_and_phase_analytic_nonreal_off_cut
      (h := h) (R := R) (lam := lam) (ε := e)
      hb hu hχc hL hRχ hχ hOff him).1

  have hlog :
      AnalyticAt ℂ Complex.log w :=
    analyticAt_id.clog
      (Complex.mem_slitPlane_iff.mpr (Or.inr him))

  have hV :
      AnalyticAt ℂ (physicalMellinPotential e) w := by

    unfold physicalMellinPotential
    fun_prop

  unfold c22LiteralPhi c14Phase

  exact
    ((analyticAt_const.mul hG).sub hV).sub
      analyticAt_const

/-! Exact anchor on the original B5 ray.
Use the previously verified sheet algebra.
Do not choose or reconstruct logarithms. -/

/-- The upper ray carries one full period;
the lower ray carries zero. -/
theorem c22_ray_value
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

    c22LiteralPhi a b u h R lam e χ w =
      exteriorPhysicalPhase a b u h R lam e σ w+
        ((σ : ℂ)+1)*(lam : ℂ)*
          (Real.pi : ℂ)*I := by

  intro w

  let T := exteriorPhaseRoot a b σ w
  let p := rootSheet a u w T
  let m := rootSheet a u w (-T)

  let G := localG u h R lam e w p
  let Gm := orientedG u h R lam e (-1) w m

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
      exteriorPhysicalPhase a b u h R lam e σ w =
        G-Gm-((lam*σ*Real.pi : ℝ) : ℂ)*I := by

    rw [← hGp]

    exact exteriorPhysicalPhase_eq_oriented_sub_period
      hu hb ht.le hσ

  change 2 * localG u h R lam e w (rootSheet a u w (curvedRoot a b χ w)) -
    physicalMellinPotential e w - calibratedMellinLevel a u h R lam e = _
  rw [hRoot]

  change
    2*G-physicalMellinPotential e w-
      calibratedMellinLevel a u h R lam e = _

  unfold calibratedMellinLevel
  push_cast at hDiff

  linear_combination hSum-hDiff

/-- Continue the exact derivative from the
original ray to the entire corresponding
exterior half-plane. -/
theorem c22_literal_wing_rate
    {a b u h R lam e σ : ℝ}
    {χ : ℝ → ℝ}
    (hu : 0 < u)
    (hh : 0 < h)
    (hb : 0 < b)
    (hR : 0 < R)
    (ha : a = u-h)
    (hb₂ : b^2 = 4*u*h)
    (hs : R = u+h)
    (hl : lam = h*(2/R+e))
    (hsolve :
      2/R = 1+e*(Real.log u+1-
        (9/4-2*Real.log 2)))
    (hσ : σ = 1 ∨ σ = -1)
    (hχc : ContinuousOn χ (Icc (-b) b))
    (hL : χ (-b) = a)
    (hRχ : χ b = a)
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y) :

    ∀ w ∈ c22Wing b σ,
      HasDerivAt
        (c22LiteralPhi a b u h R lam e χ)
        (curvedRoot a b χ w *
          phaseM u h R e w) w := by

  let U := c22Wing b σ
  let Φ := c22LiteralPhi a b u h R lam e χ
  let T := curvedRoot a b χ

  let M := phaseM u h R e

  let F : ℂ → ℂ :=
    fun w => T w*M w

  let C : ℂ :=
    ((σ : ℂ)+1)*(lam : ℂ)*
      (Real.pi : ℂ)*I

  have hΦ : AnalyticOnNhd ℂ Φ U := by
    intro w hw
    exact c22_literal_analytic
      hu hb hχc hL hRχ hχ hw

  have hT : AnalyticOnNhd ℂ T U := by
    intro w hw
    exact curvedRoot_holomorphic
      hb hχc hL hRχ hχ w
      (c22_wing_clear (χ := χ) hb hw).1

  have hM : AnalyticOnNhd ℂ M U := by
    intro w hw
    exact c22_multiplier_analytic hu
      (c22_wing_clear (χ := χ) hb hw).2

  have hF : AnalyticOnNhd ℂ F U :=
    hT.mul hM

  -- First differentiate on the real parameter
  -- line. The same nonzero tangent occurs on
  -- both sides of the exact calibrated identity.

  let W (z : ℂ) :=
    (a : ℂ)+
      ((σ : ℂ)*((b : ℂ)+z))*I

  let ray (t : ℝ) :=
    exteriorPhaseRayPoint a b σ t

  have hW (t : ℝ) :
      W (t : ℂ) = ray t := by
    unfold W ray exteriorPhaseRayPoint
    push_cast
    ring

  have hσ₀ : (σ : ℂ) ≠ 0 := by
    rcases hσ with rfl | rfl <;> norm_num

  have htan : (σ : ℂ)*I ≠ 0 :=
    mul_ne_zero hσ₀ Complex.I_ne_zero

  have hAnchor (t : ℝ) (ht : 0 < t) :
      deriv Φ (ray t) = F (ray t) := by

    have htU : ray t ∈ U :=
      c22_ray_mem a b σ t hσ ht

    have hWd :
        HasDerivAt W ((σ : ℂ)*I) (t : ℂ) := by

      have H₁ := (hasDerivAt_id' (t : ℂ)).const_add (b : ℂ)
      have H₂ := H₁.const_mul (σ : ℂ)
      have H₃ := H₂.mul_const I
      have H₄ := H₃.const_add (a : ℂ)
      simpa only [W,mul_one,one_mul] using H₄

    have hdΦ :
        HasDerivAt Φ (deriv Φ (ray t)) (ray t) :=
      (hΦ (ray t) htU).differentiableAt.hasDerivAt

    have hdΦW : HasDerivAt Φ (deriv Φ (ray t)) (W (t : ℂ)) := by
      rw [hW t]
      exact hdΦ
    have hdΦ' := (hdΦW.comp (t : ℂ) hWd).comp_ofReal

    have hdB :=
      exteriorPhysicalPhase_hasDerivAt_ray
        hu hb ht hσ hR ha hb₂ hs hl

    change HasDerivAt _ _ (ray t) at hdB
    rw [← hW t] at hdB
    have hdB' := (hdB.comp (t : ℂ) hWd).comp_ofReal

    have he :
        (fun s : ℝ => Φ (W (s : ℂ))) =ᶠ[𝓝 t]
          (fun s : ℝ =>
            exteriorPhysicalPhase
              a b u h R lam e σ (W (s : ℂ))+C) := by

      filter_upwards [Ioi_mem_nhds ht] with s hst

      rw [hW s]

      exact c22_ray_value χ hu hh hb
        hst hσ ha hb₂ hsolve

    have hdB'' :=
      (hdB'.add_const C).congr_of_eventuallyEq he

    have H := hdΦ'.unique hdB''

    have hRoot :
        T (ray t) =
          exteriorPhaseRoot a b σ (ray t) :=
      curvedRoot_eq_exteriorPhaseRoot_on_ray
        hb ht hσ

    apply mul_right_cancel₀ htan

    change
      deriv Φ (ray t)*((σ : ℂ)*I) =
        (T (ray t)*M (ray t))*((σ : ℂ)*I)

    rw [hRoot]

    exact H

  -- The original ray has an accumulation
  -- point strictly inside the same wing.

  let w₀ := ray 1

  have hw₀ : w₀ ∈ U :=
    c22_ray_mem a b σ 1 hσ (by norm_num)

  have hrayc : Continuous ray := by
    unfold ray exteriorPhaseRayPoint
    fun_prop

  have hTend :
      Tendsto ray
        (𝓝[≠] (1 : ℝ)) (𝓝[≠] w₀) := by

    apply tendsto_inf.mpr

    constructor

    · exact
        (hrayc.tendsto 1).mono_left
          nhdsWithin_le_nhds

    · apply tendsto_principal.mpr

      filter_upwards [self_mem_nhdsWithin]
        with t ht

      change t ≠ 1 at ht
      change ray t ≠ w₀

      intro H

      have H' := congrArg Complex.im H

      apply ht

      rcases hσ with hσ' | hσ'
      all_goals
        simp [
          ray,w₀,exteriorPhaseRayPoint,
          Complex.mul_im,hσ'] at H'
        linarith only [H']

  have hFreq :
      ∃ᶠ w in 𝓝[≠] w₀, deriv Φ w = F w := by

    by_contra! hn

    have H := hTend.eventually hn

    have hp :
        ∀ᶠ t in 𝓝[≠] (1 : ℝ), 0 < t := by
      exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))

    have hfalse :
        ∀ᶠ t in 𝓝[≠] (1 : ℝ), False := by

      filter_upwards [H,hp] with t hne ht

      exact hne (hAnchor t ht)

    exact (NormedField.nhdsNE_neBot (1 : ℝ)).ne
      (Filter.eventually_false_iff_eq_bot.mp hfalse)

  -- The actual identity theorem, on the
  -- actual connected exterior half-plane.

  have hEq :
      EqOn (deriv Φ) F U :=
    hΦ.deriv.eqOn_of_preconnected_of_frequently_eq
      hF
      (c22_wing_preconnected b σ)
      hw₀ hFreq

  intro w hw

  have hd :=
    (hΦ w hw).differentiableAt.hasDerivAt

  rw [hEq hw] at hd

  exact hd

/-- Exact hRate required by C21.

Every horizontal point is in the same exterior
half-plane. No small-shift bound is needed
for the derivative identity itself. -/
theorem c22_horizontal_rate
    {a b u h R lam e σ t d : ℝ}
    {χ : ℝ → ℝ}
    (hu : 0 < u)
    (hh : 0 < h)
    (hb : 0 < b)
    (hR : 0 < R)
    (ha : a = u-h)
    (hb₂ : b^2 = 4*u*h)
    (hs : R = u+h)
    (hl : lam = h*(2/R+e))
    (hsolve :
      2/R = 1+e*(Real.log u+1-
        (9/4-2*Real.log 2)))
    (hσ : σ = 1 ∨ σ = -1)
    (ht : 0 < t)
    (hχc : ContinuousOn χ (Icc (-b) b))
    (hL : χ (-b) = a)
    (hRχ : χ b = a)
    (hχ : ∀ y ∈ Ioo (-b) b, a < χ y) :

    ∀ ξ ∈ Icc (0 : ℝ) d,

      let w := exteriorPhaseRayPoint
        (a+ξ) b σ t

      HasDerivAt
        (c22LiteralPhi a b u h R lam e χ)
        (curvedRoot a b χ w *
          phaseM u h R e w) w := by

  intro ξ hξ w

  exact c22_literal_wing_rate
    hu hh hb hR ha hb₂ hs hl hsolve
    hσ hχc hL hRχ hχ w
    (c22_ray_mem (a+ξ) b σ t hσ ht)

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.c22_denom_ne
#print axioms Nuttall.DeficitII.c22_multiplier_analytic
#print axioms Nuttall.DeficitII.c22_wing_open
#print axioms Nuttall.DeficitII.c22_wing_preconnected
#print axioms Nuttall.DeficitII.c22_ray_mem
#print axioms Nuttall.DeficitII.c22_literal_analytic
#print axioms Nuttall.DeficitII.c22_ray_value
#print axioms Nuttall.DeficitII.c22_literal_wing_rate
#print axioms Nuttall.DeficitII.c22_horizontal_rate
