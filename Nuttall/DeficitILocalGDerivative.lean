import Nuttall.DeficitIEndpointLogDifference

namespace Nuttall.DeficitI.LocalGDerivative

open Complex Set Filter MeasureTheory Metric
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.EndpointLogDifference
open scoped Interval Topology

noncomputable section

def sheetMap (u h : ℝ) (p : ℂ) : ℂ :=
  (1-p)*((u:ℂ)+(h:ℂ)/p)

/-- Recover the inverse sheet relations from
the already proved denominator product. -/
theorem sheet_relation_of_products
    {u h : ℝ} {w p q : ℂ}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (hD : ∀ t : ℝ,
      (u:ℂ)*(1-(t:ℂ)*p)*(1-(t:ℂ)*q) =
        phaseDenom u h w t) :
    w = sheetMap u h p ∧
    w = sheetMap u h q := by

  have h₁ :
      (u:ℂ)*(1-p)*(1-q) = w := by
    simpa [phaseDenom] using hD 1

  have h₂ :
      (u:ℂ)*(1+p)*(1+q) =
        2*((u:ℂ)-(h:ℂ))-w := by
    have H := hD (-1)
    norm_num [phaseDenom] at H
    push_cast at H
    linear_combination H

  have hpq :
      (u:ℂ)*p*q = -(h:ℂ) := by
    linear_combination (h₁+h₂)/2

  have hqp : (h:ℂ)/p = -(u:ℂ)*q := by
    apply (div_eq_iff hp).2
    linear_combination hpq

  have hpq' : (h:ℂ)/q = -(u:ℂ)*p := by
    apply (div_eq_iff hq).2
    linear_combination hpq

  constructor
  · unfold sheetMap
    rw [hqp, ← h₁]
    ring
  · unfold sheetMap
    rw [hpq', ← h₁]
    ring

/-- No nonvanishing hypothesis on W'(p). -/
theorem sheetMap_hasDerivAt
    {u h : ℝ} {p : ℂ}
    (hp : p ≠ 0) :
    HasDerivAt (sheetMap u h)
      (-(u:ℂ)-(h:ℂ)/p^2) p := by

  have hi : HasDerivAt
      (fun z : ℂ => z⁻¹)
      (-(1:ℂ)/p^2) p :=
    (hasDerivAt_id' p).inv hp

  have H :=
    ((hasDerivAt_id' p).const_sub (1:ℂ)).mul
      ((hi.const_mul (h:ℂ)).const_add (u:ℂ))

  have H' : HasDerivAt (sheetMap u h)
      (-(1:ℂ)*((u:ℂ)+(h:ℂ)*p⁻¹) +
        (1-p)*((h:ℂ)*(-(1:ℂ)/p^2))) p := by
    change HasDerivAt (fun z : ℂ => (1-z)*((u:ℂ)+(h:ℂ)/z)) _ p
    simpa only [sheetMap, div_eq_mul_inv,
      Pi.mul_def] using H

  have he :
      -(1:ℂ)*((u:ℂ)+(h:ℂ)*p⁻¹) +
        (1-p)*((h:ℂ)*(-(1:ℂ)/p^2)) =
        -(u:ℂ)-(h:ℂ)/p^2 := by
    field_simp [hp] <;> ring

  rwa [he] at H'

/-- Exact stationary coefficient.
R = u+h is essential. -/
theorem stationary_coefficient
    {u h R lam ε : ℝ} {w p : ℂ}
    (hR : 0 < R)
    (hRsum : R = u+h)
    (hlam : lam = h*(2/R+ε))
    (hp : p ≠ 0)
    (hp₁ : 1-p ≠ 0)
    (hw : w = sheetMap u h p) :
    (((2/R-ε)*u : ℝ):ℂ) -
      (2-(ε:ℂ)*w)/(1-p) -
      (lam:ℂ)/p =
    ((2/R : ℝ):ℂ)*(p/(1-p)) *
      (-(u:ℂ)-(h:ℂ)/p^2) := by

  subst R
  rw [hw, hlam]
  unfold sheetMap
  push_cast

  have hR0 : (u:ℂ)+(h:ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr hR.ne'

  field_simp [hp, hp₁, hR0] <;> ring

/-- Differentiate the actual localG along a
sheet without dividing by the sheet derivative.

The local identity w = W(p) is differentiated
using eventual equality. -/
theorem localG_hasDerivAt_of_sheet
    {u h R lam ε : ℝ}
    {w p : ℂ → ℂ} {v dw dp : ℂ}
    (hR : 0 < R)
    (hRsum : R = u+h)
    (hlam : lam = h*(2/R+ε))
    (hw : HasDerivAt w dw v)
    (hp : HasDerivAt p dp v)
    (hpS : p v ∈ Complex.slitPlane)
    (hp₁S : 1-p v ∈ Complex.slitPlane)
    (hrel :
      w =ᶠ[𝓝 v] (fun z => sheetMap u h (p z))) :
    HasDerivAt
      (fun z => localG u h R lam ε (w z) (p z))
      (dw*sheetRate R ε (p v)) v := by

  have hp0 := Complex.slitPlane_ne_zero hpS
  have hp₁ := Complex.slitPlane_ne_zero hp₁S

  -- Differentiate w = W(p).
  have hW :=
    (sheetMap_hasDerivAt
      (u := u) (h := h) hp0).comp v hp

  have hW' := hW.congr_of_eventuallyEq hrel

  have hchain :
      dw = (-(u:ℂ)-(h:ℂ)/(p v)^2)*dp :=
    hw.unique hW'

  -- Each logarithm uses its own verified branch.
  have hlogp :=
    (Complex.hasDerivAt_log hpS).comp v hp

  have hlog₁ :=
    (Complex.hasDerivAt_log hp₁S).comp v
      (hp.const_sub (1:ℂ))

  let C : ℂ := (((2/R-ε)*u : ℝ):ℂ)

  have H :=
    (((hp.const_mul C).add
      (((hw.const_mul (ε:ℂ)).const_sub (2:ℂ)).mul hlog₁)).sub
      (hlogp.const_mul (lam:ℂ))).add_const ((lam*Real.log h : ℝ):ℂ)

  have H' := H.sub_const ((ε*h : ℝ):ℂ)

  have hraw : HasDerivAt
      (fun z => localG u h R lam ε (w z) (p z))
      (C*dp +
        (-(ε:ℂ)*dw*Complex.log (1-p v) +
          (2-(ε:ℂ)*w v)*
            ((1-p v)⁻¹*(-dp))) -
        (lam:ℂ)*((p v)⁻¹*dp)) v := by

    convert H' using 1 <;>
      simp only [localG, C, Pi.add_def,
        Pi.sub_def, Pi.mul_def,
        Function.comp_apply] <;> ring

  have hstat :=
    stationary_coefficient
      hR hRsum hlam hp0 hp₁
      hrel.eq_of_nhds

  have he :
      C*dp +
        (-(ε:ℂ)*dw*Complex.log (1-p v) +
          (2-(ε:ℂ)*w v)*
            ((1-p v)⁻¹*(-dp))) -
        (lam:ℂ)*((p v)⁻¹*dp) =
      dw*sheetRate R ε (p v) := by

    calc
      _ = (C -
          (2-(ε:ℂ)*w v)/(1-p v) -
          (lam:ℂ)/(p v))*dp -
          (ε:ℂ)*dw*Complex.log (1-p v) := by
        simp only [div_eq_mul_inv]
        ring

      _ = (((2/R : ℝ):ℂ)*
          (p v/(1-p v))) *
          ((-(u:ℂ)-(h:ℂ)/(p v)^2)*dp) -
          (ε:ℂ)*dw*Complex.log (1-p v) := by
        dsimp [C]
        rw [hstat]
        ring

      _ = _ := by
        rw [← hchain]
        unfold sheetRate
        ring

  rw [he] at hraw
  exact hraw

/-! Local verification for the physical sheets. -/

private theorem liftedSheet_analytic_zero
    (a u : ℝ) (A c B₀ s : ℂ) :
    AnalyticAt ℂ
      (liftedSheet a u A c B₀ s) 0 := by

  have hB : AnalyticAt ℂ
      (rootFactor c B₀) 0 := by
    rw [show rootFactor c B₀ =
      endpointH c B₀ (fun _ => 1) by
        funext z
        simp [endpointH] ]
    exact endpointH_analytic analyticAt_const

  have hv : AnalyticAt ℂ
      (fun v : ℂ => v^2) 0 := by
    fun_prop

  have hB' : AnalyticAt ℂ
      (rootFactor c B₀)
      ((fun v : ℂ => v^2) 0) := by
    simpa using hB

  have hcomp : AnalyticAt ℂ
      (fun v : ℂ =>
        rootFactor c B₀ (v^2)) 0 :=
    hB'.comp (f := fun v : ℂ => v^2) hv

  unfold liftedSheet

  exact
    ((analyticAt_const.sub
      (analyticAt_const.add hv)).add
        ((analyticAt_const.mul
          analyticAt_id).mul hcomp)).div_const

private theorem liftedSheet_slit_at_zero
    {a u : ℝ} {A c B₀ s : ℂ}
    (hu : 0 < u)
    (hAim : A.im ≠ 0) :
    liftedSheet a u A c B₀ s 0 ∈
      Complex.slitPlane := by

  have H :
      liftedSheet a u A c B₀ s 0 =
        ((a:ℂ)-A)/(2*(u:ℂ)) := by
    simp [liftedSheet]

  apply Complex.mem_slitPlane_iff.mpr
  right

  rw [H,
    show (2:ℂ)*(u:ℂ) =
      ((2*u:ℝ):ℂ) by simp,
    Complex.div_ofReal_im,
    Complex.sub_im, Complex.ofReal_im,
    zero_sub]

  exact div_ne_zero
    (neg_ne_zero.mpr hAim)
    (mul_pos (by norm_num) hu).ne'

/-- Both derivatives on a common local disk.
The disk includes the branch point v = 0. -/
theorem liftedG_derivatives_local
    {a u h R lam ε : ℝ}
    {A c B₀ : ℂ}
    (hu : 0 < u)
    (hR : 0 < R)
    (hRsum : R = u+h)
    (hlam : lam = h*(2/R+ε))
    (ha : a = u-h)
    (hAre : A.re = a)
    (hA : (A-(a:ℂ))^2 =
      -(4*(u:ℂ)*(h:ℂ)))
    (hc : c = 2*(A-(a:ℂ)))
    (hc0 : c ≠ 0)
    (hB : B₀^2 = c) :
    ∃ r > 0, ∀ v ∈ ball (0:ℂ) r,
      HasDerivAt
        (liftedG a u h R lam ε A c B₀ 1)
        (2*v*sheetRate R ε
          (liftedSheet a u A c B₀ 1 v)) v ∧
      HasDerivAt
        (liftedG a u h R lam ε A c B₀ (-1))
        (2*v*sheetRate R ε
          (liftedSheet a u A c B₀ (-1) v)) v := by

  let P := liftedSheet a u A c B₀ 1
  let Q := liftedSheet a u A c B₀ (-1)
  let W : ℂ → ℂ := fun v => A+v^2

  have hAim : A.im ≠ 0 := by
    intro H
    have he : A = (a:ℂ) :=
      Complex.ext (by simpa using hAre)
        (by simpa using H)
    apply hc0
    rw [hc, he, sub_self, mul_zero]

  have hP : AnalyticAt ℂ P 0 :=
    liftedSheet_analytic_zero a u A c B₀ 1

  have hQ : AnalyticAt ℂ Q 0 :=
    liftedSheet_analytic_zero a u A c B₀ (-1)

  have hPs :
      ∀ᶠ v in 𝓝 (0:ℂ),
        P v ∈ Complex.slitPlane :=
    hP.continuousAt.eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds
        (liftedSheet_slit_at_zero hu hAim))

  have hQs :
      ∀ᶠ v in 𝓝 (0:ℂ),
        Q v ∈ Complex.slitPlane :=
    hQ.continuousAt.eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds
        (liftedSheet_slit_at_zero hu hAim))

  obtain ⟨r₀, hr₀, hdata⟩ :=
    lifted_log_difference_local
      hu ha hAre hA hc hc0 hB

  have hgood :
      ∀ᶠ v in 𝓝 (0:ℂ),
        AnalyticAt ℂ P v ∧
        AnalyticAt ℂ Q v ∧
        P v ∈ Complex.slitPlane ∧
        Q v ∈ Complex.slitPlane ∧
        1-P v ∈ Complex.slitPlane ∧
        1-Q v ∈ Complex.slitPlane ∧
        W v = sheetMap u h (P v) ∧
        W v = sheetMap u h (Q v) := by

    filter_upwards [
      hP.eventually_analyticAt,
      hQ.eventually_analyticAt,
      hPs, hQs,
      Metric.ball_mem_nhds (0:ℂ) hr₀]
      with v hp hq hps hqs hv

    obtain ⟨hseg,hprod,_,_⟩ :=
      hdata v hv

    have hs :
        1-P v ∈ Complex.slitPlane ∧
        1-Q v ∈ Complex.slitPlane := by
      simpa [P, Q] using
        hseg 1 (by norm_num)

    have H :=
      sheet_relation_of_products
        (Complex.slitPlane_ne_zero hps)
        (Complex.slitPlane_ne_zero hqs)
        hprod

    exact ⟨hp,hq,hps,hqs,
      hs.1,hs.2,H.1,H.2⟩

  obtain ⟨r, hr, hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp hgood

  refine ⟨r, hr, ?_⟩
  intro v hv

  obtain ⟨hp,hq,hps,hqs,hp₁,hq₁,_,_⟩ :=
    hball v hv

  have hrelP :
      W =ᶠ[𝓝 v]
        (fun z => sheetMap u h (P z)) := by
    filter_upwards [
      Metric.isOpen_ball.mem_nhds hv]
      with z hz
    obtain ⟨_,_,_,_,_,_,H,_⟩ :=
      hball z hz
    exact H

  have hrelQ :
      W =ᶠ[𝓝 v]
        (fun z => sheetMap u h (Q z)) := by
    filter_upwards [
      Metric.isOpen_ball.mem_nhds hv]
      with z hz
    obtain ⟨_,_,_,_,_,_,_,H⟩ :=
      hball z hz
    exact H

  have hw : HasDerivAt W (2*v) v := by
    simpa [W] using
      ((hasDerivAt_id' v).pow 2).const_add A

  exact ⟨
    localG_hasDerivAt_of_sheet
      hR hRsum hlam hw
      hp.differentiableAt.hasDerivAt
      hps hp₁ hrelP,
    localG_hasDerivAt_of_sheet
      hR hRsum hlam hw
      hq.differentiableAt.hasDerivAt
      hqs hq₁ hrelQ⟩

#print axioms sheet_relation_of_products
#print axioms sheetMap_hasDerivAt
#print axioms stationary_coefficient
#print axioms localG_hasDerivAt_of_sheet
#print axioms liftedG_derivatives_local

end

end Nuttall.DeficitI.LocalGDerivative

