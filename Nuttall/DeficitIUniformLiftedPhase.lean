import Nuttall.DeficitIEndpointChartUniformInput
import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Uniform signed physical phase on the double cover

The two actual principal logarithms stay off their cut on one
parameter-independent double-cover disk. To extend B's exact signed
local identity, we use a normalized primitive on this disk and the
identity theorem. No square-root sign is recovered from a squared
identity, and no new choice of sheet is made.
-/

noncomputable section

open Set Metric Complex Filter
open scoped Topology
open Nuttall.DeficitI.PhaseGraphSlope
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.AnalyticEndpointChart
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.EndpointPhaseFTC

namespace Nuttall.DeficitI

private theorem lift_mem_ball_sq {r : ℝ} {v : ℂ}
    (hr : 0 < r) (hv : v ∈ ball (0:ℂ) r) :
    v^2 ∈ ball (0:ℂ) (r^2) := by
  simp only [mem_ball_iff_norm, sub_zero, norm_pow] at hv ⊢
  nlinarith only [mul_pos (sub_pos.mpr hv) (show 0 < r+‖v‖ by positivity)]

/-- On a full disk the lifted radial coefficient is a normalized
holomorphic primitive. This upgrades the near-zero germ without
differentiating a parameter integral twice. -/
theorem liftedPhase_analyticOnNhd_ball {H : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hH : AnalyticOnNhd ℂ H (ball 0 (r^2))) :
    AnalyticOnNhd ℂ (liftedPhase H) (ball 0 r) ∧
    ∀ v ∈ ball (0:ℂ) r, HasDerivAt (liftedPhase H) (2*v^2*H (v^2)) v := by
  let S := ball (0:ℂ) r
  let g (v : ℂ) := 2*v^2*H (v^2)
  have hg (v : ℂ) (hv : v ∈ S) : AnalyticAt ℂ g v := by
    have hv₂ : AnalyticAt ℂ (fun w : ℂ => w^2) v := analyticAt_id.pow 2
    exact (analyticAt_const.mul hv₂).mul ((hH _ (lift_mem_ball_sq hr hv)).comp (f := fun w : ℂ => w^2) hv₂)
  have hgD : DifferentiableOn ℂ g S := fun v hv =>
    (hg v hv).differentiableAt.differentiableWithinAt
  obtain ⟨P,hP0,hP⟩ := hgD.isExactOn_ball.with_val_at 0 0
  have heq : EqOn P (liftedPhase H) S := by
    intro v hv
    exact lifted_phase_eq_radial hr hv hP0 hP hH.continuousOn
  have hPa : AnalyticOnNhd ℂ P S :=
    (show DifferentiableOn ℂ P S from fun v hv =>
      (hP v hv).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  have hev (v : ℂ) (hv : v ∈ S) : P =ᶠ[𝓝 v] liftedPhase H := by
    filter_upwards [isOpen_ball.mem_nhds hv] with w hw
    exact heq hw
  exact ⟨fun v hv => (hPa v hv).congr (hev v hv),
    fun v hv => (hP v hv).congr_of_eventuallyEq (hev v hv).symm⟩

private theorem liftedTip_data {a b σ : ℝ} (hb : 0 ≤ b) (hσ : σ = 1 ∨ σ = -1) :
    let A := endpointPoint a b σ
    let B₀ := endpointFactor b σ
    let c := 2*(A-(a:ℂ))
    A.re = a ∧ |A.im| = b ∧ ‖c‖ = 2*b ∧ B₀^2 = c := by
  intro A B₀ c
  have heC : c = (2 * σ*b:ℝ)*Complex.I := by
    apply Complex.ext
    · simp [c,A,endpointPoint,Complex.mul_re]
    · simp [c,A,endpointPoint,Complex.mul_im]; ring
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rcases hσ with hs | hs <;> simp [A,endpointPoint,hs,abs_of_nonneg hb]
  · rw [heC,norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
    rcases hσ with hs | hs <;> simp [hs,abs_of_nonneg hb]
  · rcases hσ with hs | hs <;>
      apply Complex.ext <;> simp [heC,B₀,endpointFactor,hs,pow_two,Complex.mul_re,Complex.mul_im] <;>
      nlinarith only [Real.sq_sqrt hb]

/-- Root of c+ξ on the actual physical branch selected by B₀. -/
private theorem liftedRoot_uniform
    {c B₀ : ℂ} {b bmax δ : ℝ}
    (hb : 0 < b) (hbM : b ≤ bmax) (hδ : δ ≤ b)
    (hc : ‖c‖ = 2*b) (hB : B₀^2 = c) :
    AnalyticOnNhd ℂ (rootFactor c B₀) (ball 0 δ) ∧
    ∀ z ∈ ball (0:ℂ) δ, ‖rootFactor c B₀ z‖ ≤ 1+3*bmax := by
  have hc0 : c ≠ 0 := by
    intro heq
    rw [heq,norm_zero] at hc
    linarith
  have hpos (z : ℂ) (hz : z ∈ ball (0:ℂ) δ) : 0 < (1+z/c).re := by
    have H : ‖z‖ < δ := by simpa [mem_ball_iff_norm] using hz
    have hsmall : ‖z/c‖ < 1 := by
      rw [norm_div,hc,div_lt_iff₀ (by positivity)]
      linarith
    have hRe := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hsmall)
    rw [Complex.add_re,Complex.one_re]
    linarith [hRe.1]
  constructor
  · intro z hz
    have hLin : AnalyticAt ℂ (fun w : ℂ => 1+w/c) z := by fun_prop
    have hLog := hLin.clog (Complex.mem_slitPlane_iff.mpr (Or.inl (hpos z hz)))
    exact analyticAt_const.mul (analyticAt_cexp.comp hLog.div_const)
  · intro z hz
    have hne : 1+z/c ≠ 0 := by
      intro heq
      have := hpos z hz
      rw [heq,Complex.zero_re] at this
      linarith
    have hsq : ‖rootFactor c B₀ z‖^2 = ‖c+z‖ := by
      rw [← norm_pow, rootFactor_square hc0 hB hne]
    have hn : ‖z‖ < δ := by simpa [mem_ball_iff_norm] using hz
    have hsum : ‖c+z‖ ≤ 3*bmax := (norm_add_le _ _).trans (by linarith)
    nlinarith only [hsq,hsum,sq_nonneg (‖rootFactor c B₀ z‖-1)]

/-- The sheet remains strictly inside both principal-log domains. The
first log uses a quantitative nonzero imaginary component; the second
uses a positive real part of 1-p. -/
private theorem liftedSheet_clearance
    {a u umin U bmin r M β : ℝ} {A c B₀ s v : ℂ}
    (hu₀ : 0 < umin) (hu : umin ≤ u) (huU : u ≤ U)
    (hb₀ : 0 < bmin) (hb : bmin ≤ |A.im|) (hA : A.re = a)
    (hβ : β ≤ 1/4) (hβb : β ≤ bmin/(4*U))
    (hM : 0 ≤ M) (hr : r ≤ 1) (hrβ : r*(1+M) ≤ 2*umin*β)
    (hs : ‖s‖ = 1) (hv : v ∈ ball (0:ℂ) r)
    (hroot : ‖rootFactor c B₀ (v^2)‖ ≤ M) :
    let p := liftedSheet a u A c B₀ s v
    p.re ≤ 1/4 ∧ bmin/(4*U) ≤ |p.im| ∧
        p ∈ Complex.slitPlane ∧ 1-p ∈ Complex.slitPlane := by
  intro p
  let p₀ := ((a:ℂ)-A)/(2*(u:ℂ))
  have hu' := hu₀.trans_le hu
  have hU := hu'.trans_le huU
  have hvn : ‖v‖ < r := by simpa [mem_ball_iff_norm] using hv
  have hpval : p-p₀ = (-v^2+s*v*rootFactor c B₀ (v^2))/(2*(u:ℂ)) := by
    unfold p p₀ liftedSheet
    rw [← sub_div]
    congr 1
    ring
  have hnum : ‖-v^2+s*v*rootFactor c B₀ (v^2)‖ ≤ r*(1+M) := by
    calc
      _ ≤ ‖-v^2‖ + ‖s*v*rootFactor c B₀ (v^2)‖ := norm_add_le _ _
      _ ≤ ‖v‖*(1+M) := by
        rw [norm_neg,norm_pow,norm_mul,norm_mul,hs,one_mul,mul_add,mul_one]
        have H' := mul_nonneg (norm_nonneg v) (sub_nonneg.mpr (hvn.le.trans hr))
        exact add_le_add (by nlinarith only [H']) (mul_le_mul_of_nonneg_left hroot (norm_nonneg v))
      _ ≤ _ := mul_le_mul_of_nonneg_right hvn.le (by positivity)
  have hnon : 0 ≤ β := nonneg_of_mul_nonneg_right
    ((norm_nonneg _).trans (hnum.trans hrβ)) (by positivity : 0 < 2*umin)
  have hdiff : ‖p-p₀‖ ≤ β := by
    rw [hpval,norm_div,norm_mul,show ‖(2:ℂ)‖ = 2 by simp,Complex.norm_of_nonneg hu'.le]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm β]
    exact (hnum.trans hrβ).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)) hnon)
  have hp₀r : p₀.re = 0 := by
    unfold p₀
    rw [show (2*(u:ℂ)) = ((2*u:ℝ):ℂ) by push_cast; rfl,
      Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re, hA,sub_self,zero_div]
  have hp₀i : |p₀.im| = |A.im|/(2*u) := by
    unfold p₀
    rw [show (2*(u:ℂ)) = ((2*u:ℝ):ℂ) by push_cast; rfl,
      Complex.div_ofReal_im,Complex.sub_im,Complex.ofReal_im,zero_sub,abs_div,abs_neg,
      abs_of_pos (by positivity : 0 < 2*u)]
  have hre : p.re ≤ 1/4 := by
    have hP := (Complex.re_le_norm (p-p₀)).trans hdiff
    rw [Complex.sub_re,hp₀r,sub_zero] at hP
    exact hP.trans hβ
  have hPimag : |p.im-p₀.im| ≤ β := by
    simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (p-p₀)).trans hdiff
  have him0 : bmin/(2*U) ≤ |p₀.im| := by
    rw [hp₀i]
    exact div_le_div₀ (abs_nonneg _) hb (by positivity)
      (mul_le_mul_of_nonneg_left huU (by norm_num))
  have him : bmin/(4*U) ≤ |p.im| := by
    have htri := abs_sub_le p₀.im p.im 0
    simp only [sub_zero] at htri
    rw [abs_sub_comm p₀.im p.im] at htri
    have hβr : bmin/(2*U) = 2*(bmin/(4*U)) := by ring
    rw [hβr] at him0
    linarith only [htri,hPimag,him0,hβb]
  have himne : p.im ≠ 0 := abs_pos.mp ((by positivity : 0 < bmin/(4*U)).trans_le him)
  have hp₁ : 0 < (1-p).re := by rw [Complex.sub_re,Complex.one_re]; linarith
  exact ⟨hre,him,Complex.mem_slitPlane_iff.mpr (Or.inr himne),
    Complex.mem_slitPlane_iff.mpr (Or.inl hp₁)⟩

private theorem liftedG_analyticAt_of_slit
    {a u h R lam ε : ℝ} {A c B₀ s v : ℂ}
    (hroot : AnalyticAt ℂ (rootFactor c B₀) (v^2))
    (hps : liftedSheet a u A c B₀ s v ∈ Complex.slitPlane)
    (hp₁ : 1-liftedSheet a u A c B₀ s v ∈ Complex.slitPlane) :
    AnalyticAt ℂ (liftedG a u h R lam ε A c B₀ s) v := by
  let W (w : ℂ) := A+w^2
  let P := liftedSheet a u A c B₀ s
  have hw₂ : AnalyticAt ℂ (fun w : ℂ => w^2) v := analyticAt_id.pow 2
  have hw : AnalyticAt ℂ W v := analyticAt_const.add hw₂
  have hr := hroot.comp (f := fun w : ℂ => w^2) hw₂
  have hp : AnalyticAt ℂ P v :=
    (((analyticAt_const.sub hw).add ((analyticAt_const.mul analyticAt_id).mul hr))).div_const
  have hlog := hp.clog hps
  have hlog₁ := (show AnalyticAt ℂ (fun w => 1-P w) v from
    analyticAt_const.sub hp).clog hp₁
  have hwcoef : AnalyticAt ℂ (fun w => 2-(ε:ℂ)*W w) v :=
    analyticAt_const.sub (analyticAt_const.mul hw)
  exact ((((analyticAt_const.mul hp).add (hwcoef.mul hlog₁)).sub
    (analyticAt_const.mul hlog)).add analyticAt_const).sub analyticAt_const

/-- Uniform, *signed* identity on the actual double cover v²=w−A.
It includes the whole closed disk of half the printed lifted radius by
simple restriction. The two principal sheets are kept, not relabeled.
Compare §6, equations (2) and the displayed \(\xi^{3/2}\) expansion. -/
theorem physicalEndpointLiftedPhase_uniform {C E : ℝ} (hE : 0 ≤ E) :
    ∃ r > 0, ∀ {a b u h R lam ε σ : ℝ},
      0 ≤ a → 0 ≤ b → 0 < u → 0 < R →
      0 ≤ ε → ε ≤ E → (1/2:ℝ) ≤ lam → lam ≤ 4/3 →
      (σ = 1 ∨ σ = -1) →
      h = lam * R / (2 + ε * R) →
      u = R - h → a = u - h → b^2 = 4*u*h →
      2/R = 1 + ε*(Real.log u + 1-C) →
      let A := endpointPoint a b σ
      let c := 2*(A-(a:ℂ))
      let B₀ := endpointFactor b σ
      let H := endpointH c B₀ (fun ξ => phaseM u h R ε (A+ξ))
      let κ := (σ:ℂ)*(Real.pi:ℂ)*Complex.I
      let L := chartL H κ
      let Φ := physicalLocalPhase a u h R lam ε A c B₀
      (∀ s : ℂ, ‖s‖ = 1 → ∀ v ∈ ball (0:ℂ) r,
        let p := liftedSheet a u A c B₀ s v
        p.re ≤ 1/4 ∧ endpointBMin C E/(4*endpointRMax C) ≤ |p.im| ∧
          p ∈ Complex.slitPlane ∧ 1-p ∈ Complex.slitPlane) ∧
      ∀ v ∈ ball (0:ℂ) r,
        AnalyticAt ℂ Φ v ∧ HasDerivAt Φ (2*v^2*H (v^2)) v ∧
        Φ v = liftedPhase H v ∧
        coverL H κ v ^ 2 = L (v^2) ∧ coverL H κ v ^ 3 = -(3/4:ℂ)*Φ v := by
  obtain ⟨rF,hrF,_,_,_,_,hForward⟩ := endpointPhysicalChart_uniformInput (C := C) hE
  let umin := endpointUMin C
  let bmin := endpointBMin C E
  let U := endpointRMax C
  let d := min umin bmin / 2
  let M := 1+3*U
  let β := min (1/4) (bmin/(4*U))
  let r := min 1 (min (Real.sqrt (d/2)) (min (Real.sqrt rF) ((2*umin*β)/(1+M))))
  have hu₀ : 0 < umin := endpointUMin_pos C
  have hb₀ : 0 < bmin := endpointBMin_pos hE
  have hU : 0 < U := endpointRMax_pos C
  have hd : 0 < d := div_pos (lt_min hu₀ hb₀) (by norm_num)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hβ : 0 < β := lt_min (by norm_num) (by positivity)
  have hr : 0 < r := by
    unfold r
    exact lt_min (by norm_num) (lt_min (Real.sqrt_pos_of_pos (by positivity))
      (lt_min (Real.sqrt_pos_of_pos hrF) (by positivity)))
  have hr₁ : r ≤ 1 := min_le_left _ _
  have hrD : r ≤ Real.sqrt (d/2) := (min_le_right _ _).trans (min_le_left _ _)
  have hrF' : r ≤ Real.sqrt rF :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrB : r*(1+M) ≤ 2*umin*β := by
    apply (le_div_iff₀ (by positivity : 0 < 1+M)).mp
    exact (min_le_right 1 _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδr : r^2 ≤ d/2 := by
    have H := (sq_le_sq₀ hr.le (Real.sqrt_nonneg (d/2))).mpr hrD
    rw [Real.sq_sqrt (by positivity : 0 ≤ d/2)] at H
    exact H
  have hrchart : r^2 ≤ rF := by
    have H := (sq_le_sq₀ hr.le (Real.sqrt_nonneg rF)).mpr hrF'
    simpa [Real.sq_sqrt hrF.le] using H
  refine ⟨r, hr, ?_⟩
  intro a b u h R lam ε σ ha hb hu hR he heE hlam hlM hσ hS hsum hab hb₂ hg A c B₀ H κ L Φ
  obtain ⟨_,_,huLo,huHi,hhLo,_,hbLo,hbHi⟩ := endpointSaddle_box hR hu hb he heE hlam hlM hS hsum hb₂ hg
  have hh : 0 ≤ h := (endpointHMin_pos hE).le.trans hhLo
  have hb' : 0 < b := hb₀.trans_le hbLo
  obtain ⟨hAr,hAi,hc,hB₀⟩ := liftedTip_data (a := a) hb hσ
  have hdu : 2*d ≤ u := by
    dsimp [d]
    linarith [(min_le_left umin bmin).trans huLo]
  have hdb : 2*d ≤ |A.im| := by
    rw [hAi]
    dsimp [d]
    linarith [(min_le_right umin bmin).trans hbLo]
  have hdsmall : d/2 ≤ b := by linarith [show |A.im| = b from hAi]
  obtain ⟨hRoota,hRootb⟩ := liftedRoot_uniform hb' hbHi hdsmall hc hB₀
  obtain ⟨hMula,_⟩ := endpointPhaseMultiplier_uniformDisk hu hh hR he hd
    (hAr.symm ▸ ha) hdu hdb
  have hHa : AnalyticOnNhd ℂ H (ball 0 (r^2)) := by
    intro z hz
    have hz' := ball_subset_ball hδr hz
    exact (hRoota z hz').mul (hMula z hz')
  have hgap (s : ℂ) (hs : ‖s‖ = 1) (v : ℂ) (hv : v ∈ ball (0:ℂ) r) :=
    liftedSheet_clearance (a := a) (c := c) (B₀ := B₀) hu₀ huLo huHi hb₀
      (hbLo.trans_eq hAi.symm) hAr (min_le_left _ _) (min_le_right _ _) hM hr₁ hrB hs hv
      (hRootb _ (ball_subset_ball hδr (lift_mem_ball_sq hr hv)))
  have hΦa : AnalyticOnNhd ℂ Φ (ball 0 r) := by
    intro v hv
    have hRta := hRoota _ (ball_subset_ball hδr (lift_mem_ball_sq hr hv))
    have hg₁ := hgap 1 (by simp) v hv
    have hg₂ := hgap (-1) (by simp) v hv
    exact (liftedG_analyticAt_of_slit (h := h) (R := R) (lam := lam) (ε := ε)
      hRta hg₁.2.2.1 hg₁.2.2.2).sub (liftedG_analyticAt_of_slit hRta hg₂.2.2.1 hg₂.2.2.2)
  have hRS : R = u+h := by linarith
  have hLam : lam = h*(2/R+ε) := by
    have hd' : 0 < 2+ε*R := by positivity
    have heq := (eq_div_iff hd'.ne').mp hS
    apply mul_right_cancel₀ hR.ne'
    calc
      lam*R = h*(2+ε*R) := heq.symm
      _ = h*(2/R+ε)*R := by field_simp [hR.ne']
  have hLocal := Nuttall.DeficitI.PhysicalEndpointChart.physical_endpoint_chart
    ha hb' hu hh hR he hσ hab hb₂ hRS hLam
  obtain ⟨_,_,_,_,_,Z,_,_,_,rl,hrl,_,hlift,_⟩ := hLocal
  have hEv : Φ =ᶠ[𝓝 (0:ℂ)] liftedPhase H := by
    filter_upwards [ball_mem_nhds (0:ℂ) hrl] with v hv
    exact (hlift v hv).2.1
  obtain ⟨hLpa,hLpD⟩ := liftedPhase_analyticOnNhd_ball hr hHa
  have hExact := hΦa.eqOn_of_preconnected_of_eventuallyEq hLpa
    ((convex_ball (0:ℂ) r).isPreconnected) (mem_ball_self hr) hEv
  have hκ : Complex.exp (-κ) = -1 := by
    rcases hσ with hs | hs <;>
      simp [κ,hs,Complex.exp_neg_pi_mul_I, Complex.exp_pi_mul_I]
  obtain ⟨_,_,hF⟩ := hForward ha hb hu hR he heE hlam hlM hσ hS hsum hab hb₂ hg
  refine ⟨hgap, ?_⟩
  intro v hv
  have heq : Φ v = liftedPhase H v := hExact hv
  have hev : Φ =ᶠ[𝓝 v] liftedPhase H := by
    filter_upwards [isOpen_ball.mem_nhds hv] with w hw
    exact hExact hw
  have hQ : 0 < (chartQ H (v^2)).re := (hF _
    (closedBall_subset_closedBall hrchart (ball_subset_closedBall (lift_mem_ball_sq hr hv)))).2.1
  have hQne : chartQ H (v^2) ≠ 0 := by
    intro heq
    rw [heq,Complex.zero_re] at hQ
    linarith
  refine ⟨hΦa _ hv, (hLpD v hv).congr_of_eventuallyEq hev, heq, coverL_square H κ v, ?_⟩
  rw [heq]
  exact coverL_cube hκ hQne

end Nuttall.DeficitI
