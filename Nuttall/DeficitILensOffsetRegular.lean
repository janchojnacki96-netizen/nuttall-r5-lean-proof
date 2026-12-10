import Nuttall.DeficitILensHorizontalOverlap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Regularity of the actual unique horizontal level of the endpoint lens.
The strictly transverse derivative is used *before* projecting to Im l. -/
namespace Nuttall.DeficitI.LensOffsetRegular

open Complex Set Filter
open Nuttall.DeficitI.LensHorizontalOverlap
open scoped Topology ContDiff

noncomputable section

private theorem analytic_level_graph {F : ℂ→ℂ} {x : ℝ→ℝ} {w₀ D : ℂ}
    (hF : AnalyticAt ℂ F w₀) (hD : HasDerivAt F D w₀) (hRe : 0<D.re)
    (hzero : (F w₀).re=0)
    (hUni : ∀ᶠ w in 𝓝 w₀, (F w).re=0 → x w.im=w.re) :
    AnalyticAt ℝ x w₀.im := by
  have hd0 : D≠0 := by intro H; rw [H,Complex.zero_re] at hRe; linarith
  have hn : deriv F w₀≠0 := by rw [hD.deriv]; exact hd0
  let Z := hF.hasStrictDerivAt.localInverse F (deriv F w₀) w₀ hn
  have hZa : AnalyticAt ℂ Z (F w₀) := hF.analyticAt_localInverse hn
  have hZ₀ : Z (F w₀)=w₀ := (hF.hasStrictDerivAt.eventually_left_inverse hn).self_of_nhds
  have hZr : ∀ᶠ z in 𝓝 (F w₀), F (Z z)=z := hF.hasStrictDerivAt.eventually_right_inverse hn
  have hZd : HasDerivAt Z D⁻¹ (F w₀) := by
    simpa only [hD.deriv] using (hF.hasStrictDerivAt.to_localInverse hn).hasDerivAt
  let A (t : ℝ) := F w₀+I*(t:ℂ)
  let Q : ℝ→ℂ := Z ∘ A
  let g (t : ℝ) := (Q t).im
  have hA₀ : A 0=F w₀ := by simp [A]
  have hAa : AnalyticAt ℝ A 0 :=
    analyticAt_const.add (analyticAt_const.mul (Complex.ofRealCLM.analyticAt _))
  have hQ : AnalyticAt ℝ Q 0 := (hZa.restrictScalars (𝕜:=ℝ)).comp_of_eq hAa hA₀
  have hQ₀ : Q 0=w₀ := by simp only [Q,Function.comp_apply,hA₀,hZ₀]
  have hg₀ : g 0=w₀.im := by simp only [g,hQ₀]
  have hGa : AnalyticAt ℝ g 0 := Complex.imCLM.analyticAt _ |>.comp hQ
  have hAd : HasDerivAt A I 0 := by
    simpa only [Complex.ofReal_one,mul_one] using
      (((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul I).const_add (F w₀))
  have hQd : HasDerivAt Q (D⁻¹*I) 0 :=
    hZd.comp_of_eq (h:=A) 0 hAd hA₀.symm
  have hgd : HasDerivAt g D⁻¹.re 0 := by
    change HasDerivAt (fun t : ℝ => (Q t).im) _ 0
    simpa only [Function.comp_def,Complex.imCLM_apply,Complex.mul_I_im] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hQd
  have hgN : deriv g 0≠0 := by
    rw [hgd.deriv,Complex.inv_re]
    exact (div_pos hRe (Complex.normSq_pos.mpr hd0)).ne'
  let j := hGa.hasStrictDerivAt.localInverse g (deriv g 0) 0 hgN
  have hjA : AnalyticAt ℝ j (g 0) := hGa.analyticAt_localInverse hgN
  have hj₀ : j (g 0)=0 := (hGa.hasStrictDerivAt.eventually_left_inverse hgN).self_of_nhds
  have hjR : ∀ᶠ y in 𝓝 (g 0), g (j y)=y := hGa.hasStrictDerivAt.eventually_right_inverse hgN
  have hQjA : AnalyticAt ℝ (Q ∘ j) (g 0) := hQ.comp_of_eq hjA hj₀
  have hQj₀ : (Q ∘ j) (g 0)=w₀ := by simp only [Function.comp_apply,hj₀,hQ₀]
  have hQA : ∀ᶠ t : ℝ in 𝓝 0, (F (Q t)).re=0 := by
    have H : Tendsto A (𝓝 0) (𝓝 (F w₀)) := by simpa only [hA₀] using hAa.continuousAt.tendsto
    filter_upwards [H.eventually hZr] with t ht
    have He := congrArg Complex.re ht
    simpa [Q,A,hzero,Complex.mul_re] using He
  have hEq : (fun y => (Q (j y)).re)=ᶠ[𝓝 (g 0)] x := by
    have H₁ : ∀ᶠ y in 𝓝 (g 0), (F (Q (j y))).re=0 :=
      (show Tendsto j (𝓝 (g 0)) (𝓝 0) by simpa only [hj₀] using hjA.continuousAt.tendsto).eventually hQA
    have H₂ := (show Tendsto (Q ∘ j) (𝓝 (g 0)) (𝓝 w₀) by
      simpa only [hQj₀] using hQjA.continuousAt.tendsto).eventually hUni
    filter_upwards [H₁,H₂,hjR] with y H₁ H₂ H₃
    change (Q (j y)).im=y at H₃
    change (F (Q (j y))).re=0 → x (Q (j y)).im=(Q (j y)).re at H₂
    exact (H₃ ▸ H₂ H₁).symm
  rw [← hg₀]
  exact (Complex.reCLM.analyticAt _ |>.comp hQjA).congr hEq

@[simp] private theorem shifted_re (χ : ℝ→ℝ) (y d : ℝ) :
    (shiftedPoint χ y d).re=χ y+d := by simp [shiftedPoint,graphPoint,Complex.mul_re]

@[simp] private theorem shifted_im (χ : ℝ→ℝ) (y d : ℝ) :
    (shiftedPoint χ y d).im=y := by simp [shiftedPoint,graphPoint,Complex.mul_im]

private theorem shifted_for_point (χ : ℝ→ℝ) (z : ℂ) :
    shiftedPoint χ z.im (z.re-χ z.im)=z := by
  apply Complex.ext
  · rw [shifted_re]; ring
  · exact shifted_im χ z.im _

private theorem shifted_eq_graphPoint (χ δ : ℝ→ℝ) (y : ℝ) :
    shiftedPoint χ y (δ y)=graphPoint (fun t => χ t+δ t) y := by
  apply Complex.ext
  · simp [graphPoint,Complex.mul_re]
  · simp [graphPoint,Complex.mul_im]

private theorem graphPoint_hasDerivAt {x : ℝ→ℝ} {a y : ℝ} (h : HasDerivAt x a y) :
    HasDerivAt (graphPoint x) ((a:ℂ)+I) y := by
  change HasDerivAt ((fun t : ℝ => (x t:ℂ))+(fun t : ℝ => (t:ℂ)*I)) _ y
  have hh : HasDerivAt (fun t : ℝ => (t:ℂ)*I) I y := by
    simpa only [Complex.ofReal_one,one_mul] using ((hasDerivAt_id' (y:ℝ)).ofReal_comp.mul_const I)
  exact h.ofReal_comp.add hh


/-- At every interior strip point the derivative contract gives
holomorphy on a neighborhood, with only continuity of the old graph
at the height in question. -/
theorem analyticAt_shiftedPoint_of_strip
    {l L : ℂ→ℂ} {χ : ℝ→ℝ} {Y : Set ℝ} {σ η m M y δ : ℝ}
    (B : HorizontalStrip l L χ Y σ η m M) (hy : y∈interior Y)
    (hχ : ContinuousAt χ y) (hδ : δ∈Ioo (-η) η) :
    AnalyticAt ℂ l (shiftedPoint χ y δ) := by
  let w := shiftedPoint χ y δ
  have hχ' : ContinuousAt χ w.im := by simpa [w] using hχ
  have H := Complex.continuous_re.continuousAt.sub
    (hχ'.comp Complex.continuous_im.continuousAt)
  have he : w.re-χ w.im∈Ioo (-η) η := by simpa [w] using hδ
  have hN₁ : ∀ᶠ z : ℂ in 𝓝 w, z.re-χ z.im∈Ioo (-η) η :=
    H.tendsto.eventually (isOpen_Ioo.mem_nhds he)
  have hN₂ : ∀ᶠ z : ℂ in 𝓝 w, z.im∈Y := by
    have HY : Y∈𝓝 w.im := by simpa [w] using mem_interior_iff_mem_nhds.mp hy
    exact Complex.continuous_im.continuousAt.tendsto.eventually HY
  have J : {z : ℂ | z.im∈Y ∧ z.re-χ z.im∈Ioo (-η) η}∈𝓝 w :=
    hN₂.and hN₁
  obtain ⟨O,hO,hOpen,hw⟩ := mem_nhds_iff.mp J
  have hd : DifferentiableOn ℂ l O := by
    intro z hz
    obtain ⟨hz₁,hz₂⟩ := hO hz
    have Q := B.hder z.im hz₁ (z.re-χ z.im) ⟨hz₂.1.le,hz₂.2.le⟩
    rw [shifted_for_point] at Q
    exact Q.differentiableAt.differentiableWithinAt
  exact hd.analyticOnNhd hOpen w hw

/-- Any local representative of the unique lens offset has the stated
regularity. The physical abscissa x=χ+δ is analytic, even when the
baseline χ is known only to be C². The transverse bound uses the
actual complex derivative L, without changing side labels. -/
theorem signed_offset_regular
    {l L : ℂ→ℂ} {χ δ : ℝ→ℝ} {Y : Set ℝ}
    {σ η m M y ρ c₁ : ℝ}
    (B : HorizontalStrip l L χ Y σ η m M) (hy : y∈interior Y)
    (hχ : ContDiffAt ℝ 2 χ y)
    (hρ : 0<ρ) (hc₁ : 0<c₁) (hwidth : c₁*ρ<m*η) (right : Bool)
    (hsol : ∀ᶠ t in 𝓝 y,
      δ t∈Icc (-η) η ∧ horizontalHeight l χ t (δ t)=σ*(sideSign right*(c₁*ρ))) :
    let x := fun t => χ t+δ t
    let z := shiftedPoint χ y (δ y)
    AnalyticAt ℝ x y ∧ ContDiffAt ℝ 2 δ y ∧
      HasDerivAt x (-(L z).re/(L z).im) y ∧ |deriv x y|≤‖L z‖/m := by
  intro x z
  let k := σ*(sideSign right*(c₁*ρ))
  have hyY : y∈Y := interior_subset hy
  have H := hsol.self_of_nhds
  have hB := (horizontal_offset_existsUnique B hyY hρ hc₁ hwidth.le right).2 _ H.1 H.2
  have ha : |δ y|≤c₁*ρ/m := by rw [hB.2.2]; exact hB.2.1
  have hdY : δ y∈Ioo (-η) η := abs_lt.mp
    (ha.trans_lt ((div_lt_iff₀ B.hm).mpr (by simpa only [mul_comm] using hwidth)))
  have hl := analyticAt_shiftedPoint_of_strip B hy hχ.continuousAt hdY
  let F (w : ℂ) := ((-σ:ℝ):ℂ)*I*(l w-(k:ℂ)*I)
  let D := ((-σ:ℝ):ℂ)*I*L z
  have hF : AnalyticAt ℂ F z := analyticAt_const.mul (hl.sub analyticAt_const)
  have hD : HasDerivAt F D z :=
    ((B.hder y hyY (δ y) H.1).sub_const ((k:ℂ)*I)).const_mul (((-σ:ℝ):ℂ)*I)
  have HD : D.re=σ*(L z).im := by
    simp [D,Complex.mul_re,Complex.mul_im]
  have hDpos : 0<D.re := by
    rw [HD]
    exact B.hm.trans_le (B.hbound y hyY _ H.1).1
  have HF (w : ℂ) : (F w).re=σ*((l w).im-k) := by
    simp [F,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  have hz0 : (F z).re=0 := by
    rw [HF]
    rcases hsol.self_of_nhds with ⟨_,H0⟩
    change (l z).im=k at H0
    rw [H0,sub_self,mul_zero]
  have hs0 : σ≠0 := by rcases B.hσ with hs|hs <;> simp [hs]
  have hz_im : z.im=y := shifted_im χ y (δ y)
  have hC : ContinuousAt (fun w : ℂ => w.re-χ w.im) z :=
    Complex.continuous_re.continuousAt.sub
      ((show ContinuousAt χ z.im by simpa only [hz_im] using hχ.continuousAt).comp
        Complex.continuous_im.continuousAt)
  have hE : z.re-χ z.im∈Ioo (-η) η := by simpa [z] using hdY
  have hEv : ∀ᶠ w : ℂ in 𝓝 z, w.re-χ w.im∈Ioo (-η) η :=
    hC.tendsto.eventually (isOpen_Ioo.mem_nhds hE)
  have hIm : Tendsto Complex.im (𝓝 z) (𝓝 y) := by
    simpa only [hz_im] using (Complex.continuous_im.continuousAt (x:=z)).tendsto
  have hUni : ∀ᶠ w in 𝓝 z, (F w).re=0 → x w.im=w.re := by
    filter_upwards [hIm.eventually hsol,hIm.eventually (mem_interior_iff_mem_nhds.mp hy),hEv]
      with w Hw hyw hδw hF₀
    rw [HF] at hF₀
    have H0 : (l w).im=k := sub_eq_zero.mp ((mul_eq_zero.mp hF₀).resolve_left hs0)
    have hW : horizontalHeight l χ w.im (w.re-χ w.im)=k := by
      unfold horizontalHeight
      rwa [shifted_for_point]
    have hEq := (horizontal_offset_existsUnique B hyw hρ hc₁ hwidth.le right).1.unique
      Hw ⟨⟨hδw.1.le,hδw.2.le⟩,hW⟩
    unfold x
    linarith only [hEq]
  have hXa : AnalyticAt ℝ x y := by
    simpa only [hz_im] using analytic_level_graph hF hD hDpos hz0 hUni
  have hδC : ContDiffAt ℝ 2 δ y := by
    have HH : ContDiffAt ℝ 2 (fun t => x t-χ t) y := hXa.contDiffAt.sub hχ
    simpa only [x,add_sub_cancel_left] using HH
  have hxD : HasDerivAt x (deriv x y) y := hXa.differentiableAt.hasDerivAt
  have hG := graphPoint_hasDerivAt hxD
  have hGz : graphPoint x y=z := (shifted_eq_graphPoint χ δ y).symm
  have hlD : HasDerivAt l (L z) (graphPoint x y) := by rw [hGz]; exact B.hder y hyY _ H.1
  have hCpl : HasDerivAt (fun t => (l (graphPoint x t)).im) ((L z).re+(L z).im*deriv x y) y := by
    simpa only [Function.comp_def,Complex.imCLM_apply,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,add_zero,zero_add,mul_one] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hlD.comp y hG)
  have hEql : (fun t => (l (graphPoint x t)).im)=ᶠ[𝓝 y] (fun _ => k) := by
    filter_upwards [hsol] with t ht
    simpa only [← shifted_eq_graphPoint χ δ t,horizontalHeight,x] using ht.2
  have hS := hCpl.unique ((hasDerivAt_const y k).congr_of_eventuallyEq hEql)
  have hIm : (L z).im≠0 := by
    intro E
    have HH := (B.hbound y hyY _ H.1).1
    rw [E,mul_zero] at HH
    linarith only [HH,B.hm]
  have hDx : deriv x y= -(L z).re/(L z).im := by
    apply (eq_div_iff hIm).mpr
    rw [mul_comm]
    linarith only [hS]
  have hM : m≤|(L z).im| := ((B.hbound y hyY _ H.1).1).trans (by
    rcases B.hσ with hs|hs
    · simpa only [hs,one_mul] using le_abs_self (L z).im
    · simpa only [hs,neg_mul,one_mul] using neg_le_abs (L z).im)
  refine ⟨hXa,hδC,hDx ▸ hxD,?_⟩
  rw [hDx,abs_div,abs_neg]
  exact div_le_div₀ (norm_nonneg _) (Complex.abs_re_le_norm _) B.hm hM

/-- Conventional choice of the existing unique strip offset; the
default outside the domain does not enter any regularity theorem. -/
def horizontalOffset (l : ℂ→ℂ) (χ : ℝ→ℝ) (η k y : ℝ) : ℝ := by
  classical
  exact if H : ∃ s∈Icc (-η) η, horizontalHeight l χ y s=k then H.choose else 0

/-- Ready-to-apply regularity of the actual chosen side. Existence and
the strict collar bound come from the original horizontal overlap. -/
theorem chosen_horizontalOffset_regular
    {l L : ℂ→ℂ} {χ : ℝ→ℝ} {Y : Set ℝ}
    {σ η m M y ρ c₁ : ℝ}
    (B : HorizontalStrip l L χ Y σ η m M) (hy : y∈interior Y)
    (hχ : ContDiffAt ℝ 2 χ y)
    (hρ : 0<ρ) (hc₁ : 0<c₁) (hwidth : c₁*ρ<m*η) (right : Bool) :
    let δ := horizontalOffset l χ η (σ*(sideSign right*(c₁*ρ)))
    let x := fun t => χ t+δ t
    let z := shiftedPoint χ y (δ y)
    AnalyticAt ℝ x y ∧ ContDiffAt ℝ 2 δ y ∧
      HasDerivAt x (-(L z).re/(L z).im) y ∧ |deriv x y|≤‖L z‖/m := by
  apply signed_offset_regular B hy hχ hρ hc₁ hwidth right
  filter_upwards [mem_interior_iff_mem_nhds.mp hy] with t ht
  have H := (horizontal_offset_existsUnique B ht hρ hc₁ hwidth.le right).1.exists
  unfold horizontalOffset
  rw [dite_eq_left H]
  exact H.choose_spec


private theorem analytic_level_second
    {l : ℂ→ℂ} {x : ℝ→ℝ} {y k : ℝ}
    (hx : AnalyticAt ℝ x y) (hl : AnalyticAt ℂ l (graphPoint x y))
    (hLev : (fun t => (l (graphPoint x t)).im)=ᶠ[𝓝 y] (fun _ => k))
    (hIm : (deriv l (graphPoint x y)).im≠0) :
    deriv (deriv x) y=
      -(deriv (deriv l) (graphPoint x y)*(((deriv x y:ℝ):ℂ)+I)^2).im/
        (deriv l (graphPoint x y)).im := by
  let γ := graphPoint x
  let z := γ y
  let V (t : ℝ) := ((deriv x t:ℝ):ℂ)+I
  let D := deriv l
  let A := (deriv D z*(V y)^2).im
  have hxD : HasDerivAt x (deriv x y) y := hx.differentiableAt.hasDerivAt
  have hg := graphPoint_hasDerivAt hxD
  have hxDD : HasDerivAt (deriv x) (deriv (deriv x) y) y := hx.deriv.differentiableAt.hasDerivAt
  have hV : HasDerivAt V ((deriv (deriv x) y:ℝ):ℂ) y := hxDD.ofReal_comp.add_const I
  have HD : HasDerivAt D (deriv D z) (γ y) := hl.deriv.differentiableAt.hasDerivAt
  have J := (HD.comp y hg).mul hV
  have hJ : HasDerivAt (fun t => (D (γ t)*V t).im) (A+(D z).im*deriv (deriv x) y) y := by
    have H := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y J
    convert H using 1
    · rfl
    change A+(D z).im*deriv (deriv x) y = (deriv D z*V y*V y+D z*((deriv (deriv x) y:ℝ):ℂ)).im
    unfold A
    rw [show deriv D z*V y*V y=deriv D z*(V y)^2 by ring]
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
  have hL : ∀ᶠ t in 𝓝 y, AnalyticAt ℂ l (γ t) := hg.continuousAt.tendsto.eventually hl.eventually_analyticAt
  have hE : (fun t => (D (γ t)*V t).im)=ᶠ[𝓝 y] (fun _ => (0:ℝ)) := by
    filter_upwards [hL,hx.eventually_analyticAt,hLev.eventuallyEq_nhds] with t ht htX htLev
    have Ht : HasDerivAt x (deriv x t) t := htX.differentiableAt.hasDerivAt
    have HΓ := graphPoint_hasDerivAt Ht
    have Hl : HasDerivAt l (D (γ t)) (γ t) := ht.differentiableAt.hasDerivAt
    have Hp := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (Hl.comp t HΓ)
    have H0 := (hasDerivAt_const t k).congr_of_eventuallyEq htLev
    exact Hp.unique H0
  have H := hJ.unique ((hasDerivAt_const y 0).congr_of_eventuallyEq hE)
  change deriv (deriv x) y= -A/(D z).im
  apply (eq_div_iff hIm).mpr
  rw [mul_comm]
  linarith only [H]

/-- Second derivative of the same physical abscissa, not of its arbitrary
extension outside the strip. The curvature sign is taken after the
complex product with the square of the tangent. -/
theorem signed_offset_secondFormula
    {l L : ℂ→ℂ} {χ δ : ℝ→ℝ} {Y : Set ℝ}
    {σ η m M y ρ c₁ : ℝ}
    (B : HorizontalStrip l L χ Y σ η m M) (hy : y∈interior Y)
    (hχ : ContDiffAt ℝ 2 χ y)
    (hρ : 0<ρ) (hc₁ : 0<c₁) (hwidth : c₁*ρ<m*η) (right : Bool)
    (hsol : ∀ᶠ t in 𝓝 y,
      δ t∈Icc (-η) η ∧ horizontalHeight l χ t (δ t)=σ*(sideSign right*(c₁*ρ))) :
    let x := fun t => χ t+δ t
    let z := shiftedPoint χ y (δ y)
    deriv (deriv x) y= -(deriv (deriv l) z*(((deriv x y:ℝ):ℂ)+I)^2).im/(L z).im := by
  intro x z
  have hX := (signed_offset_regular B hy hχ hρ hc₁ hwidth right hsol).1
  have hyY : y∈Y := interior_subset hy
  have HY := hsol.self_of_nhds
  have hB := (horizontal_offset_existsUnique B hyY hρ hc₁ hwidth.le right).2 _ HY.1 HY.2
  have HA : |δ y|<η := by
    rw [hB.2.2]
    exact hB.2.1.trans_lt ((div_lt_iff₀ B.hm).mpr (by simpa only [mul_comm] using hwidth))
  have hl := analyticAt_shiftedPoint_of_strip B hy hχ.continuousAt (abs_lt.mp HA)
  have hGz : graphPoint x y=z := (shifted_eq_graphPoint χ δ y).symm
  have HD : deriv l z=L z := (B.hder y hyY _ HY.1).deriv
  have hIm : (L z).im≠0 := by
    intro E
    have HH := (B.hbound y hyY _ HY.1).1
    rw [E,mul_zero] at HH
    linarith only [HH,B.hm]
  have HH : (fun t => (l (graphPoint x t)).im)=ᶠ[𝓝 y] (fun _ => σ*(sideSign right*(c₁*ρ))) := by
    filter_upwards [hsol] with t ht
    simpa only [← shifted_eq_graphPoint χ δ t,horizontalHeight,x] using ht.2
  have HIm : (deriv l (graphPoint x y)).im≠0 := by rwa [hGz,HD]
  have hLx : AnalyticAt ℂ l (graphPoint x y) := by rw [hGz]; exact hl
  have HX : AnalyticAt ℝ x y := hX
  have Hreg := analytic_level_second HX hLx HH HIm
  rwa [hGz,HD] at Hreg


/-- Uniform second-derivative budget from the transverse lower bound
and local complex derivative bounds A and K. -/
theorem signed_offset_second_le
    {l L : ℂ→ℂ} {χ δ : ℝ→ℝ} {Y : Set ℝ}
    {σ η m M y ρ c₁ A K : ℝ}
    (B : HorizontalStrip l L χ Y σ η m M) (hy : y∈interior Y)
    (hχ : ContDiffAt ℝ 2 χ y)
    (hρ : 0<ρ) (hc₁ : 0<c₁) (hwidth : c₁*ρ<m*η) (right : Bool)
    (hsol : ∀ᶠ t in 𝓝 y,
      δ t∈Icc (-η) η ∧ horizontalHeight l χ t (δ t)=σ*(sideSign right*(c₁*ρ))) :
    let x := fun t => χ t+δ t
    let z := shiftedPoint χ y (δ y)
    ‖L z‖≤A → ‖deriv (deriv l) z‖≤K →
    |deriv (deriv x) y|≤K*(1+(A/m)^2)/m := by
  intro x z hA hK
  have H₁ : |deriv x y|≤A/m :=
    (signed_offset_regular B hy hχ hρ hc₁ hwidth right hsol).2.2.2.trans
      (div_le_div_of_nonneg_right hA B.hm.le)
  have HI : m≤|(L z).im| :=
    ((B.hbound y (interior_subset hy) _ hsol.self_of_nhds.1).1).trans (by
      rcases B.hσ with hs|hs
      · simpa only [hs,one_mul] using le_abs_self (L z).im
      · simpa only [hs,neg_mul,one_mul] using neg_le_abs (L z).im)
  let V := ((deriv x y:ℝ):ℂ)+I
  have HV : ‖V‖^2≤1+(A/m)^2 := by
    have H := pow_le_pow_left₀ (abs_nonneg _) H₁ 2
    rw [sq_abs] at H
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [V,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,add_zero,zero_add]
    nlinarith only [H]
  have F : deriv (deriv x) y= -(deriv (deriv l) z*V^2).im/(L z).im :=
    signed_offset_secondFormula B hy hχ hρ hc₁ hwidth right hsol
  rw [F,abs_div,abs_neg]
  apply div_le_div₀ (by positivity [(norm_nonneg _).trans hK]) ?_ B.hm HI
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul,norm_pow]
  exact mul_le_mul hK HV (by positivity) ((norm_nonneg _).trans hK)


end
end Nuttall.DeficitI.LensOffsetRegular

#print axioms Nuttall.DeficitI.LensOffsetRegular.analyticAt_shiftedPoint_of_strip

#print axioms Nuttall.DeficitI.LensOffsetRegular.signed_offset_regular
#print axioms Nuttall.DeficitI.LensOffsetRegular.chosen_horizontalOffset_regular

#print axioms Nuttall.DeficitI.LensOffsetRegular.signed_offset_secondFormula

#print axioms Nuttall.DeficitI.LensOffsetRegular.signed_offset_second_le
