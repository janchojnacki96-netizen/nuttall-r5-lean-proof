import Nuttall.LimitTwoJacobiRootMass
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Canonical logarithm on each half-plane beyond the root strip.
The definition retains actual multiplicities without ordering the roots. -/
namespace Nuttall.LimitTwo

open Complex Filter Set Metric
open scoped Topology

noncomputable def rootStripLog (s : Multiset ℂ) (a : ℝ) (w : ℂ) : ℂ :=
  (s.map fun ρ => Complex.log (w-ρ/(a:ℂ))-Complex.log w).sum

noncomputable def rootStripSlope (s : Multiset ℂ) (a : ℝ) (w : ℂ) : ℂ :=
  (s.map fun ρ => (w-ρ/(a:ℂ))⁻¹-w⁻¹).sum

private theorem norms_of_rootStrip {w b : ℂ} {c : ℝ} (_hc : 0 < c)
    (hw : c ≤ |w.im|) (hb : |b.im| ≤ c/2) :
    c ≤ ‖w‖ ∧ c/2 ≤ ‖w-b‖ :=
  ⟨hw.trans (abs_im_le_norm _),
    (show c/2 ≤ |(w-b).im| by
      rw [Complex.sub_im]
      linarith only [abs_sub_abs_le_abs_sub w.im b.im,hw,hb]).trans (abs_im_le_norm _)⟩

private theorem rootStripSlope_term_le {w b : ℂ} {c : ℝ} (hc : 0 < c)
    (hw : c ≤ |w.im|) (hb : |b.im| ≤ c/2) :
    ‖(w-b)⁻¹-w⁻¹‖ ≤ max (2/c^2) (3/c) * min 1 ‖b‖ := by
  obtain ⟨hw',hb'⟩ := norms_of_rootStrip hc hw hb
  have hw₀ : 0 < ‖w‖ := hc.trans_le hw'
  have hb₀ : 0 < ‖w-b‖ := (half_pos hc).trans_le hb'
  have hW : w ≠ 0 := norm_pos_iff.mp hw₀
  have hB : w-b ≠ 0 := norm_pos_iff.mp hb₀
  have hDen : c^2/2 ≤ ‖w-b‖*‖w‖ := calc
    _ = (c/2)*c := by ring
    _ ≤ _ := by gcongr
  rcases le_total ‖b‖ 1 with h | h
  · rw [min_eq_right h]
    have E : (w-b)⁻¹-w⁻¹=b/((w-b)*w) := by field_simp; ring
    rw [E,norm_div,norm_mul]
    calc
      _ ≤ ‖b‖/(c^2/2) := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hDen
      _ = (2/c^2)*‖b‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)
  · rw [min_eq_left h,mul_one]
    apply (norm_sub_le _ _).trans
    rw [norm_inv,norm_inv,← one_div,← one_div]
    calc
      _ ≤ 1/(c/2)+1/c := add_le_add
        (div_le_div_of_nonneg_left zero_le_one (half_pos hc) hb')
        (div_le_div_of_nonneg_left zero_le_one hc hw')
      _ = 3/c := by ring
      _ ≤ _ := le_max_right ..

private theorem im_div_ofReal_pos (b : ℂ) {a : ℝ} (ha : 0 < a) :
    |(b/(a:ℂ)).im| = |b.im|/a := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im]
  simp only [Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,abs_mul,
    abs_of_pos (inv_pos.mpr ha),div_eq_mul_inv]

/-- Each log is taken on the standard slit plane, separately for the
root shift and the base point; the sum thus has the exact product as
its exponential even when the total phase crosses the principal cut. -/
theorem exp_rootStripLog (s : Multiset ℂ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {w : ℂ} (hw : c ≤ |w.im|) (h : ∀ ρ ∈ s, |ρ.im| ≤ a*c/2) :
    Complex.exp (rootStripLog s a w) = (s.map fun ρ => 1-ρ/((a:ℂ)*w)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [rootStripLog]
  | cons ρ s ih =>
    have hb : |(ρ/(a:ℂ)).im| ≤ c/2 := by
      rw [im_div_ofReal_pos _ ha]
      apply (div_le_iff₀ ha).mpr
      linarith only [h ρ (Multiset.mem_cons_self _ _)]
    obtain ⟨hw',hb'⟩ := norms_of_rootStrip hc hw hb
    have hw₀ : w ≠ 0 := norm_pos_iff.mp (hc.trans_le hw')
    have hb₀ : w-ρ/(a:ℂ) ≠ 0 := norm_pos_iff.mp ((half_pos hc).trans_le hb')
    have ha₀ : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    simp only [rootStripLog,Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons,Complex.exp_add]
    rw [show Complex.exp ((s.map fun z => Complex.log (w-z/(a:ℂ))-Complex.log w).sum) =
        _ from ih (fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ))]
    congr 1
    rw [Complex.exp_sub,Complex.exp_log hb₀,Complex.exp_log hw₀]
    field_simp

theorem hasDerivAt_rootStripLog (s : Multiset ℂ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {w : ℂ} (hw : c ≤ |w.im|) (h : ∀ ρ ∈ s, |ρ.im| ≤ a*c/2) :
    HasDerivAt (rootStripLog s a) (rootStripSlope s a w) w := by
  induction s using Multiset.induction_on with
  | empty =>
    have HE : rootStripLog (0:Multiset ℂ) a = fun _ : ℂ => (0:ℂ) := by
      funext v; simp [rootStripLog]
    rw [HE]
    simp only [rootStripSlope,Multiset.map_zero,Multiset.sum_zero]
    exact hasDerivAt_const w (0:ℂ)
  | cons ρ s ih =>
    let b := ρ/(a:ℂ)
    have hb : |b.im| ≤ c/2 := by
      rw [show b=ρ/(a:ℂ) from rfl,im_div_ofReal_pos _ ha]
      apply (div_le_iff₀ ha).mpr
      linarith only [h ρ (Multiset.mem_cons_self _ _)]
    have hw' : w ∈ slitPlane :=
      mem_slitPlane_iff.mpr (Or.inr (abs_pos.mp (hc.trans_le hw)))
    have hI : (w-b).im ≠ 0 := by
      intro H
      have E : w.im=b.im := sub_eq_zero.mp (by simpa only [Complex.sub_im] using H)
      rw [E] at hw
      linarith only [hw,hb,hc]
    have hb' : w-b ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hI)
    have H := (Complex.hasDerivAt_log hb').comp w ((hasDerivAt_id w).sub_const b)
    have HH : HasDerivAt (fun v : ℂ => Complex.log (v-b)-Complex.log v)
        ((w-b)⁻¹-w⁻¹) w := by
      convert H.sub (Complex.hasDerivAt_log hw') using 1 <;> simp [Function.comp_def]
      funext v
      rfl
    have HE : rootStripLog (ρ ::ₘ s) a =
      ((fun v : ℂ => Complex.log (v-b)-Complex.log v) + rootStripLog s a) := by
      funext v
      simp [rootStripLog,b]
    rw [HE]
    simp only [rootStripSlope,Multiset.map_cons,Multiset.sum_cons]
    exact HH.add (ih (fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ)))

theorem rootStripSlope_norm_le (s : Multiset ℂ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {w : ℂ} (hw : c ≤ |w.im|) (h : ∀ ρ ∈ s, |ρ.im| ≤ a*c/2) :
    ‖rootStripSlope s a w‖ ≤ max (2/c^2) (3/c) * (s.map fun ρ => min 1 (‖ρ‖/a)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [rootStripSlope]
  | cons ρ s ih =>
    have hb : |(ρ/(a:ℂ)).im| ≤ c/2 := by
      rw [im_div_ofReal_pos _ ha]
      apply (div_le_iff₀ ha).mpr
      linarith only [h ρ (Multiset.mem_cons_self _ _)]
    have H := rootStripSlope_term_le hc hw hb
    rw [norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at H
    simp only [rootStripSlope,Multiset.map_cons,Multiset.sum_cons]
    apply (norm_add_le _ _).trans
    rw [mul_add]
    exact add_le_add H (ih (fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ)))

theorem rootStripSlope_differentiableOn (s : Multiset ℂ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (h : ∀ ρ ∈ s, |ρ.im| ≤ a*c/2) :
    DifferentiableOn ℂ (rootStripSlope s a) {w | c ≤ |w.im|} := by
  induction s using Multiset.induction_on with
  | empty =>
    have HE : rootStripSlope (0:Multiset ℂ) a = fun _ : ℂ => (0:ℂ) := by
      funext v; simp [rootStripSlope]
    rw [HE]
    exact differentiableOn_const (0:ℂ)
  | cons ρ s ih =>
    intro w hw
    have hw' : c ≤ |w.im| := hw
    have hb : |(ρ/(a:ℂ)).im| ≤ c/2 := by
      rw [im_div_ofReal_pos _ ha]
      apply (div_le_iff₀ ha).mpr
      linarith only [h ρ (Multiset.mem_cons_self _ _)]
    obtain ⟨hw₁,hb₁⟩ := norms_of_rootStrip hc hw' hb
    have hw₀ : w ≠ 0 := norm_pos_iff.mp (hc.trans_le hw₁)
    have hb₀ : w-ρ/(a:ℂ) ≠ 0 := norm_pos_iff.mp ((half_pos hc).trans_le hb₁)
    have Hd : DifferentiableAt ℂ (fun w : ℂ => w-ρ/(a:ℂ)) w := by fun_prop
    have HH : DifferentiableWithinAt ℂ (fun v : ℂ => (v-ρ/(a:ℂ))⁻¹-v⁻¹)
        {v | c ≤ |v.im|} w :=
      ((Hd.inv hb₀).sub (differentiableAt_id.inv hw₀)).differentiableWithinAt
    have HI := ih (fun ρ hρ => h ρ (Multiset.mem_cons_of_mem hρ)) w hw
    have HE : rootStripSlope (ρ ::ₘ s) a =
      ((fun v : ℂ => (v-ρ/(a:ℂ))⁻¹-v⁻¹) + rootStripSlope s a) := by
      funext v
      simp [rootStripSlope]
    rw [HE]
    exact HH.add HI


/-- Uniform Cauchy estimate for all positive order derivatives of the
canonical spectral logarithm. The zeroth order is intentionally not
included (the full real log can grow if remote roots are present). -/
theorem rootStripLog_positive_deriv_le (s : Multiset ℂ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {w : ℂ} (hw : c ≤ |w.im|) (h : ∀ ρ ∈ s, |ρ.im| ≤ a*c/4) (k : ℕ) :
    ‖iteratedDeriv (k+1) (rootStripLog s a) w‖ ≤
      ((k.factorial:ℝ)*max (2/(c/2)^2) (3/(c/2))/(c/2)^k) *
        (s.map fun ρ => min 1 (‖ρ‖/a)).sum := by
  let U : Set ℂ := {v | c/2 ≤ |v.im|}
  let A := max (2/(c/2)^2) (3/(c/2))
  let M := (s.map fun ρ => min 1 (‖ρ‖/a)).sum
  have hsmall : ∀ ρ ∈ s, |ρ.im| ≤ a*(c/2)/2 := by
    intro ρ hρ
    simpa only [show a*(c/2)/2=a*c/4 by ring] using h ρ hρ
  have hBall : closedBall w (c/2) ⊆ U := by
    intro v hv
    have hIm : |w.im| ≤ |v.im|+c/2 := calc
      _ = |v.im+(w-v).im| := by rw [Complex.sub_im]; congr 1; ring
      _ ≤ |v.im|+|(w-v).im| := abs_add_le _ _
      _ ≤ _ := add_le_add le_rfl ((Complex.abs_im_le_norm _).trans
        (by rw [← dist_eq_norm,dist_comm]; exact hv))
    change c/2 ≤ |v.im|
    linarith only [hIm,hw]
  have hEq : deriv (rootStripLog s a) =ᶠ[𝓝 w] rootStripSlope s a := by
    filter_upwards [closedBall_mem_nhds w (half_pos hc)] with v hv
    exact (hasDerivAt_rootStripLog s ha (half_pos hc) (hBall hv) hsmall).deriv
  have HD := (rootStripSlope_differentiableOn s ha (half_pos hc) hsmall).diffContOnCl_ball hBall
  have HB (v : ℂ) (hv : v ∈ sphere w (c/2)) :
      ‖rootStripSlope s a v‖ ≤ A*M :=
    rootStripSlope_norm_le s ha (half_pos hc) (hBall (sphere_subset_closedBall hv)) hsmall
  rw [iteratedDeriv_succ',hEq.iteratedDeriv_eq k]
  exact (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (half_pos hc) HD HB).trans_eq (by
    unfold A M
    ring)


/-- The critical scale eventually dominates any fixed multiple of
q/log q, with a quarter-margin for a fixed strip offset. -/
theorem eventually_criticalScale_imaginary_margin (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ q : ℕ in atTop,
      2*(C*(q:ℝ)/Real.log q) ≤ (criticalWindowRadius q:ℝ)*c/4 := by
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hSqrt := Real.tendsto_sqrt_atTop.comp hLog
  filter_upwards [eventually_criticalFloor_bounds,
    hSqrt.eventually (eventually_ge_atTop (16*C/c))]
    with q HF hSC
  let L : ℝ := Real.log (q:ℝ)
  let B : ℝ := Real.sqrt L
  let S : ℝ := criticalLogScale q
  let a : ℝ := criticalWindowRadius q
  obtain ⟨hL₁,hS₁,ha,hqa,_⟩ := HF
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  have hS : 0 ≤ S := zero_le_one.trans hS₁
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hA : 0 ≤ a := by unfold a; positivity
  have hB2 : B^2=L := Real.sq_sqrt hL.le
  have hSB : S ≤ B := by
    apply (Real.le_sqrt hS hL.le).mpr
    unfold S criticalLogScale
    rw [Real.sq_sqrt (Real.log_nonneg hL₁)]
    linarith only [Real.log_le_sub_one_of_pos hL]
  have hSC' : 16*C ≤ c*B := by
    simpa [B,L,Function.comp_def,mul_comm] using (div_le_iff₀ hc).mp hSC
  have hScale : 16*C*S ≤ c*L := calc
    _ ≤ 16*C*B := by gcongr
    _ ≤ (c*B)*B := mul_le_mul_of_nonneg_right hSC' hB
    _ = _ := by rw [← hB2]; ring
  change 2*(C*(q:ℝ)/L) ≤ a*c/4
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hL).mpr
  calc
    _ ≤ 2*(C*(2*a*S)) := by gcongr
    _ = (a/4)*(16*C*S) := by ring
    _ ≤ (a/4)*(c*L) := mul_le_mul_of_nonneg_left hScale (by positivity)
    _ = _ := by ring

/-- The full root strip is eventually contained in an arbitrarily
small fixed-scaled strip. The outer margin is reserved for Cauchy. -/
theorem eventually_thetaJacobiRootStrip_scaled_of_RR (T c : ℝ) (hc : 0 < c) :
    ∀ᶠ q : ℕ in atTop,
      ∀ r > q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t ∈ Ioc (0:ℝ) T, ∀ ρ ∈ (thetaJacobi q t).charpoly.roots,
          |ρ.im| ≤ (criticalWindowRadius q:ℝ)*c/4 := by
  obtain ⟨C,hC,H⟩ := eventually_thetaJacobi_strip_resolvent_of_RR T
  filter_upwards [H,eventually_criticalScale_imaginary_margin C c hC hc]
    with q HQ hMargin r hr hRR t ht ρ hρ
  exact ((HQ r hr hRR t ht).1 ρ
    ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hρ).eq_zero).trans hMargin

noncomputable def thetaMellinCanonicalLog (q : ℕ) (t : ℝ) (w : ℂ) : ℂ :=
  rootStripLog (thetaJacobi q t).charpoly.roots (criticalWindowRadius q:ℝ) w

/-- The exact scaled symbol admits the explicit canonical logarithm,
and every fixed positive spectral derivative is bounded by a constant
times the true root mass. This is (9.3), uniformly in t under original RR. -/
theorem eventually_thetaMellinCanonicalLog_of_RR (T c : ℝ) (hc : 0 < c) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r > q+1, reverseSignRegular (psi (2*q)) r →
        ∀ t ∈ Ioc (0:ℝ) T, ∀ w : ℂ, c ≤ |w.im| →
          let a := criticalWindowRadius q
          Complex.exp (thetaMellinCanonicalLog q t w) =
            frozenThetaInverseSymbol (Finset.range (q+1)) q t ((a:ℂ)*w) ∧
          ‖iteratedDeriv (k+1) (thetaMellinCanonicalLog q t) w‖ ≤ D*thetaJacobiRootMass q t := by
  let D : ℝ := ((k.factorial:ℝ)*max (2/(c/2)^2) (3/(c/2))/(c/2)^k)
  have hD : 0 < D := by
    have H : 0 < 3/(c/2) := by positivity
    unfold D
    exact div_pos (mul_pos (by positivity) (H.trans_le (le_max_right ..))) (by positivity)
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_thetaJacobiRootStrip_scaled_of_RR T c hc,eventually_criticalFloor_bounds]
    with q HQ HF r hr hRR t ht w hw a
  have ha : 0 < (a:ℝ) := by exact_mod_cast (show 0<a from zero_lt_one.trans_le HF.2.2.1)
  let s := (thetaJacobi q t).charpoly.roots
  have HS : ∀ ρ ∈ s, |ρ.im| ≤ (a:ℝ)*c/4 := HQ r hr hRR t ht
  have HW : w ≠ 0 := norm_pos_iff.mp (hc.trans_le (hw.trans (abs_im_le_norm _)))
  have hAW : (a:ℂ)*w ≠ 0 := mul_ne_zero (by exact_mod_cast ha.ne') HW
  have HS' : ∀ ρ ∈ s, |ρ.im| ≤ (a:ℝ)*c/2 := fun ρ hρ =>
    (HS ρ hρ).trans (by linarith only [mul_pos ha hc])
  refine ⟨?_,rootStripLog_positive_deriv_le s ha hc hw HS k⟩
  rw [frozenThetaInverseSymbol_eq_product_of_RR hRR (by omega) ht.1 hAW]
  exact exp_rootStripLog s ha hc hw HS'

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.exp_rootStripLog
#print axioms Nuttall.LimitTwo.hasDerivAt_rootStripLog
#print axioms Nuttall.LimitTwo.rootStripSlope_norm_le
#print axioms Nuttall.LimitTwo.rootStripLog_positive_deriv_le
#print axioms Nuttall.LimitTwo.eventually_thetaMellinCanonicalLog_of_RR
