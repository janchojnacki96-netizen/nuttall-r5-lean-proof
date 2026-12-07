import Nuttall.LimitTwoTailAvoidance
import Nuttall.LimitTwoGammaPositivePart
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Filter MeasureTheory Set
open scoped BigOperators

namespace Nuttall.LimitTwo

noncomputable def inverseMomentClippedDistance (U v u : ℝ) : ℝ :=
  min 1 (|u-v|/U)

noncomputable def inverseMomentClippedLog (U v u : ℝ) : ℝ :=
  -Real.log (inverseMomentClippedDistance U v u)

theorem inverseMomentClippedLog_nonneg {U : ℝ} (hU : 0 < U) (v u : ℝ) :
    0 ≤ inverseMomentClippedLog U v u := by
  unfold inverseMomentClippedLog inverseMomentClippedDistance
  exact neg_nonneg.mpr (Real.log_nonpos (le_min zero_le_one (div_nonneg (abs_nonneg _) hU.le))
    (min_le_left _ _))

/-- The full-line cost of one clipped logarithmic singularity. Translation
does not change the answer, and scaling multiplies it by U. -/
theorem inverseMomentClippedLog_integral {U : ℝ} (hU : 0 < U) (v : ℝ) :
    Integrable (inverseMomentClippedLog U v) ∧
      (∫ u, inverseMomentClippedLog U v u) = 2*U := by
  let I := Ioc (v-U) (v+U)
  let f := inverseMomentClippedLog U v
  let g := fun u => Real.log U - Real.log (u-v)
  have hlo : v-U ≤ v+U := by linarith
  have hi : IntegrableOn (fun u => Real.log (u-v)) I := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hlo).mp
    simpa only [sub_add_cancel] using (intervalIntegral.intervalIntegrable_log' (a := (v-U)-v) (b := (v+U)-v)).comp_sub_right v
  have hci : IntegrableOn (fun _ : ℝ => Real.log U) I := integrableOn_const (by
    simp [I, Real.volume_Ioc])
  have hg : Integrable (I.indicator g) := (integrable_indicator_iff measurableSet_Ioc).mpr (hci.sub hi)
  have he : f =ᵐ[volume] I.indicator g := by
    filter_upwards [(volume : Measure ℝ).ae_ne v] with u hu
    by_cases h : u ∈ I
    · have h₁ : |u-v| ≤ U := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
      have hh := (div_le_one hU).mpr h₁
      rw [Set.indicator_of_mem h]
      dsimp [f,g,inverseMomentClippedLog,inverseMomentClippedDistance]
      rw [min_eq_right hh, Real.log_div (abs_ne_zero.mpr (sub_ne_zero.mpr hu)) hU.ne',
        Real.log_abs]
      ring
    · have hh : U ≤ |u-v| := by
        by_contra! hlt
        have L := abs_lt.mp hlt
        exact h ⟨by linarith [L.1], by linarith [L.2]⟩
      rw [Set.indicator_of_notMem h]
      dsimp [f,inverseMomentClippedLog,inverseMomentClippedDistance]
      rw [min_eq_left ((le_div_iff₀ hU).mpr (by simpa using hh)), Real.log_one, neg_zero]
  refine ⟨hg.congr he.symm, ?_⟩
  change (∫ u, f u) = _
  rw [integral_congr_ae he, integral_indicator measurableSet_Ioc]
  change (∫ u in I, (fun _ => Real.log U) u - Real.log (u-v)) = _
  rw [integral_sub hci hi]
  have hlog : (∫ u in I, Real.log (u-v)) = 2*U*Real.log U - 2*U := by
    dsimp [I]
    rw [← intervalIntegral.integral_of_le hlo, intervalIntegral.integral_comp_sub_right,
      integral_log, show v+U-v = U by ring, show v-U-v = -U by ring, Real.log_neg_eq_log]
    ring
  have hmeasure : volume.real I = 2*U := by
    rw [measureReal_def]
    rw [show volume I = ENNReal.ofReal (2*U) by dsimp [I]; rw [Real.volume_Ioc]; congr 1; ring]
    exact ENNReal.toReal_ofReal (by positivity)
  rw [hlog, setIntegral_const, hmeasure, smul_eq_mul]
  ring

/-- A nonnegative unit interval cost has mean at most 6 on the
reference interval of length U/3, uniformly in the frozen node. -/
theorem inverseMomentClippedLog_reference {U : ℝ} (hU : 0 < U) (v : ℝ) :
    IntegrableOn (inverseMomentClippedLog U v) (Icc (U/3) (2*U/3)) ∧
    (∫ u in Icc (U/3) (2*U/3), inverseMomentClippedLog U v u) ≤ 2*U := by
  obtain ⟨h,E⟩ := inverseMomentClippedLog_integral hU v
  refine ⟨h.integrableOn, ?_⟩
  rw [← E]
  exact setIntegral_le_integral h
    (ae_of_all _ (inverseMomentClippedLog_nonneg hU v))

/-- Jensen via the tangent line to exp: the reference interval retains
mass with a constant exponential cost per frozen node, independent of
node spacing. No deletion intervals or factor n^n are needed. -/
theorem inverseMomentClippedProduct_reference {n : ℕ} (v : Fin n → ℝ)
    {U : ℝ} (hU : 0 < U) :
    (U/3)*Real.exp (-12*(n:ℝ)) ≤
      ∫ u in Icc (U/3) (2*U/3), ∏ j : Fin n, inverseMomentClippedDistance U (v j) u ^ 2 := by
  let I := Icc (U/3) (2*U/3)
  let f := fun u => ∏ j : Fin n, inverseMomentClippedDistance U (v j) u ^ 2
  let l := fun u => ∑ j : Fin n, inverseMomentClippedLog U (v j) u
  let c := Real.exp (-12*(n:ℝ))
  have hf : IntegrableOn f I := by
    apply Continuous.integrableOn_Icc
    dsimp [f,inverseMomentClippedDistance]
    fun_prop
  have hl : IntegrableOn l I := integrable_finsetSum _ fun i _ =>
    (inverseMomentClippedLog_reference hU (v i)).1
  have hp : (∫ u in I, l u) ≤ (n:ℝ)*(2*U) := by
    dsimp [l]
    rw [integral_finsetSum _ (fun j _ => (inverseMomentClippedLog_reference hU (v j)).1)]
    calc
      _ ≤ ∑ _j : Fin n, 2*U :=
        Finset.sum_le_sum fun j _ => (inverseMomentClippedLog_reference hU (v j)).2
      _ = _ := by simp
  have hmeasure : volume.real I = U/3 := by
    rw [measureReal_def]
    rw [show volume I = ENNReal.ofReal (U/3) by dsimp [I]; rw [Real.volume_Icc]; congr 1; ring]
    exact ENNReal.toReal_ofReal (by positivity)
  have hc : IntegrableOn (fun _ : ℝ => 1+12*(n:ℝ)) I := integrableOn_const (by
    simp [I,Real.volume_Icc])
  have hg : IntegrableOn (fun u => c*(1+12*(n:ℝ)-2*l u)) I :=
    (hc.sub (hl.const_mul 2)).const_mul c
  have he : ∀ᵐ u ∂(volume.restrict I), ∀ j, u ≠ v j := by
    rw [ae_all_iff]
    exact fun j => (volume.restrict I).ae_ne (v j)
  have hb : ∀ᵐ u ∂(volume.restrict I), c*(1+12*(n:ℝ)-2*l u) ≤ f u := by
    filter_upwards [he] with u hu
    have H (j : Fin n) : 0 < inverseMomentClippedDistance U (v j) u :=
      lt_min zero_lt_one (div_pos (abs_pos.mpr (sub_ne_zero.mpr (hu j))) hU)
    have E : f u = Real.exp (-2*l u) := by
      dsimp [f,l,inverseMomentClippedLog]
      rw [Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_congr rfl
      intro j _
      rw [show -2 * -Real.log (inverseMomentClippedDistance U (v j) u) =
          (2:ℕ)*Real.log (inverseMomentClippedDistance U (v j) u) by norm_num,
        Real.exp_nat_mul, Real.exp_log (H j)]
    rw [E]
    calc
      _ ≤ c*Real.exp (12*(n:ℝ)-2*l u) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (12*(n:ℝ)-2*l u)])
          (Real.exp_nonneg _)
      _ = _ := by dsimp [c]; rw [← Real.exp_add]; congr 1; ring
  change _ ≤ ∫ u in I, f u
  refine le_trans ?_ (integral_mono_ae hg hf hb)
  rw [integral_const_mul, integral_sub hc (hl.const_mul 2), integral_const_mul,
    setIntegral_const, hmeasure, smul_eq_mul]
  change (U/3)*c ≤ c*((U/3)*(1+12*(n:ℝ))-2*(∫ u in I, l u))
  rw [mul_comm (U/3) c]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  linarith only [hp]

noncomputable def inverseMomentPairWeight (v u : ℝ) : ℝ :=
  |u-v| * |Real.exp (4*u)-Real.exp (4*v)|

noncomputable def inverseMomentPairScale (U δ v : ℝ) : ℝ :=
  (U+v)*Real.exp (4*max v (δ*U))

private theorem exp_gap_factor (u v : ℝ) :
    |Real.exp (4*u)-Real.exp (4*v)| =
      Real.exp (4*max u v)*(1-Real.exp (-4*|u-v|)) := by
  by_cases h : v ≤ u
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
    rw [mul_sub, mul_one, ← Real.exp_add, show 4*u + -4*(u-v) = 4*v by ring]
  · have hh := le_of_not_ge h
    rw [max_eq_right hh, abs_of_nonpos (sub_nonpos.mpr hh)]
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith)))]
    rw [mul_sub, mul_one, ← Real.exp_add, show 4*v + -4* -(u-v) = 4*u by ring]
    ring

/-- Uniform normalization of one pair in the small interval and on
the reference interval, with the same scale on both sides. -/
theorem inverseMomentPair_small_le {U δ v u : ℝ} (hU : 0 < U)
    (hδ : δ ≤ 1) (hv : 0 ≤ v) (hu : 0 ≤ u) (hut : u ≤ δ*U) :
    inverseMomentPairWeight v u ≤ inverseMomentPairScale U δ v := by
  have H : u ≤ U := hut.trans (by nlinarith only [mul_le_mul_of_nonneg_right hδ hU.le])
  have hd : |u-v| ≤ U+v := by rw [abs_le]; constructor <;> linarith
  have he : |Real.exp (4*u)-Real.exp (4*v)| ≤ Real.exp (4*max v (δ*U)) := by
    rw [abs_le]
    have h₁ := Real.exp_le_exp.mpr (show 4*u ≤ 4*max v (δ*U) by
      linarith [hut.trans (le_max_right v (δ*U))])
    have h₂ := Real.exp_le_exp.mpr (show 4*v ≤ 4*max v (δ*U) by
      linarith [le_max_left v (δ*U)])
    constructor <;> linarith [Real.exp_pos (4*u), Real.exp_pos (4*v)]
  exact mul_le_mul hd he (abs_nonneg _) (by positivity)

theorem inverseMomentPair_reference_le {U δ v u : ℝ} (hU : 1 ≤ U)
    (hδ : δ ≤ 1/3) (hv : 0 ≤ v) (hu : u ∈ Icc (U/3) (2*U/3)) :
    (4/15)*inverseMomentPairScale U δ v *
      (inverseMomentClippedDistance U v u)^2 ≤ inverseMomentPairWeight v u := by
  let a := inverseMomentClippedDistance U v u
  have hU0 : 0 < U := by linarith
  have ha0 : 0 ≤ a := le_min zero_le_one (div_nonneg (abs_nonneg _) hU0.le)
  have ha1 : a ≤ 1 := min_le_left _ _
  have had : a*U ≤ |u-v| := (le_div_iff₀ hU0).mp (min_le_right _ _)
  have habs : a ≤ |u-v| := by
    have H := mul_le_mul_of_nonneg_left hU ha0
    linarith
  have H : (U+v)*a/3 ≤ |u-v| := by
    by_cases h : v ≤ 2*U
    · nlinarith only [had, mul_le_mul_of_nonneg_right h ha0]
    · have hlt : u < v := by linarith [hu.2]
      rw [abs_of_neg (sub_neg.mpr hlt)]
      nlinarith only [hu.2, hlt, show 2*U ≤ v by linarith,
        mul_le_mul_of_nonneg_left ha1 (show 0 ≤ U+v by positivity)]
  have he : (4/5)*a ≤ 1-Real.exp (-4*|u-v|) := by
    have K := normalized_exp_factor_lower (u := 0) (v := |u-v|) ha0 ha1
      (by simpa only [zero_sub, abs_neg, abs_abs] using habs)
    rw [zero_sub, abs_of_nonpos (sub_nonpos.mpr (by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [abs_nonneg (u-v)])))] at K
    rw [show (4:ℝ)* -|u-v| = -4*|u-v| by ring] at K
    linarith
  have hmax : max v (δ*U) ≤ max u v := by
    apply max_le (le_max_right _ _)
    apply le_trans _ (le_max_left _ _)
    nlinarith only [hu.1, mul_le_mul_of_nonneg_right hδ hU0.le]
  have hExp := Real.exp_le_exp.mpr (show 4*max v (δ*U) ≤ 4*max u v by linarith)
  have hEE : Real.exp (4*max v (δ*U))*((4/5)*a) ≤
      Real.exp (4*max u v)*(1-Real.exp (-4*|u-v|)) :=
    mul_le_mul hExp he (by positivity) (Real.exp_nonneg _)
  unfold inverseMomentPairWeight
  rw [exp_gap_factor]
  convert mul_le_mul H hEE
    (show 0 ≤ Real.exp (4*max v (δ*U))*((4/5)*a) by positivity)
    (abs_nonneg _) using 1
  dsimp [inverseMomentPairScale, a]
  ring

noncomputable def inverseMomentSlice {p : ℕ} (X : ℝ) (v : Fin p → ℝ) (a : ℕ) (u : ℝ) : ℝ :=
  u^a * Real.exp (5*u-X*Real.exp (4*u)) * ∏ j : Fin p, inverseMomentPairWeight (v j) u

theorem inverseMomentSlice_continuous {p : ℕ} (X : ℝ) (v : Fin p → ℝ) (a : ℕ) :
    Continuous (inverseMomentSlice X v a) := by
  unfold inverseMomentSlice inverseMomentPairWeight
  fun_prop

theorem inverseMomentSlice_nonneg {p : ℕ} (X : ℝ) (v : Fin p → ℝ) (a : ℕ) {u : ℝ}
    (hu : 0 ≤ u) : 0 ≤ inverseMomentSlice X v a u := by
  unfold inverseMomentSlice inverseMomentPairWeight
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)

/-- Upper mass of the small interval, for the power already shifted by k. -/
theorem inverseMomentSlice_small_le {p : ℕ} (v : Fin p → ℝ) (hv : ∀ i, 0 ≤ v i)
    (a : ℕ) {U δ X : ℝ} (hU : 0 < U) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hX : 0 ≤ X) :
    let M := ∏ j : Fin p, inverseMomentPairScale U δ (v j)
    (∫ u in Icc 0 (δ*U), inverseMomentSlice X v a u) ≤
      (Real.exp (5*(δ*U))*M) * ((δ*U)^(a+1)/((a+1:ℕ):ℝ)) := by
  dsimp only
  let M := ∏ j : Fin p, inverseMomentPairScale U δ (v j)
  let c := Real.exp (5*(δ*U))*M
  have E : (∫ u in Icc (0:ℝ) (δ*U), u^a) = (δ*U)^(a+1)/((a+1:ℕ):ℝ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity),
      integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
    norm_cast
  change _ ≤ c * _
  rw [← E, ← integral_const_mul]
  apply setIntegral_mono_on (inverseMomentSlice_continuous X v a).integrableOn_Icc
    ((continuous_const.mul (continuous_id.pow a)).integrableOn_Icc) measurableSet_Icc
  intro u hu
  have h0 : 0 ≤ u := hu.1
  have h1 := Real.exp_le_exp.mpr (show 5*u-X*Real.exp (4*u) ≤ 5*(δ*U) by
    linarith [hu.2, mul_nonneg hX (Real.exp_nonneg (4*u))])
  have HP : (∏ j : Fin p, inverseMomentPairWeight (v j) u) ≤ M :=
    Finset.prod_le_prod₀ (fun _ _ => by unfold inverseMomentPairWeight; positivity)
      (fun j _ => inverseMomentPair_small_le hU hδ' (hv j) hu.1 hu.2)
  have hn : 0 ≤ ∏ j : Fin p, inverseMomentPairWeight (v j) u :=
    Finset.prod_nonneg fun _ _ => by unfold inverseMomentPairWeight; positivity
  have H := mul_le_mul h1 HP hn (Real.exp_nonneg _)
  have HH := mul_le_mul_of_nonneg_right H (pow_nonneg h0 a)
  change inverseMomentSlice X v a u ≤ c*u^a
  simpa only [inverseMomentSlice, c, mul_assoc, mul_comm, mul_left_comm] using HH

/-- Lower mass of the reference interval with exactly the same common
normalization as in the small-interval bound. -/
theorem inverseMomentSlice_reference_ge {p : ℕ} (v : Fin p → ℝ) (hv : ∀ i, 0 ≤ v i)
    (a : ℕ) {U δ X : ℝ} (hU : 1 ≤ U) (hδ : δ ≤ 1/3) (hX : 0 ≤ X) :
    let M := ∏ j : Fin p, inverseMomentPairScale U δ (v j)
    ((U/3)^a * Real.exp (5*(δ*U)-X*Real.exp (8*U/3)) * ((4/15:ℝ)^p*M)) *
        ((U/3)*Real.exp (-12*(p:ℝ))) ≤
      ∫ u in Icc (U/3) (2*U/3), inverseMomentSlice X v a u := by
  dsimp only
  let I := Icc (U/3) (2*U/3)
  let M := ∏ j : Fin p, inverseMomentPairScale U δ (v j)
  let c := (U/3)^a * Real.exp (5*(δ*U)-X*Real.exp (8*U/3)) * ((4/15:ℝ)^p*M)
  let f := fun u => ∏ j : Fin p, inverseMomentClippedDistance U (v j) u ^ 2
  have hU0 : 0 < U := by linarith
  have hM : 0 ≤ M := Finset.prod_nonneg fun j _ => by
    unfold inverseMomentPairScale
    have := hv j
    positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hf : Continuous (fun u => c*f u) := by
    dsimp [f,inverseMomentClippedDistance]
    fun_prop
  change c*((U/3)*Real.exp (-12*(p:ℝ))) ≤ _
  refine (mul_le_mul_of_nonneg_left (inverseMomentClippedProduct_reference v hU0) hc).trans ?_
  rw [← integral_const_mul]
  apply setIntegral_mono_on hf.integrableOn_Icc (inverseMomentSlice_continuous X v a).integrableOn_Icc
    measurableSet_Icc
  intro u hu
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have ha := pow_le_pow_left₀ (show 0 ≤ U/3 by positivity) hu.1 a
  have hA := Real.exp_le_exp.mpr (show 4*u ≤ 8*U/3 by linarith [hu.2])
  have hB : δ*U ≤ u := (mul_le_mul_of_nonneg_right hδ hU0.le).trans (by linarith [hu.1])
  have he := Real.exp_le_exp.mpr (show 5*(δ*U)-X*Real.exp (8*U/3) ≤ 5*u-X*Real.exp (4*u) by
    linarith only [hB, mul_le_mul_of_nonneg_left hA hX])
  have hP : ((4/15:ℝ)^p*M)*f u ≤ ∏ j : Fin p, inverseMomentPairWeight (v j) u := by
    dsimp [M,f]
    have E : ((4/15:ℝ)^p) = ∏ _j : Fin p, (4/15:ℝ) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [E, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro j _
      unfold inverseMomentPairScale
      have := hv j
      positivity
    · exact fun j _ => inverseMomentPair_reference_le hU hδ (hv j) hu
  have hF : 0 ≤ f u := Finset.prod_nonneg fun _ _ => by positivity
  have H := mul_le_mul
    (mul_le_mul ha he (Real.exp_nonneg _) (pow_nonneg hu0 _)) hP
    (mul_nonneg (mul_nonneg (by positivity) hM) hF)
    (show 0 ≤ u^a*Real.exp (5*u-X*Real.exp (4*u)) by positivity)
  simpa only [inverseMomentSlice, c, mul_assoc] using H

/-- The nonasymptotic inverse moment on the compact slice.  S/R is
independent of the positions of every frozen node. -/
theorem inverseMomentSlice_compact_le {p : ℕ} (v : Fin p → ℝ) (hv : ∀ i, 0 ≤ v i)
    {a k : ℕ} (hk : k ≤ a) {U δ X B : ℝ} (hU : 1 ≤ U) (hδ : 0 < δ)
    (hδ' : δ ≤ 1/3) (hX : 0 ≤ X) (hB : 2*U/3 ≤ B) :
    let S := (δ*U)^(a-k+1)/((a-k+1:ℕ):ℝ)
    let R := (U/3)^(a+1)*((4/15:ℝ)^p) * Real.exp (-(X*Real.exp (8*U/3))-12*(p:ℝ))
    (∫ u in Icc 0 B, inverseMomentSlice X v (a-k) u) ≤
      (((δ*U)^k)⁻¹ + S/R) * ∫ u in Icc 0 B, inverseMomentSlice X v a u := by
  dsimp only
  let S := (δ*U)^(a-k+1)/((a-k+1:ℕ):ℝ)
  let R := (U/3)^(a+1)*((4/15:ℝ)^p) * Real.exp (-(X*Real.exp (8*U/3))-12*(p:ℝ))
  let C := Real.exp (5*(δ*U)) * ∏ j : Fin p, inverseMomentPairScale U δ (v j)
  let T := ∫ u in Icc 0 B, inverseMomentSlice X v a u
  let b := δ*U
  have hU0 : 0 < U := by linarith
  have hb : 0 < b := mul_pos hδ hU0
  have hbB : b ≤ B := by
    have H := mul_le_mul_of_nonneg_right hδ' hU0.le
    dsimp [b]
    linarith
  have hB0 : 0 ≤ B := hb.le.trans hbB
  have hR : 0 < R := by dsimp [R]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hi (j : ℕ) : IntegrableOn (inverseMomentSlice X v j) (Icc 0 B) :=
    (inverseMomentSlice_continuous X v j).integrableOn_Icc
  have he : 0 ≤ᵐ[volume.restrict (Icc (0:ℝ) B)] inverseMomentSlice X v a := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact inverseMomentSlice_nonneg X v a hx.1
  have hsubset : Icc (U/3) (2*U/3) ⊆ Icc (0:ℝ) B :=
    Icc_subset_Icc (by positivity) hB
  have hCR : C*R ≤ T := by
    have H := (inverseMomentSlice_reference_ge v hv a hU hδ' hX).trans
      (setIntegral_mono_set (hi a) he (ae_of_all _ hsubset))
    refine le_trans ?_ H
    apply le_of_eq
    dsimp [C,R]
    rw [pow_succ]
    have E : Real.exp (5*(δ*U))*Real.exp (-(X*Real.exp (8*U/3))-12*(p:ℝ)) =
        Real.exp (5*(δ*U)-X*Real.exp (8*U/3))*Real.exp (-12*(p:ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    linear_combination ((U/3)^a*(U/3)*((4/15:ℝ)^p)*
      (∏ j : Fin p, inverseMomentPairScale U δ (v j))) * E
  have hleft : (∫ u in Icc 0 b, inverseMomentSlice X v (a-k) u) ≤ (S/R)*T := by
    have H := inverseMomentSlice_small_le v hv (a-k) hU0 hδ.le (by linarith) hX
    change _ ≤ C*S at H
    refine H.trans ?_
    have J := mul_le_mul_of_nonneg_left hCR (div_nonneg hS hR.le)
    convert J using 1
    field_simp
  have hs : Ioc b B ⊆ Icc 0 B := fun _ hx => ⟨hb.le.trans hx.1.le,hx.2⟩
  have hinv : 0 ≤ (b^k)⁻¹ := by positivity
  have hright : (∫ u in Ioc b B, inverseMomentSlice X v (a-k) u) ≤ (b^k)⁻¹*T := by
    have J := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (hi a) he (ae_of_all _ hs)) hinv
    refine le_trans ?_ J
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((hi _).mono_set hs) (((hi _).mono_set hs).const_mul _) measurableSet_Ioc
    intro u hu
    change inverseMomentSlice X v (a-k) u ≤ (b^k)⁻¹ * inverseMomentSlice X v a u
    have hu0 : 0 ≤ u := hb.le.trans hu.1.le
    have hp := pow_le_pow_left₀ hb.le hu.1.le k
    have H := mul_le_mul_of_nonneg_right hp (inverseMomentSlice_nonneg X v (a-k) hu0)
    have E : u^k*inverseMomentSlice X v (a-k) u = inverseMomentSlice X v a u := by
      unfold inverseMomentSlice
      rw [← show k+(a-k) = a by omega, pow_add]
      -- Rewrite only the power on the right, not the exponent on the left.
      simp only [show k+(a-k)-k = a-k by omega]
      ring
    rw [E] at H
    exact (le_inv_mul_iff₀ (pow_pos hb k)).mpr (by simpa only [mul_comm] using H)
  have hdis : Disjoint (Icc (0:ℝ) b) (Ioc b B) := by
    exact Set.disjoint_left.mpr fun x hx hy => not_lt_of_ge hx.2 hy.1
  have hz : Icc (0:ℝ) b ⊆ Icc 0 B := Icc_subset_Icc le_rfl hbB
  have hsplit : (∫ u in Icc 0 B, inverseMomentSlice X v (a-k) u) =
      (∫ u in Icc 0 b, inverseMomentSlice X v (a-k) u) +
        (∫ u in Ioc b B, inverseMomentSlice X v (a-k) u) := by
    rw [← Icc_union_Ioc_eq_Icc hb.le hbB]
    exact setIntegral_union hdis measurableSet_Ioc ((hi _).mono_set hz) ((hi _).mono_set hs)
  rw [hsplit]
  change _ ≤ ((b^k)⁻¹+S/R)*T
  nlinarith only [hleft,hright]

/-- The exponentially small-interval budget eliminates the dependence
of the constant on the number and positions of the frozen nodes. -/
theorem inverseMomentSlice_compact_uniform_le {p : ℕ} (v : Fin p → ℝ)
    (hv : ∀ i, 0 ≤ v i) {a k : ℕ} (hk : k ≤ a)
    {U δ X B : ℝ} (hU : 1 ≤ U) (hδ : 0 < δ) (hδ' : δ ≤ 1/3)
    (hX : 0 ≤ X) (hB : 2*U/3 ≤ B)
    (hbalance : (3*δ)^a ≤ ((4/15:ℝ)^p)*Real.exp (-(X*Real.exp (8*U/3))-12*(p:ℝ))) :
    (∫ u in Icc 0 B, inverseMomentSlice X v (a-k) u) ≤
      (2*((δ*U)^k)⁻¹) * ∫ u in Icc 0 B, inverseMomentSlice X v a u := by
  let S := (δ*U)^(a-k+1)/((a-k+1:ℕ):ℝ)
  let R := (U/3)^(a+1)*((4/15:ℝ)^p) * Real.exp (-(X*Real.exp (8*U/3))-12*(p:ℝ))
  have hU0 : 0 < U := by linarith
  have hb : 0 < (δ*U)^k := by positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hSB : S*(δ*U)^k ≤ R := by
    calc
      _ ≤ (δ*U)^(a-k+1)*(δ*U)^k := by
        apply mul_le_mul_of_nonneg_right _ hb.le
        apply div_le_self (by positivity)
        exact_mod_cast (show 1 ≤ a-k+1 by omega)
      _ = (δ*U)^(a+1) := by rw [← pow_add]; congr 1; omega
      _ = (U/3)^(a+1)*(3*δ)^(a+1) := by rw [← mul_pow]; congr 1; ring
      _ ≤ R := by
        have hK : (3*δ)^(a+1) ≤ (3*δ)^a := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (by positivity) (by linarith)
        have K := hK.trans hbalance
        simpa only [R,mul_assoc] using mul_le_mul_of_nonneg_left K
          (show 0 ≤ (U/3)^(a+1) by positivity)
  have H := inverseMomentSlice_compact_le v hv hk hU hδ hδ' hX hB
  have T0 : 0 ≤ ∫ u in Icc 0 B, inverseMomentSlice X v a u :=
    setIntegral_nonneg measurableSet_Icc fun _ hu => inverseMomentSlice_nonneg X v a hu.1
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ T0
  have H' : S/R ≤ ((δ*U)^k)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ hR hb, one_mul]
    exact hSB
  change ((δ*U)^k)⁻¹+S/R ≤ _
  linarith only [H']

/-- A single delta works for every slice with at most twice as many
frozen nodes as the exponent, and with the reference damping ≤ a. -/
theorem inverseMomentSlice_fixed_delta {p : ℕ} (v : Fin p → ℝ) (hv : ∀ i, 0 ≤ v i)
    {a k : ℕ} (hk : k ≤ a) (hp : p ≤ 2*a) {U X B : ℝ}
    (hU : 1 ≤ U) (hX : 0 ≤ X) (hB : 2*U/3 ≤ B)
    (hJ : X*Real.exp (8*U/3) ≤ (a:ℝ)) :
    let δ := Real.exp (-(1+2*(12-Real.log (4/15))))/3
    (∫ u in Icc 0 B, inverseMomentSlice X v (a-k) u) ≤
      (2*((δ*U)^k)⁻¹) * ∫ u in Icc 0 B, inverseMomentSlice X v a u := by
  dsimp only
  let c := 1+2*(12-Real.log (4/15))
  let δ := Real.exp (-c)/3
  have hl : Real.log (4/15) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
  have hc : 0 ≤ c := by dsimp [c]; linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1/3 := by
    dsimp [δ]
    have H := Real.exp_le_exp.mpr (show -c ≤ 0 by linarith)
    rw [Real.exp_zero] at H
    linarith
  apply inverseMomentSlice_compact_uniform_le v hv hk hU hδ hδ' hX hB
  rw [show 3*δ = Real.exp (-c) by dsimp [δ]; ring,
    ← Real.exp_nat_mul, ← Real.exp_log (by norm_num : (0:ℝ) < 4/15),
    ← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hp' : (p:ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast hp
  have H := mul_le_mul_of_nonneg_right hp' (show 0 ≤ 12-Real.log (4/15) by linarith)
  dsimp [c]
  nlinarith only [H,hJ]

/-- The factor from (4.3) changes the compact conditional inverse
moment by a factor at most two on the stated cutoff interval. The
normalizing Γ(m) is common to both integrals and hence can be omitted. -/
theorem inverseMomentSlice_fixed_delta_gamma {p : ℕ} (v : Fin p → ℝ)
    (hv : ∀ i, 0 ≤ v i) {a k : ℕ} (hk : k ≤ a) (hp : p ≤ 2*a) {U X B : ℝ}
    (hU : 1 ≤ U) (hX : 0 ≤ X) (hB : 2*U/3 ≤ B)
    (hJ : X*Real.exp (8*U/3) ≤ (a:ℝ))
    (hvB : ∀ i, v i ≤ B)
    (hcut : B ≤ ((a+p+1:ℕ):ℝ)/4 * Real.exp (-2))
    (hhalf : 3*B/((a:ℝ)+1) ≤ 1/2) :
    let δ := Real.exp (-(1+2*(12-Real.log (4/15))))/3
    let G := fun u => polyGammaIntegral 0 (nodePolynomial (Fin.snoc v u)) a
    (∫ u in Icc 0 B, inverseMomentSlice X v (a-k) u * G u) ≤
      (4*((δ*U)^k)⁻¹) * ∫ u in Icc 0 B, inverseMomentSlice X v a u * G u := by
  dsimp only
  let δ := Real.exp (-(1+2*(12-Real.log (4/15))))/3
  let G := fun u => polyGammaIntegral 0 (nodePolynomial (Fin.snoc v u)) a
  let A := polyGammaIntegral 0 (nodePolynomial v) (a+1)
  have hB0 : 0 ≤ B := by linarith
  have hA : 0 < A := (fullGammaInverseMoment_ratio v hB0 hv hvB a hcut).1
  have hG : Continuous G := by
    have H (u : ℝ) : G u = A-u*polyGammaIntegral 0 (nodePolynomial v) a :=
      polyGammaIntegral_snoc_affine v u le_rfl a
    change Continuous (fun u => G u)
    simp_rw [H]
    fun_prop
  have hf (j : ℕ) : Continuous (inverseMomentSlice X v j) :=
    inverseMomentSlice_continuous X v j
  have hAG (u : ℝ) (hu : u ∈ Icc 0 B) : A/2 ≤ G u ∧ G u ≤ A := by
    have H := fullGamma_snoc_sandwich v hB0 hu.1 hu.2 hv hvB a hcut
    exact ⟨le_trans (by nlinarith only [mul_le_mul_of_nonneg_left hhalf hA.le]) H.1, H.2⟩
  have H0 : (∫ u in Icc 0 B, inverseMomentSlice X v (a-k) u*G u) ≤
      A*(∫ u in Icc 0 B, inverseMomentSlice X v (a-k) u) := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((hf _).mul hG).integrableOn_Icc
      ((continuous_const.mul (hf _)).integrableOn_Icc) measurableSet_Icc
    intro u hu
    change inverseMomentSlice X v (a-k) u * G u ≤ A * inverseMomentSlice X v (a-k) u
    rw [mul_comm A]
    exact mul_le_mul_of_nonneg_left (hAG u hu).2 (inverseMomentSlice_nonneg X v _ hu.1)
  have H1 : (A/2)*(∫ u in Icc 0 B, inverseMomentSlice X v a u) ≤
      (∫ u in Icc 0 B, inverseMomentSlice X v a u*G u) := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((continuous_const.mul (hf _)).integrableOn_Icc)
      ((hf _).mul hG).integrableOn_Icc measurableSet_Icc
    intro u hu
    change A/2 * inverseMomentSlice X v a u ≤ inverseMomentSlice X v a u * G u
    rw [mul_comm (A/2)]
    exact mul_le_mul_of_nonneg_left (hAG u hu).1 (inverseMomentSlice_nonneg X v _ hu.1)
  have H := inverseMomentSlice_fixed_delta v hv hk hp hU hX hB hJ
  change _ ≤ (2*((δ*U)^k)⁻¹)*_ at H
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hU0 : 0 < U := by linarith
  have hP : 0 ≤ 4*((δ*U)^k)⁻¹ := by positivity
  change (∫ u in Icc 0 B, inverseMomentSlice X v (a-k) u * G u) ≤
    (4*((δ*U)^k)⁻¹) * ∫ u in Icc 0 B, inverseMomentSlice X v a u * G u
  exact H0.trans ((mul_le_mul_of_nonneg_left H hA.le).trans (by
    nlinarith only [mul_le_mul_of_nonneg_left H1 hP]))

/-- The window U=log(q/X)/4 satisfies both scalar hypotheses
under simple explicit size conditions. Cubing the damping term avoids
any fractional-power asymptotic lemma. -/
theorem inverseMoment_window {q X : ℝ} (hX : 0 < X) (hq : 1 < q)
    (h4 : X*Real.exp 4 ≤ q) (h8 : 8*X ≤ q) (hXX : X^2 ≤ q) :
    let U := Real.log (q/X)/4
    1 ≤ U ∧ Real.log q/8 ≤ U ∧ X*Real.exp (8*U/3) ≤ q/2 := by
  dsimp only
  let U := Real.log (q/X)/4
  have hq0 : 0 < q := by linarith
  have hratio : 0 < q/X := div_pos hq0 hX
  have h₁ : 1 ≤ U := by
    have H := Real.log_le_log (Real.exp_pos 4)
      ((le_div_iff₀ hX).mpr (by simpa only [mul_comm] using h4))
    rw [Real.log_exp] at H
    dsimp [U]
    linarith
  have h₂ : Real.log q/8 ≤ U := by
    have H := Real.log_le_log (pow_pos hX 2) hXX
    rw [Real.log_pow] at H
    dsimp [U]
    rw [Real.log_div hq0.ne' hX.ne']
    norm_num at H
    linarith
  have hE : Real.exp (4*U) = q/X := by
    rw [show 4*U = Real.log (q/X) by dsimp [U]; ring, Real.exp_log hratio]
  have hP : (X*Real.exp (8*U/3))^3 = X*q^2 := by
    rw [mul_pow, ← Real.exp_nat_mul, show ((3:ℕ):ℝ)*(8*U/3) = 2*(4*U) by norm_num; ring,
      show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.exp_nat_mul, hE]
    field_simp
  have h₃ : X*Real.exp (8*U/3) ≤ q/2 := by
    by_contra! h
    have C := pow_lt_pow_left₀ h (show 0 ≤ q/2 by positivity) (show (3:ℕ) ≠ 0 by decide)
    rw [hP] at C
    have H := mul_le_mul_of_nonneg_right h8 (sq_nonneg q)
    nlinarith only [H,C]
  exact ⟨h₁,h₂,h₃⟩

/-- An explicit inverse log-power bound for the gamma-weighted
conditional slice in (4.2). Take k=1 or 2 in the applications. -/
theorem inverseMomentSlice_log_bound_gamma {p : ℕ} (v : Fin p → ℝ)
    (hv : ∀ i, 0 ≤ v i) {a k : ℕ} (hk : k ≤ a) (hp : p ≤ 2*a) {q X B : ℝ}
    (hX : 0 < X) (hq : 1 < q) (h4 : X*Real.exp 4 ≤ q) (h8 : 8*X ≤ q)
    (hXX : X^2 ≤ q) (ha : q/2 ≤ (a:ℝ)) (hB : 2*(Real.log (q/X)/4)/3 ≤ B)
    (hvB : ∀ i, v i ≤ B)
    (hcut : B ≤ ((a+p+1:ℕ):ℝ)/4 * Real.exp (-2))
    (hhalf : 3*B/((a:ℝ)+1) ≤ 1/2) :
    let δ := Real.exp (-(1+2*(12-Real.log (4/15))))/3
    let G := fun u => polyGammaIntegral 0 (nodePolynomial (Fin.snoc v u)) a
    (∫ u in Icc 0 B, inverseMomentSlice X v (a-k) u * G u) ≤
      (4*((δ/8*Real.log q)^k)⁻¹) * ∫ u in Icc 0 B, inverseMomentSlice X v a u * G u := by
  dsimp only
  let δ := Real.exp (-(1+2*(12-Real.log (4/15))))/3
  let G := fun u => polyGammaIntegral 0 (nodePolynomial (Fin.snoc v u)) a
  let U := Real.log (q/X)/4
  obtain ⟨hU,hlog,hJ⟩ := inverseMoment_window hX hq h4 h8 hXX
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hB0 : 0 ≤ B := by change 1 ≤ U at hU; change 2*U/3 ≤ B at hB; linarith
  have H := inverseMomentSlice_fixed_delta_gamma v hv hk hp hU hX.le hB (hJ.trans ha) hvB hcut hhalf
  have H0 : 0 ≤ ∫ u in Icc 0 B, inverseMomentSlice X v a u * G u := by
    apply setIntegral_nonneg measurableSet_Icc
    intro u hu
    apply mul_nonneg (inverseMomentSlice_nonneg X v a hu.1)
    have A := (fullGammaInverseMoment_ratio v hB0 hv hvB a hcut).1
    have J := (fullGamma_snoc_sandwich v hB0 hu.1 hu.2 hv hvB a hcut).1
    exact (mul_nonneg A.le (by linarith)).trans J
  have hpos : 0 < (δ/8)*Real.log q := by
    exact mul_pos (div_pos hδ (by norm_num)) (Real.log_pos hq)
  have he : δ/8*Real.log q ≤ δ*U := by
    change Real.log q/8 ≤ U at hlog
    nlinarith only [mul_le_mul_of_nonneg_left hlog hδ.le]
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ H0
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  exact inv_anti₀ (pow_pos hpos k) (pow_le_pow_left₀ hpos.le he k)

/-- The power-reduced numerator in the verified slice inequality
is exactly the inverse k-th moment, including almost everywhere on
the closed integration interval. -/
theorem inverseMomentSlice_numerator_eq {p : ℕ} (X : ℝ) (v : Fin p → ℝ)
    {a k : ℕ} (hk : k ≤ a) (B : ℝ) (G : ℝ → ℝ) :
    (∫ u in Icc 0 B, inverseMomentSlice X v (a-k) u * G u) =
      ∫ u in Icc 0 B, (u^k)⁻¹ * (inverseMomentSlice X v a u * G u) := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    (volume.restrict (Icc (0:ℝ) B)).ae_ne 0] with u hu h0
  have H : u^k*u^(a-k) = u^a := by rw [← pow_add]; congr 1; omega
  unfold inverseMomentSlice
  rw [← H]
  field_simp [pow_ne_zero _ h0]

#print axioms inverseMomentSlice_numerator_eq
#print axioms inverseMomentSlice_log_bound_gamma
#print axioms inverseMomentSlice_fixed_delta_gamma
#print axioms inverseMomentSlice_fixed_delta
#print axioms inverseMomentSlice_compact_le
#print axioms inverseMomentSlice_small_le
#print axioms inverseMomentSlice_reference_ge
#print axioms inverseMomentPair_reference_le
#print axioms inverseMomentClippedProduct_reference
#print axioms inverseMomentClippedLog_integral
#print axioms inverseMomentClippedLog_reference
end Nuttall.LimitTwo
