import Nuttall.LimitTwoJacobiAxis
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Radial representation of the canonical logarithm; no labeling
or continuity of the individual roots as parameters vary is used. -/
namespace Nuttall.LimitTwo

open Complex Set MeasureTheory
open scoped Interval

noncomputable def radialRootProduct (s : Multiset ℂ) (z : ℂ) (u : ℝ) : ℂ :=
  (s.map fun ρ => 1-(u:ℂ)*ρ/z).prod

noncomputable def radialRootLog (s : Multiset ℂ) (z : ℂ) (u : ℝ) : ℂ :=
  (s.map fun ρ => Complex.log (z-(u:ℂ)*ρ)-Complex.log z).sum

noncomputable def radialRootSlope (s : Multiset ℂ) (z : ℂ) (u : ℝ) : ℂ :=
  (s.map fun ρ => (-ρ)/(z-(u:ℂ)*ρ)).sum

private theorem radialRoot_shift_abs_im {z ρ : ℂ} {u : ℝ} (h : |ρ.im| ≤ |z.im|/2)
    (hu : u ∈ Icc (0:ℝ) 1) :
    |((u:ℂ)*ρ).im| ≤ |z.im|/2 := by
  rw [Complex.mul_im]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,abs_mul,abs_of_nonneg hu.1]
  exact (mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _)).trans (by simpa using h)

private theorem radialRoot_shift_slit {z ρ : ℂ} {u : ℝ} (hz : z.im ≠ 0)
    (h : |ρ.im| ≤ |z.im|/2) (hu : u ∈ Icc (0:ℝ) 1) :
    z-(u:ℂ)*ρ ∈ slitPlane := by
  refine mem_slitPlane_iff.mpr (Or.inr fun HE => ?_)
  have HE' : z.im=((u:ℂ)*ρ).im := sub_eq_zero.mp (by simpa only [Complex.sub_im] using HE)
  have H := radialRoot_shift_abs_im h hu
  rw [← HE'] at H
  linarith only [H,abs_pos.mpr hz]

/-- Integrating the radial logarithmic derivative recovers the actual
sum of logarithms, not just a congruence modulo a period. -/
theorem radialRootLog_eq_integral (s : Multiset ℂ) {z : ℂ} (hz : z.im ≠ 0)
    (HS : ∀ ρ ∈ s, |ρ.im| ≤ |z.im|/2) :
    radialRootLog s z 1 = ∫ u : ℝ in 0..1, radialRootSlope s z u := by
  have H (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      HasDerivAt (radialRootLog s z) (radialRootSlope s z u) u := by
    induction s using Multiset.induction_on with
    | empty =>
      have HE : radialRootLog (0:Multiset ℂ) z = fun _ : ℝ => (0:ℂ) := by
        funext v; simp [radialRootLog]
      rw [HE]
      simp only [radialRootSlope,Multiset.map_zero,Multiset.sum_zero]
      exact hasDerivAt_const u (0:ℂ)
    | cons ρ s ih =>
      have hρ := HS ρ (Multiset.mem_cons_self _ _)
      have hp : z-(u:ℂ)*ρ ∈ slitPlane := radialRoot_shift_slit hz hρ hu
      have HA : HasDerivAt (fun v : ℂ => z-v*ρ) (-ρ) (u:ℂ) := by
        simpa using ((hasDerivAt_id (u:ℂ)).mul_const ρ).const_sub z
      have HC := ((Complex.hasDerivAt_log hp).comp (u:ℂ) HA).comp_ofReal
      have Hρ : HasDerivAt (fun v : ℝ => Complex.log (z-(v:ℂ)*ρ)-Complex.log z)
          ((-ρ)/(z-(u:ℂ)*ρ)) u := by
        convert HC.sub_const (Complex.log z) using 1
        · rfl
        · rw [div_eq_mul_inv,mul_comm]
      have HE : radialRootLog (ρ ::ₘ s) z =
          ((fun v : ℝ => Complex.log (z-(v:ℂ)*ρ)-Complex.log z) + radialRootLog s z) := by
        funext v; simp [radialRootLog]
      rw [HE]
      simp only [radialRootSlope,Multiset.map_cons,Multiset.sum_cons]
      exact Hρ.add (ih (fun ρ hρ => HS ρ (Multiset.mem_cons_of_mem hρ)))
  have HC : ContinuousOn (radialRootSlope s z) (Icc (0:ℝ) 1) := by
    clear H
    induction s using Multiset.induction_on with
    | empty =>
      have HE : radialRootSlope (0:Multiset ℂ) z = fun _ : ℝ => (0:ℂ) := by
        funext v; simp [radialRootSlope]
      rw [HE]
      exact continuousOn_const
    | cons ρ s ih =>
      have HE : radialRootSlope (ρ ::ₘ s) z =
          ((fun v : ℝ => (-ρ)/(z-(v:ℂ)*ρ)) + radialRootSlope s z) := by
        funext v; simp [radialRootSlope]
      rw [HE]
      apply ContinuousOn.add _ (ih fun ρ hρ => HS ρ (Multiset.mem_cons_of_mem hρ))
      apply continuousOn_const.div (by fun_prop)
      intro u hu
      exact slitPlane_ne_zero (radialRoot_shift_slit hz (HS ρ (Multiset.mem_cons_self _ _)) hu)
  have HI : IntervalIntegrable (radialRootSlope s z) volume 0 1 :=
    (show ContinuousOn (radialRootSlope s z) (uIcc (0:ℝ) 1) by
      rwa [uIcc_of_le zero_le_one]).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => H u (by rwa [uIcc_of_le zero_le_one] at hu)) HI]
  simp [radialRootLog]


theorem radialRootProduct_ne_zero (s : Multiset ℂ) {z : ℂ} (hz : z.im ≠ 0)
    (HS : ∀ ρ ∈ s, |ρ.im| ≤ |z.im|/2) {u : ℝ} (hu : u ∈ Icc 0 1) :
    radialRootProduct s z u ≠ 0 := by
  have hz₀ : z ≠ 0 := fun h => hz (by simp [h])
  have HH (ρ : ℂ) (hρ : ρ ∈ s) : 1-(u:ℂ)*ρ/z ≠ 0 := by
    have h := slitPlane_ne_zero (radialRoot_shift_slit hz (HS ρ hρ) hu)
    have E : 1-(u:ℂ)*ρ/z=(z-(u:ℂ)*ρ)/z := by field_simp
    rw [E]
    exact div_ne_zero h hz₀
  apply Multiset.prod_ne_zero
  intro hb
  obtain ⟨ρ,hρ,HE⟩ := Multiset.mem_map.mp hb
  exact HH ρ hρ HE

theorem hasDerivAt_radialRootProduct (s : Multiset ℂ) {z : ℂ} (hz : z.im ≠ 0)
    (HS : ∀ ρ ∈ s, |ρ.im| ≤ |z.im|/2) {u : ℝ} (hu : u ∈ Icc 0 1) :
    HasDerivAt (radialRootProduct s z) (radialRootSlope s z u*radialRootProduct s z u) u := by
  have hz₀ : z ≠ 0 := fun h => hz (by simp [h])
  induction s using Multiset.induction_on with
  | empty =>
    have E : radialRootProduct (0:Multiset ℂ) z = fun _ : ℝ => (1:ℂ) := by
      funext v; simp [radialRootProduct]
    rw [E]
    simp only [radialRootSlope,Multiset.map_zero,Multiset.sum_zero,zero_mul]
    exact hasDerivAt_const u (1:ℂ)
  | cons ρ s ih =>
    let g (v : ℝ) := 1-(v:ℂ)*ρ/z
    let B := (-ρ)/(z-(u:ℂ)*ρ)
    have hG : HasDerivAt g (- (ρ/z)) u := by
      have HH := (((hasDerivAt_id (u:ℂ)).mul_const ρ).div_const z).const_sub (1:ℂ)
      simpa [g] using HH.comp_ofReal
    have hρ := slitPlane_ne_zero (radialRoot_shift_slit hz (HS ρ (Multiset.mem_cons_self _ _)) hu)
    have hBg : B*g u = -(ρ/z) := by
      have E : g u = (z-(u:ℂ)*ρ)/z := by unfold g; field_simp
      rw [E]
      unfold B
      calc
        _ = ((-ρ)/(z-(u:ℂ)*ρ)*(z-(u:ℂ)*ρ))/z := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hρ,neg_div]
    have hTail := ih (fun ρ hρ => HS ρ (Multiset.mem_cons_of_mem hρ))
    have E : radialRootProduct (ρ ::ₘ s) z = g*radialRootProduct s z := by
      funext v; simp [radialRootProduct,g]
    rw [E]
    simp only [radialRootSlope,Multiset.map_cons,Multiset.sum_cons,Pi.mul_apply]
    convert hG.mul hTail using 1
    change (B+radialRootSlope s z u)*(g u*radialRootProduct s z u) =
      -(ρ/z)*radialRootProduct s z u+g u*(radialRootSlope s z u*radialRootProduct s z u)
    rw [← hBg]
    ring

theorem rootStripLog_eq_radialRootLog (s : Multiset ℂ) {a : ℝ} (ha : 0 < a)
    {w : ℂ} (hw : w.im ≠ 0)
    (HS : ∀ ρ ∈ s, |ρ.im| ≤ |((a:ℂ)*w).im|/2) :
    rootStripLog s a w = radialRootLog s ((a:ℂ)*w) 1 := by
  have hw₀ : w ≠ 0 := fun h => hw (by simp [h])
  have ha₀ : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hAW : ((a:ℂ)*w).im ≠ 0 := by simpa [Complex.mul_im] using mul_ne_zero ha.ne' hw
  induction s using Multiset.induction_on with
  | empty => simp [rootStripLog,radialRootLog]
  | cons ρ s ih =>
    have HP := slitPlane_ne_zero (radialRoot_shift_slit hAW (HS ρ (Multiset.mem_cons_self _ _))
      (show (1:ℝ) ∈ Icc 0 1 by constructor <;> norm_num))
    have E : (a:ℂ)*w-(1:ℂ)*ρ=(a:ℂ)*(w-ρ/(a:ℂ)) := by field_simp
    change (a:ℂ)*w-(1:ℂ)*ρ ≠ 0 at HP
    rw [E] at HP
    have HN := (mul_ne_zero_iff.mp HP).2
    simp only [rootStripLog,radialRootLog,Multiset.map_cons,Multiset.sum_cons,Complex.ofReal_one]
    change (Complex.log (w-ρ/(a:ℂ))-Complex.log w)+rootStripLog s a w =
      (Complex.log ((a:ℂ)*w-(1:ℂ)*ρ)-Complex.log ((a:ℂ)*w))+radialRootLog s ((a:ℂ)*w) 1
    rw [← ih (fun ρ hρ => HS ρ (Multiset.mem_cons_of_mem hρ))]
    rw [E,Complex.log_ofReal_mul ha HN,Complex.log_ofReal_mul ha hw₀]
    abel

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.radialRootLog_eq_integral
#print axioms Nuttall.LimitTwo.hasDerivAt_radialRootProduct
#print axioms Nuttall.LimitTwo.rootStripLog_eq_radialRootLog
