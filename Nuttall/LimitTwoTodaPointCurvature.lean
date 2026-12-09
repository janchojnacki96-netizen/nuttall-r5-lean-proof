import Nuttall.LimitTwoGammaCurvature
import Nuttall.LimitTwoTodaCurvatureIntegral

/-! The exact positive-node logarithmic curvature of the first
mode's power × gamma weight in (8.2). -/
namespace Nuttall.LimitTwo
open Filter
open scoped Topology BigOperators

/-- Common-shift version of the integrated central node weight.
The fixed prefactor may include both node Vandermondes. -/
noncomputable def todaShiftedGammaWeight {p : ℕ} (u : Fin p → ℝ) (n : ℕ) (c h : ℝ) : ℝ :=
  c*(∏ i : Fin p, (max 0 (u i+h))^n) * normalizedGammaFactor (fun i => u i+h) n

private theorem eventually_all_shift_pos {p : ℕ} (u : Fin p → ℝ) (hu : ∀ i, 0 < u i) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ i, 0 < u i+h := by
  apply eventually_all.mpr
  intro i
  have H : ContinuousAt (fun h : ℝ => u i+h) 0 := continuousAt_const.add continuousAt_id
  exact ContinuousAt.eventually_lt continuousAt_const H (by simpa only [add_zero] using hu i)

private theorem shiftLogSum_hasDerivAt {p : ℕ} (u : Fin p → ℝ) {h : ℝ}
    (hh : ∀ i, 0 < u i+h) :
    HasDerivAt (fun h => ∑ i : Fin p, Real.log (u i+h)) (∑ i : Fin p, (u i+h)⁻¹) h := by
  have H (i : Fin p) : HasDerivAt (fun h => Real.log (u i+h)) ((u i+h)⁻¹) h := by
    simpa only [id_eq,one_div] using ((hasDerivAt_id h).const_add (u i)).log (by
      simpa only [id_eq] using (hh i).ne')
  exact HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin p))) => H i)

private theorem shiftLogSum_second_hasDerivAt {p : ℕ} (u : Fin p → ℝ) (hu : ∀ i, 0 < u i) :
    HasDerivAt (deriv (fun h => ∑ i : Fin p, Real.log (u i+h)))
      (-(∑ i : Fin p, (u i)^(-2:ℤ))) 0 := by
  have E : (fun h => ∑ i : Fin p, (u i+h)⁻¹) =ᶠ[𝓝 0]
      deriv (fun h => ∑ i : Fin p, Real.log (u i+h)) :=
    (eventually_all_shift_pos u hu).mono fun _ hh => (shiftLogSum_hasDerivAt u hh).deriv.symm
  have H (i : Fin p) : HasDerivAt (fun h => (u i+h)⁻¹) (-(u i)^(-2:ℤ)) 0 := by
    have HH : HasDerivAt (fun h : ℝ => (u i+h)⁻¹) (-(u i ^ 2)⁻¹) 0 := by
      simpa only [Function.comp_def,id_eq,add_zero,mul_one] using
        (hasDerivAt_inv (x := u i+0) (by simpa only [add_zero] using (hu i).ne')).comp 0
          ((hasDerivAt_id (0:ℝ)).const_add (u i))
    simpa only [zpow_neg,zpow_ofNat] using HH
  have J := HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin p))) => H i)
  rw [Finset.sum_neg_distrib] at J
  exact J.congr_of_eventuallyEq E.symm

private theorem normalizedGammaShift_differentiable {p : ℕ} (u : Fin p → ℝ) (n : ℕ) (t : ℝ) :
    DifferentiableAt ℝ (fun h => normalizedGammaFactor (fun i => u i+h) n) t :=
  ((subsetGamma_shift_hasDerivAt le_rfl Finset.univ u n t).div_const _).differentiableAt

private theorem normalizedGammaShift_continuous_derivative {p : ℕ} (u : Fin p → ℝ) (n : ℕ) (t : ℝ) :
    DifferentiableAt ℝ (deriv (fun h => normalizedGammaFactor (fun i => u i+h) n)) t := by
  show DifferentiableAt ℝ (deriv (fun h => subsetGamma 0 Finset.univ (fun i => u i+h) n /
    ((n+p).factorial:ℝ))) t
  rw [show deriv (fun h => subsetGamma 0 Finset.univ (fun i => u i+h) n /
      ((n+p).factorial:ℝ)) =
      (fun x => deriv (fun h => subsetGamma 0 Finset.univ (fun i => u i+h) n) x /
        ((n+p).factorial:ℝ)) from funext fun x => deriv_div_const _]
  exact ((subsetGamma_shift_deriv_hasDerivAt le_rfl Finset.univ u n t).div_const _).differentiableAt

/-- The first term of (8.2) is exactly n times the sum of inverse
squares; the certified common-shift gamma curvature costs at most 192. -/
theorem todaShiftedGammaWeight_log_curvature {p q : ℕ} (u : Fin p → ℝ) (c : ℝ)
    (hc : 0 < c) (hq : 3 ≤ q) (hp : p ≤ q+1)
    {B : ℝ} (hB : 0 ≤ B) (hu : ∀ i, 0 < u i) (huB : ∀ i, u i ≤ B)
    (hBq : B ≤ ((q:ℝ)-1)/2)
    (hcut : B ≤ (((2*q)-2 : ℕ):ℝ)/4*Real.exp (-2)) :
    let n := 2*q-p-1
    let F := todaShiftedGammaWeight u n c
    0 < F 0 ∧ -deriv (deriv (fun h => Real.log (F h))) 0 ≤
      (n:ℝ)*(∑ i : Fin p, (u i)^(-2:ℤ))+192 := by
  intro n F
  let G := fun h => normalizedGammaFactor (fun i => u i+h) n
  let A := fun h : ℝ => ∑ i : Fin p, Real.log (u i+h)
  obtain ⟨hG,hGG⟩ := normalizedGammaFactor_log_curvature_critical u hq hp hB
    (fun i => (hu i).le) huB hBq hcut
  have hG0 : 0 < G 0 := hG
  have hGCont : ContinuousAt G 0 := (normalizedGammaShift_differentiable u n 0).continuousAt
  have hGnear := hGCont.eventually_ne hG0.ne'
  have E : (fun h => Real.log (F h)) =ᶠ[𝓝 0]
      fun h => Real.log c+(n:ℝ)*A h+Real.log (G h) := by
    filter_upwards [eventually_all_shift_pos u hu,hGnear] with h hh hne
    have hprod : (∏ i : Fin p, (u i+h)^n) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => (pow_pos (hh i) _).ne'
    have hh' (i : Fin p) : max 0 (u i+h)=u i+h := max_eq_right (hh i).le
    change Real.log (c*(∏ i : Fin p,(max 0 (u i+h))^n)*G h)=_
    simp only [hh']
    rw [Real.log_mul (mul_ne_zero hc.ne' hprod) hne, Real.log_mul hc.ne' hprod,
      Real.log_prod (fun i _ => (pow_pos (hh i) _).ne')]
    simp only [A,Real.log_pow,Finset.mul_sum]
  have D1 : deriv (fun h => Real.log c+(n:ℝ)*A h+Real.log (G h)) =ᶠ[𝓝 0]
      fun h => (n:ℝ)*deriv A h+deriv (fun x => Real.log (G x)) h := by
    filter_upwards [eventually_all_shift_pos u hu,hGnear] with h hh hne
    have hA : DifferentiableAt ℝ A h := (shiftLogSum_hasDerivAt u hh).differentiableAt
    have hGdiff : DifferentiableAt ℝ G h := normalizedGammaShift_differentiable u n h
    have hGG' := hGdiff.hasDerivAt.log hne
    have HH := ((hA.hasDerivAt.const_mul (n:ℝ)).const_add (Real.log c)).add hGG'
    rw [hGG'.deriv]
    exact HH.deriv
  have GD : (fun h => deriv G h/G h) =ᶠ[𝓝 0] deriv (fun h => Real.log (G h)) := by
    filter_upwards [hGnear] with h hne
    exact ((normalizedGammaShift_differentiable u n h).hasDerivAt.log hne).deriv.symm
  have hGLogDeriv : DifferentiableAt ℝ (deriv (fun h => Real.log (G h))) 0 :=
    (((normalizedGammaShift_continuous_derivative u n 0).div
      (normalizedGammaShift_differentiable u n 0) hG0.ne').hasDerivAt.congr_of_eventuallyEq GD.symm).differentiableAt
  have W := (shiftLogSum_second_hasDerivAt u hu).const_mul (n:ℝ)
  have J : deriv (fun h => (n:ℝ)*deriv A h+deriv (fun x => Real.log (G x)) h) 0 =
      (n:ℝ)*(-(∑ i : Fin p, (u i)^(-2:ℤ)))+deriv (deriv (fun x => Real.log (G x))) 0 :=
    (W.add hGLogDeriv.hasDerivAt).deriv
  constructor
  · change 0 < c*(∏ i : Fin p, (max 0 (u i+0))^n)*G 0
    refine mul_pos (mul_pos hc (Finset.prod_pos fun i _ => pow_pos ?_ _)) hG0
    simpa only [add_zero] using (hu i).trans_le (le_max_right (0:ℝ) (u i))
  · rw [E.deriv.deriv_eq,D1.deriv_eq,J]
    have HG : -(192:ℝ) ≤ deriv (deriv (fun x => Real.log (G x))) 0 := (abs_le.mp hGG).1
    linarith only [HG]

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.todaShiftedGammaWeight_log_curvature
