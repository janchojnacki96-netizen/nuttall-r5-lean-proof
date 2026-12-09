import Nuttall.LimitTwoFirstModeHankel
import Nuttall.LimitTwoSignedToda
import Nuttall.LimitTwoTodaCentralDerivatives

/-! The quantitative tail error is transferred to the actual signed
first physical mode. Only the explicit relative-error size remains. -/
namespace Nuttall.LimitTwo

open MeasureTheory Set Filter
open scoped Topology ContDiff

private noncomputable def firstModeTodaScale (p n : ℕ) : ℝ :=
  firstModeDensityConstant p n / ((p.factorial:ℝ)*(2:ℝ)^p)

private theorem firstModeTodaScale_pos (p n : ℕ) : 0 < firstModeTodaScale p n :=
  div_pos (firstModeDensityConstant_pos p n) (by positivity)

private theorem firstMode_signed_eq_fullMass {p m : ℕ}
    (hp : 0 < p) (hm : 2*(p-1) ≤ m) (hn : 2 < m-p-1) {t : ℝ} (ht : 0 ≤ t) :
    signedTodaJet p (psiFirstMode m) t =
      firstModeTodaScale p (m-p-1)*todaFullMass p (m-p-1) t := by
  unfold firstModeTodaScale signedTodaJet kernelMinorSign
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (by positivity)).mpr
  simpa only [mul_assoc,mul_comm,mul_left_comm] using firstMode_wronskian_eq_todaFullMass hp hm hn ht

/-- The constant density prefactor makes no contribution to the
physical logarithmic curvature. -/
theorem firstMode_log_curvature_eq_fullMass {p m : ℕ}
    (hp : 0 < p) (hm : 2*(p-1) ≤ m) (hn : 2 < m-p-1) {t : ℝ} (ht : 0 < t)
    (hZ : 0 < todaFullMass p (m-p-1) t) :
    0 < signedTodaJet p (psiFirstMode m) t ∧
    deriv (deriv (fun x => Real.log (signedTodaJet p (psiFirstMode m) x))) t =
      deriv (deriv (fun x => Real.log (todaFullMass p (m-p-1) x))) t := by
  let Z := todaFullMass p (m-p-1)
  let F := signedTodaJet p (psiFirstMode m)
  let S := firstModeTodaScale p (m-p-1)
  have hs : 0 < S := firstModeTodaScale_pos _ _
  have H : F =ᶠ[𝓝 t] fun x => S*Z x := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact firstMode_signed_eq_fullMass hp hm hn hx.le
  have H1 : 0 < F t := H.eq_of_nhds ▸ mul_pos hs hZ
  have hcF : ContinuousAt F t := by
    have HH : ContDiff ℝ ∞ F := contDiff_const.mul
      (wronskian_smooth (todaFirstMode_contDiff m) p)
    exact HH.continuous.continuousAt
  have hcZ : ContinuousAt Z t := by
    have E : (fun x => F x/S) =ᶠ[𝓝 t] Z := H.mono fun x hx => by
      change F x/S=Z x
      rw [hx]
      field_simp
    exact (hcF.div_const S).congr_of_eventuallyEq E.symm
  have E : (fun x => Real.log (F x)) =ᶠ[𝓝 t] fun x => Real.log S+Real.log (Z x) := by
    filter_upwards [H,hcZ.eventually_ne hZ.ne'] with x hx hz
    rw [hx,Real.log_mul hs.ne' hz]
  refine ⟨H1,?_⟩
  rw [E.deriv.deriv_eq]
  have E1 : deriv (fun x => Real.log S+Real.log (Z x)) = deriv (fun x => Real.log (Z x)) :=
    funext fun x => deriv_const_add _
  rw [E1]

/-- The signed first-model curvature follows from relative errors
in the mass and two derivatives, not merely from an error in mass.
This is an actual analytic comparison on the physical logarithms,
with explicit error budget; eventual control of the input numbers
is a separate task. -/
theorem firstMode_neg_log_curvature_le_of_tail {p m : ℕ}
    (hp : 0 < p) (hm : 2*(p-1) ≤ m) (hn : 2 < m-p-1) {t B ε M L : ℝ} (ht : 0 < t) :
    let n := m-p-1
    let c := todaCentralMass p n B
    let e := fun x => ∫ z, todaTailDensity p n z x ∂todaTailMeasure p B
    0 < c t → 0 ≤ ε → ε ≤ 1/2 →
    |e t| ≤ ε*c t → |deriv e t| ≤ ε*c t → |deriv (deriv e) t| ≤ ε*c t →
    |deriv c t| ≤ M*c t → |deriv (deriv c) t| ≤ M*c t →
    -deriv (deriv (fun x => Real.log (c x))) t ≤ L →
    0 < signedTodaJet p (psiFirstMode m) t ∧
    -deriv (deriv (fun x => Real.log (signedTodaJet p (psiFirstMode m) x))) t ≤
      L+2*ε*(1+M)*(2+3*M) := by
  intro n c e hc hε hε2 h0 h1 h2 hc1 hc2 hBound
  let Z := todaFullMass p n
  let F := signedTodaJet p (psiFirstMode m)
  let S := firstModeTodaScale p n
  have hS : 0 < S := firstModeTodaScale_pos p n
  have hZS : (fun x => F x/S) =ᶠ[𝓝 t] Z := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    have H : F x = S*Z x := firstMode_signed_eq_fullMass hp hm hn hx.le
    rw [H]
    field_simp
  have hZd (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ Z x := by
    have hE : (fun y => F y/S) =ᶠ[𝓝 x] Z := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      have H : F y = S*Z y := firstMode_signed_eq_fullMass hp hm hn hy.le
      rw [H]
      field_simp
    have hF : ContDiff ℝ ∞ F := contDiff_const.mul (wronskian_smooth (todaFirstMode_contDiff m) p)
    exact ((hF.differentiable (by simp) x).div_const S).congr_of_eventuallyEq hE.symm
  have hZd2 : DifferentiableAt ℝ (deriv Z) t := by
    have hF : ContDiff ℝ ∞ F := contDiff_const.mul (wronskian_smooth (todaFirstMode_contDiff m) p)
    have hFS := hF.div_const S
    exact (((contDiff_infty_iff_deriv.1 hFS).2).differentiable (by simp) t).congr_of_eventuallyEq hZS.deriv.symm
  obtain ⟨p',rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hCdiff (x : ℝ) (hx : 0 < x) : DifferentiableAt ℝ c x :=
    (todaCentralMass_hasDerivAt_twice hn hx).1.differentiableAt
  have hCdiff2 : DifferentiableAt ℝ (deriv c) t :=
    (todaCentralMass_hasDerivAt_twice hn ht).2.1.differentiableAt
  have hE : Z =ᶠ[𝓝 t] c+e := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact todaFullMass_eq_central_add_tail hn hx.le
  have hT : e =ᶠ[𝓝 t] Z-c := hE.mono fun y hy => by simp [Pi.sub_apply,Pi.add_apply,hy]
  have h1' : deriv e =ᶠ[𝓝 t] deriv Z-deriv c := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    have HH : e =ᶠ[𝓝 x] Z-c := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      have HH := todaFullMass_eq_central_add_tail (p := p'+1) (n := n) (B := B) hn hy.le
      change Z y=c y+e y at HH
      simp [Pi.sub_apply,HH]
    rw [HH.deriv_eq,deriv_sub (hZd x hx) (hCdiff x hx)]
    rfl
  have h2' : deriv (deriv e) t = deriv (deriv Z) t-deriv (deriv c) t := by
    rw [h1'.deriv_eq,deriv_sub hZd2 hCdiff2]
  have E0 : |Z t-c t| ≤ ε*c t := by simpa only [hT.eq_of_nhds,Pi.sub_apply] using h0
  have E1 : |deriv Z t-deriv c t| ≤ ε*c t := by simpa only [h1'.eq_of_nhds,Pi.sub_apply] using h1
  have E2 : |deriv (deriv Z) t-deriv (deriv c) t| ≤ ε*c t := by rw [← h2']; exact h2
  obtain ⟨hPos,H⟩ := todaTail_curvature_error hc hε hε2 E0 E1 E2 hc1 hc2
  have hNz : ∀ᶠ y in 𝓝 t, DifferentiableAt ℝ Z y := by
    filter_upwards [Ioi_mem_nhds ht] with y hy using hZd y hy
  have hNc : ∀ᶠ y in 𝓝 t, DifferentiableAt ℝ c y := by
    filter_upwards [Ioi_mem_nhds ht] with y hy using hCdiff y hy
  rw [← deriv_deriv_log_of_pos hPos (hZd t ht).hasDerivAt hZd2.hasDerivAt hNz,
    ← deriv_deriv_log_of_pos hc (hCdiff t ht).hasDerivAt hCdiff2.hasDerivAt hNc] at H
  obtain ⟨hF,hEq⟩ := firstMode_log_curvature_eq_fullMass hp hm hn ht hPos
  exact ⟨hF,by rw [hEq]; linarith only [hBound,(abs_le.mp H).1]⟩

/-- The actual envelope for all three relative exterior errors:
this formula is shared by the existing tail theorem and the
physical curvature application below. -/
noncomputable def todaRelativeDerivativeEnvelope (p n : ℕ) (B t : ℝ) : ℝ :=
  let D := (n:ℝ)+6+10*p
  let P := (p:ℝ)*((n:ℝ)+1)
  let U := Real.exp (D*Real.log (1+D)/4-Real.pi/2)/(2*Real.pi)
  let J := Real.exp (-(3/4)*(Real.pi*Real.exp (4*B)))/(3*(Real.pi*Real.exp (4*B)))
  let K := (1+P)^2*((p:ℝ)*J*U^(p-1)*(2:ℝ)^(p+1))
  let D₀ := Real.exp (-6-(p:ℝ)*(Real.pi*Real.exp (4*t))*Real.exp 8) *
    (1/(2*(p:ℝ)))^(p*p)/(2*((n+p).factorial:ℝ))
  K/D₀

/-- Apply the existing explicit relative tail estimates directly to the
physical first-mode curvature. Only the two central derivative ratios
and the eventual smallness of the displayed envelope remain. -/
theorem firstMode_neg_log_curvature_le_of_central_relative_bound {p m : ℕ}
    (hp : 0 < p) (hm : 2*(p-1) ≤ m) (hn : 2 < m-p-1) {t B M L : ℝ}
    (ht : 0 < t) (hB : 2 ≤ B-t)
    (hcut : B-t ≤ ((m-p-1+p+1:ℕ):ℝ)/4*Real.exp (-2))
    (hstart : 4*((↑(m-p-1:ℕ):ℝ)+6+10*(p:ℝ))*B ≤ Real.pi*Real.exp (4*B)) :
    let n := m-p-1
    let c := todaCentralMass p n B
    let ε := todaRelativeDerivativeEnvelope p n B t
    ε ≤ 1/2 → |deriv c t| ≤ M*c t → |deriv (deriv c) t| ≤ M*c t →
    -deriv (deriv (fun x => Real.log (c x))) t ≤ L →
    0 < signedTodaJet p (psiFirstMode m) t ∧
    -deriv (deriv (fun x => Real.log (signedTodaJet p (psiFirstMode m) x))) t ≤
      L+2*ε*(1+M)*(2+3*M) := by
  intro n c ε hε hM1 hM2 hL
  have hH := todaTail_relative_to_central hp hn ht hB hcut hstart
  have hc : 0 < c t := hH.1
  let e := fun x => ∫ z, todaTailDensity p n z x ∂todaTailMeasure p B
  have h0 : |e t|/(c t) ≤ ε := hH.2.1
  have h1 : |deriv e t|/(c t) ≤ ε := hH.2.2.1
  have h2 : |deriv (deriv e) t|/(c t) ≤ ε := hH.2.2.2
  have hε0 := (div_nonneg (abs_nonneg (e t)) hc.le).trans h0
  exact firstMode_neg_log_curvature_le_of_tail hp hm hn ht
    hc hε0 hε ((div_le_iff₀ hc).mp h0) ((div_le_iff₀ hc).mp h1)
    ((div_le_iff₀ hc).mp h2) hM1 hM2 hL

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.firstMode_log_curvature_eq_fullMass
#print axioms Nuttall.LimitTwo.firstMode_neg_log_curvature_le_of_tail

#print axioms Nuttall.LimitTwo.firstMode_neg_log_curvature_le_of_central_relative_bound
