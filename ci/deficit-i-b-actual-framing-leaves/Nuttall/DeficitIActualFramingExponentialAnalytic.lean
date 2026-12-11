import Nuttall.DeficitIActualKBranchFreeGaugeTraces

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation CurvedRoot PhysicalPhaseAdapter CurvedQuarterRoot
open CurvedCauchyDeformation BranchCompatibility VerticalRoot LowerEndpointGraph
open scoped Topology
noncomputable section

/-- Analytic version of the exact branch-free physical gauge. It
requires no slit guard on v itself, only v≠0 and the guard on 1-v.
This handles the real physical framing even for negative v. -/
theorem actual_exp_physical_gauge_analyticAt_of_sheet_guard
    {q p : ℕ} {a u h R lam ε : ℝ} {w : ℂ} {T : ℂ→ℂ} (ell : ℂ)
    (hDegree : (q:ℝ)*lam=(p:ℝ)) (hT : AnalyticAt ℂ T w)
    (hNon : rootSheet a u w (T w)≠0)
    (hSlit : 1-rootSheet a u w (T w)∈Complex.slitPlane) :
    AnalyticAt ℂ (fun z => Complex.exp ((q:ℂ)*
      (localG u h R lam ε z (rootSheet a u z (T z))-ell/2))) w := by
  let v := fun z => rootSheet a u z (T z)
  have hv : AnalyticAt ℂ v w := by
    unfold v rootSheet
    exact ((analyticAt_const.sub analyticAt_id).add hT).div_const
  let A (w z l : ℂ) :=
    (((2/R-ε)*u:ℝ):ℂ)*z+(2-(ε:ℂ)*w)*l+(lam*Real.log h:ℝ)-(ε*h:ℝ)
  have hM : AnalyticAt ℂ (fun z => 1-v z) w := analyticAt_const.sub hv
  have hL : AnalyticAt ℂ (fun z => Complex.log (1-v z)) w := hM.clog hSlit
  have hA : AnalyticAt ℂ (fun z => A z (v z) (Complex.log (1-v z))) w := by
    unfold A
    exact (((analyticAt_const.mul hv).add
      ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).mul hL)).add
      analyticAt_const).sub analyticAt_const
  let t' : ℂ→ℂ := fun z =>
    Complex.exp ((q:ℂ)*A z (v z) (Complex.log (1-v z)))/(v z)^p *
      Complex.exp (-((q:ℂ)*(ell/2)))
  have ht : AnalyticAt ℂ t' w :=
    (((analyticAt_const.mul hA).cexp).div (hv.pow p) (pow_ne_zero _ hNon)).mul analyticAt_const
  apply ht.congr
  have hV : v w≠0 := hNon
  filter_upwards [hv.continuousAt.eventually_ne hV] with z hz
  symm
  change Complex.exp ((q:ℂ)*(localG u h R lam ε z (v z)-ell/2)) = t' z
  rw [mul_sub,sub_eq_add_neg,Complex.exp_add,actual_localG_exp_eq_inv_power hDegree hz] <;> rfl

/-- The exact complementary-factor guard supplies the analytic
exponential on the entire positive-real-part off-K physical domain,
not just at Mellin clearance 128. -/
theorem actual_exp_physical_gauge_analyticAt_of_pos_real_part
    {q p : ℕ} {a b u h R lam ε : ℝ} {w : ℂ} {T : ℂ→ℂ} (ell : ℂ)
    (hu : 0<u) (hh : 0<h) (hw : 0<w.re)
    (ha : a=u-h) (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ)) (hT : AnalyticAt ℂ T w)
    (hSq : (T w)^2=(w-(a:ℂ))^2+(b:ℂ)^2) :
    AnalyticAt ℂ (fun z => Complex.exp ((q:ℂ)*
      (localG u h R lam ε z (rootSheet a u z (T z))-ell/2))) w := by
  let v := rootSheet a u w (T w)
  let v' := rootSheet a u w (-(T w))
  obtain ⟨hprod,hCompl,_⟩ := actual_two_rootSheet_products hu ha hb₂ hSq
  have hvv : v*v'=-(h:ℂ)/(u:ℂ) := hprod
  have hComplement : (1-v)*(1-v')=w/(u:ℂ) := hCompl
  have hxy : ((1-v)-1)*((1-v')-1)= -((h/u:ℝ):ℂ) := by
    rw [Complex.ofReal_div]
    linear_combination hvv
  have hpr : 0<((1-v)*(1-v')).re := by
    rw [hComplement,Complex.div_ofReal_re]
    exact div_pos hw hu
  have hSlit : 1-v∈Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr
      (Or.inl (right_real_part_of_complementary_saddle_factors (div_pos hh hu) hxy hpr).1)
  have hNon : v≠0 := by
    intro e
    exact (div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hh.ne'))
      (Complex.ofReal_ne_zero.mpr hu.ne')) (by rw [← hvv,e,zero_mul])
  exact actual_exp_physical_gauge_analyticAt_of_sheet_guard ell hDegree hT hNon hSlit

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_exp_physical_gauge_analyticAt_of_sheet_guard
#print axioms Nuttall.DeficitI.actual_exp_physical_gauge_analyticAt_of_pos_real_part
