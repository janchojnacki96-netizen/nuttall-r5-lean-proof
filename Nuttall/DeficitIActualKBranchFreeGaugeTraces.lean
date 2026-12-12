import Nuttall.DeficitIActualKScaledMellinCoreCoefficient
import Nuttall.DeficitICurvedCauchyDeformation
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation CurvedRoot PhysicalPhaseAdapter CurvedQuarterRoot
open CurvedCauchyDeformation BranchCompatibility VerticalRoot LowerEndpointGraph
open scoped Topology
noncomputable section

/-- Branch-free exp(qG) tends to the actual value at either physical
saddle root, even where log(v) has no ordinary complex limit. -/
theorem actual_K_tendsto_exp_gauge_of_root
    {q p : ℕ} {a b u h R lam ε : ℝ} {root : ℂ→ℂ} {w₀ T : ℂ} {S : Set ℂ}
    (ell : ℂ) (hu : 0<u) (hh : 0<h) (hw₀ : 0<w₀.re)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hT : T^2=(w₀-(a:ℂ))^2+(b:ℂ)^2)
    (hLim : Tendsto (root) (𝓝[S] w₀) (𝓝 T)) :
    let G := fun w t => localG u h R lam ε w (rootSheet a u w t)
    Tendsto (fun w => Complex.exp ((q:ℂ)*(G w (root w)-ell/2)))
      (𝓝[S] w₀) (𝓝 (Complex.exp ((q:ℂ)*(G w₀ T-ell/2)))) := by
  intro G
  let v₀ := rootSheet a u w₀ T
  let v : ℂ→ℂ := fun w => rootSheet a u w (root w)
  obtain ⟨hv,hprod,_⟩ := actual_two_rootSheet_products hu ha hb₂ hT
  have hv' : v₀*rootSheet a u w₀ (-T)= -(h:ℂ)/(u:ℂ) := hv
  have hp' : (1-v₀)*(1-rootSheet a u w₀ (-T))=w₀/(u:ℂ) := hprod
  have hxy : ((1-v₀)-1)*(1-rootSheet a u w₀ (-T)-1)= -((h/u:ℝ):ℂ) := by
    rw [Complex.ofReal_div]
    linear_combination hv'
  have hpr : 0 < ((1-v₀)*(1-rootSheet a u w₀ (-T))).re := by
    rw [hp',Complex.div_ofReal_re]
    exact div_pos hw₀ hu
  have hvSlit : 1-v₀ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr
      (Or.inl (right_real_part_of_complementary_saddle_factors (div_pos hh hu) hxy hpr).1)
  have hv₀ : v₀≠0 := by
    intro e
    exact (div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hh.ne'))
      (Complex.ofReal_ne_zero.mpr hu.ne')) (by rw [← hv',e,zero_mul])
  have hwLim : Tendsto (fun w : ℂ => w) (𝓝[S] w₀) (𝓝 w₀) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hvLim : Tendsto v (𝓝[S] w₀) (𝓝 v₀) := by
    unfold v v₀ rootSheet
    exact ((tendsto_const_nhds.sub hwLim).add hLim).div_const _
  have hL : Tendsto (fun w => Complex.log (1-v w)) (𝓝[S] w₀)
      (𝓝 (Complex.log (1-v₀))) :=
    (analyticAt_clog hvSlit).continuousAt.tendsto.comp (tendsto_const_nhds.sub hvLim)
  let A (w z l : ℂ) :=
    (((2/R-ε)*u:ℝ):ℂ)*z+(2-(ε:ℂ)*w)*l+(lam*Real.log h:ℝ)-(ε*h:ℝ)
  have hA' : Tendsto (fun w => A w (v w) (Complex.log (1-v w))) (𝓝[S] w₀)
      (𝓝 (A w₀ v₀ (Complex.log (1-v₀)))) := by
    unfold A
    exact (((tendsto_const_nhds.mul hvLim).add
      ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hwLim)).mul hL)).add
      tendsto_const_nhds).sub tendsto_const_nhds
  let t' : ℂ→ℂ := fun w =>
    Complex.exp ((q:ℂ)*A w (v w) (Complex.log (1-v w)))/(v w)^p *
      Complex.exp (-((q:ℂ)*(ell/2)))
  have hLimit : Tendsto t' (𝓝[S] w₀)
      (𝓝 (Complex.exp ((q:ℂ)*A w₀ v₀ (Complex.log (1-v₀)))/v₀^p *
        Complex.exp (-((q:ℂ)*(ell/2))))) :=
    (((tendsto_const_nhds.mul hA').cexp).div (hvLim.pow p) (pow_ne_zero p hv₀)).mul
      tendsto_const_nhds
  have hForm (w : ℂ) (z : ℂ) (hz : z≠0) :
      Complex.exp ((q:ℂ)*(localG u h R lam ε w z-ell/2)) =
        Complex.exp ((q:ℂ)*A w z (Complex.log (1-z)))/z^p *
          Complex.exp (-((q:ℂ)*(ell/2))) := by
    rw [mul_sub,sub_eq_add_neg,Complex.exp_add,actual_localG_exp_eq_inv_power hDegree hz]
  have he : t'=ᶠ[𝓝[S] w₀] (fun w => Complex.exp ((q:ℂ)*(G w (root w)-ell/2))) := by
    have hOp : IsOpen {z : ℂ | z≠0} := isOpen_ne_fun continuous_id continuous_const
    filter_upwards [hvLim.eventually (hOp.mem_nhds hv₀)] with w hw
    exact (hForm w (v w) hw).symm
  rw [← hForm w₀ v₀ hv₀] at hLimit
  exact hLimit.congr' he

/-- The two actual ordinary K banks use the same physical point
and exactly opposite transported roots. -/
theorem actual_K_branch_free_gauge_traces
    {q p : ℕ} {a b u h R lam ε : ℝ} {χ : ℝ→ℝ} (ell : ℂ)
    (hu : 0<u) (hh : 0<h) (hb : 0<b)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    {y : ℝ} (hy : y∈Ioo (-b) b) (hRight : a<χ y) (hPos : 0<χ y) :
    let w₀ := cartPoint (χ y) y
    let T₀ := stripRoot a b w₀
    let G := fun w T => localG u h R lam ε w (rootSheet a u w T)
    let t := fun w => Complex.exp ((q:ℂ)*(G w (curvedRoot a b χ w)-ell/2))
    Tendsto t (𝓝[betweenCuts a b χ] w₀) (𝓝 (Complex.exp ((q:ℂ)*(G w₀ (-T₀)-ell/2)))) ∧
    Tendsto t (𝓝[rightPatch a b χ] w₀) (𝓝 (Complex.exp ((q:ℂ)*(G w₀ T₀-ell/2)))) := by
  intro w₀ T₀ G t
  have hW : 0 < w₀.re := by rwa [show w₀.re=χ y from cartPoint_re _ _]
  have hTi : w₀.im ∈ Ioo (-b) b := by
    change (cartPoint (χ y) y).im ∈ _
    rwa [cartPoint_im]
  have hTsq : T₀^2=(w₀-(a:ℂ))^2+(b:ℂ)^2 :=
    (stripRoot_data (a:=a) hTi).1
  obtain ⟨hp,hm⟩ := curvedRoot_strip_traces hb hy hRight
  refine ⟨actual_K_tendsto_exp_gauge_of_root (root:=curvedRoot a b χ) ell hu hh hW ha hb₂ hDegree ?_ hp,
    actual_K_tendsto_exp_gauge_of_root (root:=curvedRoot a b χ) ell hu hh hW ha hb₂ hDegree hTsq hm⟩
  rw [neg_sq,hTsq]

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_K_tendsto_exp_gauge_of_root
#print axioms Nuttall.DeficitI.actual_K_branch_free_gauge_traces
