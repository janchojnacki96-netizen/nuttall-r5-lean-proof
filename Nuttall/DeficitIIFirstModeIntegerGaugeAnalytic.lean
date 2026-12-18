import Nuttall.DeficitIIFirstModeStoppedExteriorGerm
import Nuttall.DeficitIPhysicalGSelectedInfinity

namespace Nuttall.DeficitII

open Complex Set Filter
open Nuttall.DeficitI TruncatedDeformation CurvedRoot LowerEndpointGraph PhysicalPhaseAdapter
open scoped Topology

noncomputable section

set_option autoImplicit false

/-- At integer rank only the complementary log needs a slit-plane
guard. The log of the physical sheet itself is removed before asking
for analyticity, including for a negative real sheet value. -/
theorem firstMode_exp_localG_analyticAt_integer
    {q lam u h R ε : ℝ} {p : ℕ} {w : ℂ} {v : ℂ → ℂ}
    (hh : 0 < h) (hp : q*lam = (p:ℝ))
    (hv : AnalyticAt ℂ v w) (hv0 : v w ≠ 0)
    (hSlit : 1-v w ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun z => Complex.exp ((q:ℂ)*localG u h R lam ε z (v z))) w := by
  let A (z : ℂ) : ℂ :=
    (q:ℂ)*((((2/R-ε)*u:ℝ):ℂ)*v z+(lam:ℂ)*Complex.log (h:ℂ)-(ε*h:ℝ))
  let C (z : ℂ) : ℂ := (q:ℂ)*((2:ℂ)-(ε:ℂ)*z)*Complex.log (1-v z)
  have hL : AnalyticAt ℂ (fun z => Complex.log (1-v z)) w :=
    (analyticAt_const.sub hv).clog hSlit
  have hA : AnalyticAt ℂ A w := by unfold A; fun_prop
  have hC : AnalyticAt ℂ C w := by unfold C; fun_prop
  have hQ : AnalyticAt ℂ (fun z => Complex.exp (A z)*Complex.exp (C z)/(v z)^p) w :=
    (hA.cexp'.mul hC.cexp').div (hv.pow p) (pow_ne_zero _ hv0)
  have hCpx : (q:ℂ)*(lam:ℂ) = (p:ℂ) := by exact_mod_cast hp
  have hV : ∀ᶠ z in 𝓝 w, v z ≠ 0 :=
    hv.continuousAt.tendsto.eventually
      (isOpen_compl_singleton.mem_nhds (show v w ∈ ({(0:ℂ)}:Set ℂ)ᶜ by simpa using hv0))
  refine hQ.congr ?_
  filter_upwards [hV] with z hz
  have hExp :
      (q:ℂ)*localG u h R lam ε z (v z) =
        A z+C z-(p:ℂ)*Complex.log (v z) := by
    simp only [A,C,localG,Complex.ofReal_mul,Complex.ofReal_log hh.le]
    linear_combination -Complex.log (v z)*hCpx
  rw [hExp, Complex.exp_sub, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_log hz]

/-- Analytic gauge of the actual selected curved root; keeps the same
integer rank and does not assume that the target is off the real axis. -/
theorem firstMode_physical_outer_exp_analyticAt_integer
    {a b u h R lam ε q : ℝ} {χ : ℝ → ℝ} {p : ℕ} {w ell : ℂ}
    (hb : 0 < b) (hh : 0 < h) (hp : q*lam = (p:ℝ))
    (hc : ContinuousOn χ (Icc (-b) b)) (hL : χ (-b)=a) (hR : χ b=a)
    (hχ : ∀ y∈Ioo (-b) b, a < χ y)
    (hOff : w ∉ curvedCut b χ)
    (hv0 : rootSheet a u w (curvedRoot a b χ w) ≠ 0)
    (hSlit : 1-rootSheet a u w (curvedRoot a b χ w) ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun z => physicalMellinOuterExponential a b u h R lam ε q χ ell z) w := by
  let T := curvedRoot a b χ
  let v (z : ℂ) := rootSheet a u z (T z)
  have hT : AnalyticAt ℂ T w := curvedRoot_holomorphic hb hc hL hR hχ w hOff
  have hv : AnalyticAt ℂ v w := by unfold v rootSheet; fun_prop
  have hg := firstMode_exp_localG_analyticAt_integer (u:=u) (R:=R) (ε:=ε) hh hp hv hv0 hSlit
  have hConst : AnalyticAt ℂ (fun _ : ℂ => Complex.exp (-(q:ℂ)*ell/2)) w := analyticAt_const
  have hg' := hg.mul hConst
  refine hg'.congr (Filter.Eventually.of_forall fun z => ?_)
  change Complex.exp ((q:ℂ)*localG u h R lam ε z (v z)) *
    Complex.exp (-(q:ℂ)*ell/2) =
    Complex.exp ((q:ℂ)*(localG u h R lam ε z (v z)-ell/2))
  rw [← Complex.exp_add]
  congr 1 <;> ring

end
end Nuttall.DeficitII
