import Nuttall.DeficitIActualKBranchFreeGaugeTraces
import Nuttall.DeficitIOuterLog

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation CurvedRoot CurvedQuarterRoot
open CurvedCauchyDeformation BranchCompatibility VerticalRoot
open PhysicalPhaseAdapter LowerEndpointGraph OuterLog
open scoped Topology
noncomputable section

/-- Actual open-lens coefficient ordinary limits on regular K.
Both saddle gauges are evaluated at their own physical root on each
bank, so the two beta limits are inverse ratios before multiplication
by the same literal weight inverse. -/
theorem actual_K_ordinary_lip_shear_bank_limits
    {q p : ℕ} {a b u h R lam d ε : ℝ} {χ : ℝ→ℝ} (ell : ℂ)
    (hu : 0<u) (hh : 0<h) (hb : 0<b) (hd : 0<d)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    {y : ℝ} (hy : y∈Ioo (-b) b) (hRight : a<χ y) (hClear : 128≤d*χ y) :
    let k := cartPoint (χ y) y
    let T₀ := stripRoot a b k
    let G := fun w T => localG u h R lam ε w (rootSheet a u w T)
    let tp := Complex.exp ((q:ℂ)*(G k (-T₀)-ell/2))
    let tm := Complex.exp ((q:ℂ)*(G k T₀-ell/2))
    let f := fun w => Complex.exp (weightLog d w)
    let β := fun w => (f w)⁻¹ * Complex.exp (-((q:ℂ)*
      phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)))
    Tendsto β (𝓝[betweenCuts a b χ] k) (𝓝 ((f k)⁻¹*(tm/tp))) ∧
      Tendsto β (𝓝[rightPatch a b χ] k) (𝓝 ((f k)⁻¹*(tp/tm))) := by
  intro k T₀ G tp tm f β
  let Tp := curvedRoot a b χ
  let g (w T : ℂ) := Complex.exp ((q:ℂ)*(G w T-ell/2))
  have hk : 128≤d*k.re := by simpa [k,cartPoint_re] using hClear
  have hPos : 0<k.re := by
    by_contra! hh
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hd.le hh]
  have hY : k.im ∈ Ioo (-b) b := by simpa [k,cartPoint_im] using hy
  have hSq : T₀^2=(k-(a:ℂ))^2+(b:ℂ)^2 := (stripRoot_data (a:=a) hY).1
  have hN : (-T₀)^2=(k-(a:ℂ))^2+(b:ℂ)^2 := by rw [neg_sq,hSq]
  obtain ⟨hP,hM⟩ := curvedRoot_strip_traces hb hy hRight
  have hPm : Tendsto (fun w => g w (Tp w)) (𝓝[betweenCuts a b χ] k) (𝓝 tp) :=
    actual_K_tendsto_exp_gauge_of_root (root:=Tp) ell hu hh hPos ha hb₂ hDegree hN hP
  have hMm : Tendsto (fun w => g w (Tp w)) (𝓝[rightPatch a b χ] k) (𝓝 tm) :=
    actual_K_tendsto_exp_gauge_of_root (root:=Tp) ell hu hh hPos ha hb₂ hDegree hSq hM
  have hMo : Tendsto (fun w => g w (-Tp w)) (𝓝[rightPatch a b χ] k) (𝓝 tp) :=
    actual_K_tendsto_exp_gauge_of_root (root:=fun w => -Tp w) ell hu hh hPos ha hb₂ hDegree hN hM.neg
  have hPo : Tendsto (fun w => g w (-Tp w)) (𝓝[betweenCuts a b χ] k) (𝓝 tm) :=
    actual_K_tendsto_exp_gauge_of_root (root:=fun w => -Tp w) ell hu hh hPos ha hb₂ hDegree hSq
      (by simpa only [neg_neg] using hP.neg)
  have hf : ContinuousAt f k := (weightLog_hasDerivAt hd hk).continuousAt.cexp
  have hfi : ContinuousAt (fun w => (f w)⁻¹) k := hf.inv₀ (Complex.exp_ne_zero _)
  have hEq : β = fun w => (f w)⁻¹*(g w (-Tp w)/g w (Tp w)) := by
    funext w
    unfold β g phaseWithRoot G Tp
    congr 1
    rw [← Complex.exp_sub]
    congr 1
    ring
  rw [hEq]
  exact ⟨(hfi.continuousWithinAt.tendsto).mul (hPo.div hPm (Complex.exp_ne_zero _)),
    (hfi.continuousWithinAt.tendsto).mul (hMo.div hMm (Complex.exp_ne_zero _))⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_K_ordinary_lip_shear_bank_limits
