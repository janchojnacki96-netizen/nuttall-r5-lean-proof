import Nuttall.DeficitISzegoActualKBankTraces
import Nuttall.DeficitIOuterModel
import Nuttall.DeficitIOuterLog
import Nuttall.DeficitISzegoInfinity

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation CurvedRoot CurvedQuarterRoot
open CurvedCauchyDeformation BranchCompatibility VerticalRoot
open SzegoRegularizedTrace SzegoLocalTubeBound SzegoInfinity OuterModel OuterLog
open scoped Topology Matrix
noncomputable section

private theorem actual_K_gaugeInv_continuousAt {z : ℂ} (hz : z≠0) :
    ContinuousAt JumpAlgebra.gaugeInv z := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [JumpAlgebra.gaugeInv]
  all_goals first | exact tendsto_id | exact tendsto_id.inv₀ hz

private theorem actual_K_gauge_continuousAt {z : ℂ} (hz : z≠0) :
    ContinuousAt JumpAlgebra.gauge z := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [JumpAlgebra.gauge]
  all_goals first | exact tendsto_id | exact tendsto_id.inv₀ hz

/-- Exact two actual outer-model traces at regular K, including the
ordinary inverse and the literal weighted core jump. No θ or
non-tangential bank labels substitute for the actual cut sectors. -/
theorem actual_K_outer_model_ordinary_banks
    {a b d Xr L η B G : ℝ} {χ : ℝ→ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    {y : ℝ} (hy : y∈Ioo (-b) b) (hRight : a<χ y) :
    let k := cartPoint (χ y) y
    let T₀ := stripRoot a b k
    let Γ := curvedGamma a b χ
    let gp := I*principalQuarter (cutRatio a b k)
    let gm := principalQuarter (cutRatio a b k)
    let D := szegoFunction a b χ (deriv χ) (weightLog d)
    let Dinf := szegoInfinity a b χ (deriv χ) (weightLog d)
    let H₀ := szegoH a b χ (deriv χ) (weightLog d) k
    let Dp := Complex.exp (weightLog d k/2+(-T₀)*H₀)
    let Dm := Complex.exp (weightLog d k/2+T₀*H₀)
    let Np := outerModel Dinf gp Dp
    let Nm := outerModel Dinf gm Dm
    let Nip := outerModelInv Dinf gp Dp
    let Nim := outerModelInv Dinf gm Dm
    let N := fun w => outerModel Dinf (Γ w) (D w)
    let Ni := fun w => outerModelInv Dinf (Γ w) (D w)
    Tendsto N (𝓝[betweenCuts a b χ] k) (𝓝 Np) ∧
    Tendsto N (𝓝[rightPatch a b χ] k) (𝓝 Nm) ∧
    Tendsto Ni (𝓝[betweenCuts a b χ] k) (𝓝 Nip) ∧
    Tendsto Ni (𝓝[rightPatch a b χ] k) (𝓝 Nim) ∧
    Np=Nm*JumpAlgebra.core (Complex.exp (weightLog d k)) := by
  intro k T₀ Γ gp gm D Dinf H₀ Dp Dm Np Nm Nip Nim N Ni
  obtain ⟨hgm,hgp,hΓp,hΓm⟩ := curvedGamma_traces HS.graph.height_pos hy hRight
  have hi : gp≠0 := mul_ne_zero Complex.I_ne_zero hgm
  obtain ⟨hDp,hDm,hprod⟩ := actual_localTube_szego_K_bank_traces HS hy
  have hDpn : Dp≠0 := Complex.exp_ne_zero _
  have hDmn : Dm≠0 := Complex.exp_ne_zero _
  have hOut {l : Filter ℂ} {g e : ℂ}
      (hg : Tendsto Γ l (𝓝 g)) (he : Tendsto D l (𝓝 e))
      (hgn : g≠0) (hen : e≠0) :
      Tendsto N l (𝓝 (outerModel Dinf g e)) ∧
      Tendsto Ni l (𝓝 (outerModelInv Dinf g e)) := by
    have h1 := (actual_K_gaugeInv_continuousAt hgn).tendsto.comp hg
    have h2 := (actual_K_gaugeInv_continuousAt hen).tendsto.comp he
    have h3 := (actual_K_gaugeInv_continuousAt (inv_ne_zero hgn)).tendsto.comp (hg.inv₀ hgn)
    have h4 : Tendsto (fun x => JumpAlgebra.gauge (D x)) l (𝓝 (JumpAlgebra.gauge e)) :=
      (actual_K_gauge_continuousAt hen).tendsto.comp he
    refine ⟨?_,?_⟩
    · change Tendsto (fun x => JumpAlgebra.gaugeInv Dinf *
          (outerBasis*JumpAlgebra.gaugeInv (Γ x)*outerBasisInv)*JumpAlgebra.gauge (D x)) l _
      exact (tendsto_const_nhds.mul ((tendsto_const_nhds.mul h1).mul tendsto_const_nhds)).mul h4
    · change Tendsto (fun x => JumpAlgebra.gaugeInv (D x) *
          (outerBasis*JumpAlgebra.gaugeInv ((Γ x)⁻¹)*outerBasisInv)*JumpAlgebra.gauge Dinf) l _
      exact (h2.mul ((tendsto_const_nhds.mul h3).mul tendsto_const_nhds)).mul tendsto_const_nhds
  obtain ⟨hp,hpi⟩ := hOut hΓp hDp hi hDpn
  obtain ⟨hm,hmi⟩ := hOut hΓm hDm hgm hDmn
  exact ⟨hp,hm,hpi,hmi,outerModel_jump hgm hgp hDmn hDpn ((mul_comm Dm Dp).trans hprod)⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_K_outer_model_ordinary_banks
