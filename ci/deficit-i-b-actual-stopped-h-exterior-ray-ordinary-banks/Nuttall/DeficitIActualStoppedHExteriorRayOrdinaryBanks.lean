import Nuttall.DeficitIActualStoppedHExteriorRayAmbient
import Nuttall.DeficitIPhysicalY2RegularVerticalBothOrdinaryBanks

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot CurvedQuarterRoot
open PhysicalCutClearance SzegoLocalTubeBound OuterLog PhysicalPhaseAdapter LowerEndpointGraph
open HomogeneousRow LensCommonCollar
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 2800000 in
/-- Both ordinary open-face traces on a true exterior vertical ray.
The same literal row, same c, and raw-none admission are preserved.
The traces are on full strict half-plane filters, not only on the
native sequence used by D9. -/
theorem actual_stopped_H_ordinary_banks_on_regular_exterior_ray
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (coef : Fin p→ℂ)
    {a b u h R lam dTube Xr Δ Kmax ρ M L η B G y : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (hρ : 0≤ρ) (hb : 0<b) (hu : 0<u)
    (HT : PhysicalCutTubeClearance a Δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ s∈Ioo (-b) b, a<χ s)
    (hEven : ∀ s∈Ioo (-b) b, χ (-s)=χ s)
    (hDeriv : ∀ s∈Ioo (-b) b, HasDerivAt χ (deriv χ s) s)
    (hy : b<y ∨ y< -b) (ell : ℂ) (j : Fin 2) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let w := cartPoint a y
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ coef ell
    dTube=d → 128<d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial coef)
      (scaledMellinWeight q τ d)) →
    H =ᶠ[𝓝 w] d8ActualMellinLipRawRow q p a b u h R lam d ε χ coef ell none →
    ∃ vWest vEast : ℂ,
      Tendsto (fun z => (H z).ofLp j) (𝓝[{z : ℂ | z.re<a}] w) (𝓝 vWest) ∧
      Tendsto (fun z => (H z).ofLp j) (𝓝[{z : ℂ | a<z.re}] w) (𝓝 vEast) := by
  intro ε d w H hdEq hda hg hLiteral
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hwY : w.im=y := cartPoint_im _ _
  have hwCut : w∉curvedCut b χ := by
    intro hm
    have hh := hm.1
    rw [hwY] at hh
    rcases hy with h|h
    · exact (not_le_of_gt h) hh.2
    · exact (not_le_of_gt h) hh.1
  have hwIm : w.im≠0 := by
    rw [hwY]
    rcases hy with h|h
    · exact (hb.trans h).ne'
    · exact (h.trans (neg_lt_zero.mpr hb)).ne
  have HT' : PhysicalCutTubeClearance a Δ Kmax d ρ M 128 (curvedCut b χ) := hdEq ▸ HT
  have HS' : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W := hdEq ▸ HS
  have hG := (actual_curvedG_and_phase_analytic_nonreal_off_cut
    (u:=u) (h:=h) (R:=R) (lam:=lam) (ε:=ε) hb hu hχ hEnds.1 hEnds.2 hRight hwCut hwIm).1
  have hN := actual_mellin_outerModelInv_entry_analyticAt_off_cut hd hρ HT' HS' hwCut
  let N := physicalMellinOuterModelInv a b d χ
  let g := fun z => (q:ℂ)*(localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z))-ell/2)
  let φ := fun z => LowerEndpointGraph.phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
  let Y := physicalHomogeneousY coef a b χ q τ d
  let P := kernelPolynomial coef
  let A := fun z => (P.eval z)*Complex.exp (-(g z))*N z 0 j
  let B' := fun z => Complex.exp (g z)*N z 1 j
  have hgc : ContinuousAt g w := continuousAt_const.mul (hG.continuousAt.sub continuousAt_const)
  have hng : ContinuousAt (fun z => -(g z)) w := by
    have hNeg : ContinuousAt (fun z : ℂ => -z) (g w) := continuous_neg.continuousAt
    exact hNeg.comp hgc
  have hA : ContinuousAt A w := (P.continuous.continuousAt.mul hng.cexp).mul (hN 0 j).continuousAt
  have hB : ContinuousAt B' w := hgc.cexp.mul (hN 1 j).continuousAt
  obtain ⟨vWest,vEast,hWest,hEast⟩ :=
    physicalY2_regular_vertical_both_ordinary_banks hq coef τ hX hb hχ hEnds hEven hDeriv hy hda hg
  have hXY' : ∀ᶠ z in 𝓝 w, (H z).ofLp j = A z+Y z 1*B' z := by
    filter_upwards [hLiteral] with z hEq
    have hS := actualMellin_lensRow_eq_rawYUSRow
      (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX coef (fun y hy => (hRight y hy).le) hda.le none ell z
    have hXY : (H z).ofLp j = A z+Y z 1*B' z := by
      rw [hEq]
      change (physicalMellinLensRow none q p a b u h R lam d ε χ coef ell z ᵥ* N z) j=_
      rw [hS]
      simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
      have hEnt := physicalYUSRow_entries none q ell
        (localG u h R lam ε z (rootSheet a u z (curvedRoot a b χ z)))
        (Complex.exp (weightLog d z)) (φ z) (Y z 0) (Y z 1)
      rw [hEnt.1,hEnt.2]
      simp only [physicalSLensCoefficient,mul_zero,add_zero,A,B',g,Y,P,physicalHomogeneousY_first]
      ring
    exact hXY
  have transfer (S : Set ℂ) (v : ℂ) (hv : Tendsto (fun z => Y z 1) (𝓝[S] w) (𝓝 v)) :
      Tendsto (fun z => (H z).ofLp j) (𝓝[S] w) (𝓝 (A w+v*B' w)) := by
    have hwA : Tendsto A (𝓝[S] w) (𝓝 (A w)) := hA.tendsto.mono_left nhdsWithin_le_nhds
    have hwB : Tendsto B' (𝓝[S] w) (𝓝 (B' w)) := hB.tendsto.mono_left nhdsWithin_le_nhds
    have hEqW : (fun z => (H z).ofLp j) =ᶠ[𝓝 w] (fun z => A z + Y z 1 * B' z) := hXY'
    exact (hwA.add (hv.mul hwB)).congr' (hEqW.symm.filter_mono nhdsWithin_le_nhds)
  exact ⟨_,_,transfer _ vWest hWest,transfer _ vEast hEast⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_ordinary_banks_on_regular_exterior_ray
