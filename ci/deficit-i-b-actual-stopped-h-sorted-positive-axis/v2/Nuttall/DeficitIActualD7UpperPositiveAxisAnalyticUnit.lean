import Nuttall.DeficitICauchyActualStoppedHUpperCapAnalytic
import Nuttall.DeficitICauchyActualStoppedHOldAiryExit

namespace Nuttall.DeficitI
open Complex Set Filter Metric LensCommonCollar LensHorizontalOverlap
open CurvedRoot TruncatedDeformation PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube
open RightStripBoundary OuterLog Airy Airy.Saddle
open scoped Matrix Matrix.Norms.Operator Topology
noncomputable section

set_option maxHeartbeats 2600000 in
theorem actualD7UpperCircleValue_old_positive_axis_analytic_unit
    (Q : Scales)
    (F F₁ F₂ : Bool→ℂ→ℂ) (n : ℕ)
    (a b u h R lam d ε ρ : ℝ) (χ : ℝ→ℝ)
    {Xr δ Kmax L M dlo dhi : ℝ} {Lc : ℂ→ℂ} {w : ℂ}
    (D : PhysicalEndpointInverseCertificate (cartPoint a b) Lc Q.R Q.S dlo dhi Q.K)
    (C : Chart Q (cartPoint a b) (F true) (F₁ true) (F₂ true) D.Z D.Z₁ 1)
    (hn : 0 < n) (hd : 0 < d) (hρ : 0≤ρ) (hdhi : 0 < dhi)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (hw : w∈ball (cartPoint a b) Q.R) (hModel : F true w∈ball (0:ℂ) Q.S)
    (hOld : (F true w).arg=0) (hPos : 0<(F true w).re)
    (hOff : w∉curvedCut b χ) (hClear : 128 < d*w.re)
    (hInner : 0<‖w-cartPoint a b‖) (hDisk : ‖w-cartPoint a b‖<ρ)
    (hρR : 2*ρ ≤ Q.R) (hρS : Q.U*(2*ρ) ≤ Q.S) (hSmall : Q.K*(2*ρ) ≤ Q.V⁻¹/8)
    (hTrueNeg : ∀ t∈Ioo 0 (2*ρ),
      ‖F true (cartPoint a b+t•I)‖=‖F true w‖ →
      (F true (cartPoint a b+t•I)).arg<0)
    :
    let φ := fun z => LowerEndpointGraph.phaseWithRoot a u h R lam ε z (curvedRoot a b χ z)
    (∀ l∈closedBall (0:ℂ) Q.S ∩ slitPlane, φ (D.Z l)= -(4/3:ℂ)*l^(3/2:ℂ)) →
    let P := actualD7UpperCircleValue (n:ℝ) ρ a b d χ (deriv χ) (F true) φ
    (∀ i j : Fin 2, AnalyticAt ℂ (fun z => P z i j) w) ∧ IsUnit (P w) := by
  intro φ hBranch P
  let A := cartPoint a b
  let l₀ := F true w
  let ζ (l : ℂ) := (((n:ℝ)^(2/3:ℝ):ℝ):ℂ)*l
  let N (l : ℂ) := actualD7OuterUnit a b d χ (deriv χ) (D.Z l)
  let f (l : ℂ) := actualD7HalfWeightUnit d (D.Z l)
  let base (l : ℂ) := d7PhysicalParametrix (N l) (f l) .upperRight (ζ l) (ζ l).arg
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hDiff : DifferentiableOn ℂ (F true) (ball A Q.R) :=
    fun z hz => (C.forward z (ball_subset_closedBall hz)).1.differentiableAt.differentiableWithinAt
  have hChart : AnalyticAt ℂ (F true) w := hDiff.analyticOnNhd isOpen_ball w hw
  have hSlit : l₀∈slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hPos)
  have hζPos : 0 < (ζ l₀).re := by
    simpa [ζ,Complex.mul_re] using mul_pos (Real.rpow_pos_of_pos hnR (2/3:ℝ)) hPos
  have hζSlit : ζ l₀∈slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hζPos)
  have hZ : D.Z l₀=w := C.left w (ball_subset_closedBall hw) (ball_subset_closedBall hModel)
  have hG := actualD7UpperCircleValue_eventually_eq_upperRightAtOldExit
    (q:=(n:ℝ)) (d:=d) (χ:=χ) Q D C
    hnR hdhi hInner hDisk hρR hρS hSmall hOld hModel hPos hTrueNeg hBranch
  have hModelN : ∀ᶠ z in 𝓝 w, F true z∈ball (0:ℂ) Q.S :=
    hChart.continuousAt.tendsto.eventually (isOpen_ball.mem_nhds hModel)
  have he : (fun z => base (F true z)) =ᶠ[𝓝 w] P := by
    filter_upwards [isOpen_ball.mem_nhds hw,hModelN,hG] with z hz hM hP
    have hx := C.left z (ball_subset_closedBall hz) (ball_subset_closedBall hM)
    have ha : (ζ (F true z)).arg=(F true z).arg :=
      Complex.arg_real_mul _ (Real.rpow_pos_of_pos hnR _)
    simpa only [base,N,f,hx,ha,ζ] using hP.symm
  have hP (i k : Fin 2) : AnalyticAt ℂ (fun z => P z i k) w := by
    have hb := physical_upper_fixed_sector_P_entry_analyticAt (q := (n:ℝ))
      .upperRight hd hρ HT HS D (ball_subset_closedBall hModel) hζSlit
      (by rwa [hZ]) (by rwa [hZ]) i k
    have hBase : AnalyticAt ℂ (fun l => base l i k) l₀ := by
      simpa only [base,N,f,ζ,actualD7PhysicalParametrix_value] using hb
    exact (hBase.comp hChart).congr (he.mono fun z hz => congrArg (fun M : Mat => M i k) hz)
  have hUnit : IsUnit (P w) := by
    have he' : ∀ᶠ z : ℂ in 𝓝 w, base (F true z) = P z := he
    have hAt := Filter.Eventually.self_of_nhds he'
    change base (F true w) = P w at hAt
    rw [← hAt]
    change IsUnit (d7PhysicalParametrix (N l₀) (f l₀) .upperRight (ζ l₀) (ζ l₀).arg)
    let z₀ := ζ l₀
    have hz₀ : z₀≠0 := slitPlane_ne_zero hζSlit
    let B₀ := d7B0Unit z₀ z₀.arg hz₀
    let T₀ := d7RightUnit z₀ z₀.arg
    have ha : IsUnit (physicalAiryMatrix z₀ .upperRight) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by rw [physicalAiryMatrix_det]; exact isUnit_one)
    rw [d7PhysicalParametrix_eq_units _ _ _ _ _ hz₀]
    change IsUnit ((N l₀:Mat)*(f l₀:Mat)*(↑B₀⁻¹:Mat)*
      physicalAiryMatrix z₀ .upperRight*(↑T₀⁻¹:Mat)*(↑(f l₀)⁻¹:Mat))
    exact ((((((N l₀).isUnit.mul (f l₀).isUnit).mul (B₀⁻¹).isUnit).mul ha).mul (T₀⁻¹).isUnit).mul
      ((f l₀)⁻¹).isUnit)
  exact ⟨hP,hUnit⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actualD7UpperCircleValue_old_positive_axis_analytic_unit
