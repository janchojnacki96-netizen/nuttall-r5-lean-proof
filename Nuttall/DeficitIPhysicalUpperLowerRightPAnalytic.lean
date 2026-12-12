import Nuttall.DeficitIPhysicalAiryInverseAnalytic
import Nuttall.DeficitIMellinActualOuterInverseContinuity
import Nuttall.DeficitIPhysicalChartQuantitativeInverse

/-! Analyticity of the actual unshifted lower-right Airy parametrix
at an interior lower-right model point. It uses the same Mellin
Szegő scalar as the physical outer matrix. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set
open Nuttall.DeficitI.CurvedRoot Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.OuterModel Nuttall.DeficitI.OuterLog
open Nuttall.DeficitI.SzegoLocalTubeBound Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoInfinity Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Topology Matrix
noncomputable section

private theorem analytic_mat_mul_entry {A B : ℂ → Mat} {w : ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (fun z => A z i j) w)
    (hB : ∀ i j, AnalyticAt ℂ (fun z => B z i j) w)
    (i j : Fin 2) : AnalyticAt ℂ (fun z => (A z*B z) i j) w := by
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

private theorem analytic_diag_pair_entry {f g : ℂ → ℂ} {w : ℂ}
    (hf : AnalyticAt ℂ f w) (hg : AnalyticAt ℂ g w) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => Matrix.diagonal (![f z,g z]:Fin 2 → ℂ) i j) w := by
  fin_cases i <;> fin_cases j
  · exact hf
  · exact analyticAt_const
  · exact analyticAt_const
  · exact hg

private theorem analytic_gaugeInv_entry {f : ℂ → ℂ} {w : ℂ}
    (hf : AnalyticAt ℂ f w) (h₀ : f w ≠ 0) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => JumpAlgebra.gaugeInv (f z) i j) w := by
  have he (x : ℂ) : JumpAlgebra.gaugeInv x = Matrix.diagonal ![x,x⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp_rw [he]
  exact analytic_diag_pair_entry hf (hf.inv h₀) i j

private theorem analytic_gauge_entry {f : ℂ → ℂ} {w : ℂ}
    (hf : AnalyticAt ℂ f w) (h₀ : f w ≠ 0) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => JumpAlgebra.gauge (f z) i j) w := by
  have he (x : ℂ) : JumpAlgebra.gauge x = JumpAlgebra.gaugeInv x⁻¹ := by
    simp [JumpAlgebra.gauge,JumpAlgebra.gaugeInv]
  simp_rw [he]
  exact analytic_gaugeInv_entry (hf.inv h₀) (inv_ne_zero h₀) i j

theorem physical_Airy_fixed_sector_matrix_entry_analyticAt (sector : Sector) (w : ℂ) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => physicalAiryMatrix z sector i j) w := by
  have hrot (k : ℕ) : Differentiable ℂ (rotated AiVertical k) := by
    intro z
    exact ((AiVertical_entire _).comp z (differentiableAt_id.const_mul _)).const_mul _
  have hcol (k : ℕ) (i : Fin 2) :
      AnalyticAt ℂ (fun z => airyColumn AiVertical k z i) w := by
    fin_cases i
    · change AnalyticAt ℂ
        (fun z : ℂ => (Real.sqrt (2*Real.pi):ℂ)*rotated AiVertical k z) w
      exact analyticAt_const.mul ((hrot k).analyticAt w)
    · change AnalyticAt ℂ
        (fun z : ℂ => (Real.sqrt (2*Real.pi):ℂ)*(-I*deriv (rotated AiVertical k) z)) w
      exact analyticAt_const.mul (analyticAt_const.mul ((hrot k).analyticAt w).deriv)
  cases sector <;> fin_cases j
  · exact hcol 0 i
  · exact (hcol 2 i).neg
  · exact (hcol 1 i).neg
  · exact (hcol 2 i).neg
  · exact (hcol 2 i).neg
  · exact hcol 1 i
  · exact hcol 0 i
  · exact hcol 1 i

theorem physical_Airy_lowerRight_matrix_entry_analyticAt (w : ℂ) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => physicalAiryMatrix z .lowerRight i j) w :=
  physical_Airy_fixed_sector_matrix_entry_analyticAt .lowerRight w i j

set_option maxHeartbeats 1000000 in
theorem physical_upper_outerN_entry_analyticAt
    {a b Xr δ Kmax d ρ M L η B G : ℝ} {χ χ' : ℝ → ℝ} {U V W : Set ℂ}
    (hd : 0 < d) (hρ : 0 ≤ ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ χ' (weightLog d) U V W)
    {w : ℂ} (hoff : w ∉ curvedCut b χ) (i j : Fin 2) :
    let Dinf := szegoInfinity a b χ χ' (weightLog d)
    AnalyticAt ℂ (fun z => outerModel Dinf (curvedGamma a b χ z)
      (szegoFunction a b χ χ' (weightLog d) z) i j) w := by
  intro Dinf
  have hγ : AnalyticAt ℂ (curvedGamma a b χ) w := by
    have hopen : IsOpen (curvedCut b χ)ᶜ := (curvedCut_closed HS.graph.graph_cont).isOpen_compl
    have hDiff : DifferentiableOn ℂ (curvedGamma a b χ) (curvedCut b χ)ᶜ := by
      intro z hz
      exact (curvedGamma_global_diff HS.graph.height_pos HS.graph.graph_cont
        HS.graph.left_end HS.graph.right_end (fun y hy => (HS.graph.graph_value y hy).1)
        hz).differentiableWithinAt
    exact hDiff.analyticOnNhd hopen w hoff
  have hS := actual_mellin_szegoFunction_analytic_off_cut hd hρ HT HS w hoff
  have h₀ : szegoFunction a b χ χ' (weightLog d) w ≠ 0 := Complex.exp_ne_zero _
  let Gγ : ℂ → Mat := fun z => JumpAlgebra.gaugeInv (curvedGamma a b χ z)
  let GD : ℂ → Mat := fun z => JumpAlgebra.gauge (szegoFunction a b χ χ' (weightLog d) z)
  let C₀ : ℂ → Mat := fun _ => outerBasis
  let C₁ : ℂ → Mat := fun _ => outerBasisInv
  let Cinf : ℂ → Mat := fun _ => JumpAlgebra.gaugeInv Dinf
  have hGγ (i j : Fin 2) : AnalyticAt ℂ (fun z => Gγ z i j) w :=
    analytic_gaugeInv_entry hγ (curvedGamma_ne_zero a b χ w) i j
  have hGD (i j : Fin 2) : AnalyticAt ℂ (fun z => GD z i j) w :=
    analytic_gauge_entry hS h₀ i j
  have hC₀ (i j : Fin 2) : AnalyticAt ℂ (fun z => C₀ z i j) w := analyticAt_const
  have hC₁ (i j : Fin 2) : AnalyticAt ℂ (fun z => C₁ z i j) w := analyticAt_const
  have hCinf (i j : Fin 2) : AnalyticAt ℂ (fun z => Cinf z i j) w := analyticAt_const
  have hM (i j : Fin 2) : AnalyticAt ℂ (fun z => (C₀ z*Gγ z*C₁ z) i j) w :=
    analytic_mat_mul_entry (analytic_mat_mul_entry hC₀ hGγ) hC₁ i j
  change AnalyticAt ℂ (fun z => (Cinf z*(C₀ z*Gγ z*C₁ z)*GD z) i j) w
  exact analytic_mat_mul_entry (analytic_mat_mul_entry hCinf hM) hGD i j

set_option maxHeartbeats 1200000 in
theorem physical_upper_fixed_sector_P_entry_analyticAt
    {a b Xr δ Kmax d ρ M L η B G r s dlo dhi K q : ℝ} {χ χ' : ℝ → ℝ}
    {U V W : Set ℂ} {A : ℂ} {Lchart : ℂ → ℂ}
    (sector : Sector) (hd : 0 < d) (hρ : 0 ≤ ρ)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ χ' (weightLog d) U V W)
    (Z : PhysicalEndpointInverseCertificate A Lchart r s dlo dhi K)
    {l₀ : ℂ} (hl₀ : l₀ ∈ closedBall (0:ℂ) s)
    (hSlit : (((q^(2/3:ℝ):ℝ):ℂ)*l₀) ∈ slitPlane)
    (hoff : Z.Z l₀ ∉ curvedCut b χ) (hClear : 128 < d*(Z.Z l₀).re) (i j : Fin 2) :
    let ζ := fun l : ℂ => ((q^(2/3:ℝ):ℝ):ℂ)*l
    let Glog := fun l => weightLog d (Z.Z l)
    let Fplus := fun l => Matrix.diagonal (![Complex.exp (Glog l/2),
      Complex.exp (-(Glog l/2))]:Fin 2 → ℂ)
    let Fminus := fun l => Matrix.diagonal (![Complex.exp (-(Glog l/2)),
      Complex.exp (Glog l/2)]:Fin 2 → ℂ)
    let N := fun l => outerModel (szegoInfinity a b χ χ' (weightLog d))
      (curvedGamma a b χ (Z.Z l)) (szegoFunction a b χ χ' (weightLog d) (Z.Z l))
    AnalyticAt ℂ
      (fun l => (N l*Fplus l*d7B0Inverse (ζ l) (ζ l).arg*physicalAiryMatrix (ζ l) sector*
        d7RightInverse (ζ l) (ζ l).arg*Fminus l) i j) l₀ := by
  intro ζ Glog Fplus Fminus N
  have hZ : AnalyticAt ℂ Z.Z l₀ := Z.analytic l₀ hl₀
  have hN (i j : Fin 2) : AnalyticAt ℂ (fun l => N l i j) l₀ :=
    (physical_upper_outerN_entry_analyticAt hd hρ HT HS hoff i j).comp hZ
  have hLog : AnalyticAt ℂ Glog l₀ :=
    (weightLog_analyticOnNhd_physical_domain hd _ hClear).comp hZ
  have hx : AnalyticAt ℂ (fun l => Complex.exp (Glog l/2)) l₀ :=
    (hLog.div_const (c := (2:ℂ))).cexp
  have hy : AnalyticAt ℂ (fun l => Complex.exp (-(Glog l/2))) l₀ :=
    (hLog.div_const (c := (2:ℂ))).neg.cexp
  have hF₁ (i j : Fin 2) : AnalyticAt ℂ (fun l => Fplus l i j) l₀ :=
    analytic_diag_pair_entry hx hy i j
  have hF₂ (i j : Fin 2) : AnalyticAt ℂ (fun l => Fminus l i j) l₀ :=
    analytic_diag_pair_entry hy hx i j
  have hζ : AnalyticAt ℂ ζ l₀ := analyticAt_const.mul analyticAt_id
  have hB (i j : Fin 2) :
      AnalyticAt ℂ (fun l => d7B0Inverse (ζ l) (ζ l).arg i j) l₀ :=
    (physical_Airy_inverse_factors_analyticAt_principal hSlit i j).1.comp hζ
  have hT (i j : Fin 2) :
      AnalyticAt ℂ (fun l => d7RightInverse (ζ l) (ζ l).arg i j) l₀ :=
    (physical_Airy_inverse_factors_analyticAt_principal hSlit i j).2.comp hζ
  have hA (i j : Fin 2) :
      AnalyticAt ℂ (fun l => physicalAiryMatrix (ζ l) sector i j) l₀ :=
    (physical_Airy_fixed_sector_matrix_entry_analyticAt sector (ζ l₀) i j).comp hζ
  exact analytic_mat_mul_entry
    (analytic_mat_mul_entry (analytic_mat_mul_entry
      (analytic_mat_mul_entry (analytic_mat_mul_entry hN hF₁) hB) hA) hT)
    hF₂ i j

set_option maxHeartbeats 1200000 in
theorem physical_upper_lowerRight_P_entry_analyticAt
    {a b Xr δ Kmax d ρ M L η B G r s dlo dhi K q : ℝ} {χ χ' : ℝ → ℝ}
    {U V W : Set ℂ} {A : ℂ} {Lchart : ℂ → ℂ}
    (hd : 0 < d) (hρ : 0 ≤ ρ) (hq : 0 < q)
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ χ' (weightLog d) U V W)
    (Z : PhysicalEndpointInverseCertificate A Lchart r s dlo dhi K)
    {l₀ : ℂ} (hl₀ : l₀ ∈ closedBall (0:ℂ) s) (hRe : 0 < l₀.re)
    (hoff : Z.Z l₀ ∉ curvedCut b χ) (hClear : 128 < d*(Z.Z l₀).re) (i j : Fin 2) :
    let ζ := fun l : ℂ => ((q^(2/3:ℝ):ℝ):ℂ)*l
    let Glog := fun l => weightLog d (Z.Z l)
    let Fplus := fun l => Matrix.diagonal (![Complex.exp (Glog l/2),
      Complex.exp (-(Glog l/2))]:Fin 2 → ℂ)
    let Fminus := fun l => Matrix.diagonal (![Complex.exp (-(Glog l/2)),
      Complex.exp (Glog l/2)]:Fin 2 → ℂ)
    let N := fun l => outerModel (szegoInfinity a b χ χ' (weightLog d))
      (curvedGamma a b χ (Z.Z l)) (szegoFunction a b χ χ' (weightLog d) (Z.Z l))
    AnalyticAt ℂ
      (fun l => (N l*Fplus l*d7B0Inverse (ζ l) (ζ l).arg*physicalAiryMatrix (ζ l) .lowerRight*
        d7RightInverse (ζ l) (ζ l).arg*Fminus l) i j) l₀ := by
  have hSlit : (((q^(2/3:ℝ):ℝ):ℂ)*l₀) ∈ slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
    simpa [Complex.mul_re] using mul_pos (Real.rpow_pos_of_pos hq (2/3:ℝ)) hRe
  exact physical_upper_fixed_sector_P_entry_analyticAt .lowerRight hd hρ HT HS Z hl₀ hSlit hoff hClear i j

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_Airy_lowerRight_matrix_entry_analyticAt
#print axioms Nuttall.DeficitI.physical_upper_outerN_entry_analyticAt
#print axioms Nuttall.DeficitI.physical_upper_lowerRight_P_entry_analyticAt

#print axioms Nuttall.DeficitI.physical_Airy_fixed_sector_matrix_entry_analyticAt
#print axioms Nuttall.DeficitI.physical_upper_fixed_sector_P_entry_analyticAt
