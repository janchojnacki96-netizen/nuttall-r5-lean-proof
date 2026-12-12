import Nuttall.DeficitIActualUpperKNegativeAxisAngleBanks
import Nuttall.DeficitIPhysicalD7MovingAngleTendsto
import Nuttall.DeficitIActualKOuterModelOrdinaryBanks
import Nuttall.DeficitIRegularKCoreAndAiryBankJumps
import Nuttall.DeficitIAiryPhysicalTipInverse

namespace Nuttall.DeficitI
open Complex Set Filter CurvedRoot CurvedQuarterRoot TruncatedDeformation OuterLog OuterModel
open SzegoLocalTubeBound SzegoRegularizedTrace SzegoInfinity SzegoPhysicalTube
open Airy Airy.Saddle
open scoped Topology Matrix
noncomputable section

set_option maxHeartbeats 1100000 in
/-- The two true ordinary P limits at a regular upper in-disk K axis,
with the actual weighted core jump. The only unproved local geometric
receipts here are the strict chart-imaginary side and inactive exit
wedge on the two stated physical filters. -/
theorem actual_upper_K_negative_axis_P_two_banks
    {q ρ a b d Xr L η B G y : ℝ} {χ : ℝ→ℝ} {F φ : ℂ→ℂ}
    {U V W : Set ℂ}
    (hq : 0<q) (hd : 0<d)
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog d) U V W)
    (hy : y∈Ioo (-b) b) (hRight : a<χ y)
    (hClear : 128<d*χ y)
    (hF : ContinuousAt F (cartPoint (χ y) y))
    (hRe : (F (cartPoint (χ y) y)).re < 0)
    (hIm : (F (cartPoint (χ y) y)).im=0) :
    let k := cartPoint (χ y) y
    let ℓW := 𝓝[betweenCuts a b χ] k
    let ℓE := 𝓝[rightPatch a b χ] k
    let P := actualD7UpperCircleValue q ρ a b d χ (deriv χ) F φ
    (∀ᶠ z in ℓW, 0 < (F z).im) →
    (∀ᶠ z in ℓE, (F z).im < 0) →
    (∀ᶠ z in ℓW, ¬ physicalSameRadiusExitWedge F (cartPoint a b) I 1 (2*ρ) z) →
    (∀ᶠ z in ℓE, ¬ physicalSameRadiusExitWedge F (cartPoint a b) I 1 (2*ρ) z) →
    ∃ Pp Pm : Mat, Tendsto P ℓW (𝓝 Pp) ∧ Tendsto P ℓE (𝓝 Pm) ∧
      Pp=Pm*d7WeightedCore (Complex.exp (weightLog d k)) ∧ Pp.det≠0 ∧ Pm.det≠0 := by
  classical
  intro k ℓW ℓE P hW hE hShiftW hShiftE
  obtain ⟨hAW,hAE,hSectW,hSectE⟩ := actual_upper_K_negative_axis_argument_and_table_banks hF hRe hIm hW hE
  let Cq := (((q^(2/3:ℝ)):ℝ):ℂ)
  let ζ : ℂ→ℂ := fun z => Cq*F z
  let t : ℂ→ℂ := fun z => Complex.exp (weightLog d z/2)
  let t₀ := t k
  let T₀ := BranchCompatibility.stripRoot a b k
  let Dinf := szegoInfinity a b χ (deriv χ) (weightLog d)
  let gm := principalQuarter (cutRatio a b k)
  let gp := I*gm
  let L₀ := szegoH a b χ (deriv χ) (weightLog d) k
  let Dm := Complex.exp (weightLog d k/2+T₀*L₀)
  let Dp := Complex.exp (weightLog d k/2+(-T₀)*L₀)
  let Nm := outerModel Dinf gm Dm
  let Np := outerModel Dinf gp Dp
  let N : ℂ→Mat := fun z => (actualD7OuterUnit a b d χ (deriv χ) z : Mat)
  have hN := actual_K_outer_model_ordinary_banks HS hy hRight
  have hNp : Tendsto N ℓW (𝓝 Np) := hN.1
  have hNm : Tendsto N ℓE (𝓝 Nm) := hN.2.1
  have hJump : Np=Nm*d7WeightedCore (Complex.exp (weightLog d k)) := hN.2.2.2.2
  have hζ : ContinuousAt ζ k := continuousAt_const.mul hF
  have hζ₀ : ζ k≠0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq _).ne')
    (fun hz => hRe.ne (by change (F k).re = 0; rw [hz, Complex.zero_re]))
  have ht₀ : t₀≠0 := Complex.exp_ne_zero _
  have ht : ContinuousAt t k := by
    have hL : AnalyticAt ℂ (weightLog d) k := weightLog_analyticOnNhd_physical_domain hd k
      (by change 128 < d*k.re; simpa only [k,cartPoint_re] using hClear)
    exact (hL.div_const (c := (2:ℂ))).cexp.continuousAt
  let PW := d7Prefactor Np (d7Weight t₀) (ζ k) Real.pi *
    physicalAiryMatrix (ζ k) Ray.negative.plusSide * d7Tail (ζ k) Real.pi t₀
  let PE := d7Prefactor Nm (d7Weight t₀) (ζ k) (-Real.pi) *
    physicalAiryMatrix (ζ k) Ray.negative.minusSide * d7Tail (ζ k) (-Real.pi) t₀
  have hSide {ℓ : Filter ℂ} {N₀ : Mat} {θ : ℝ} (sec : Sector)
      (hsmall : ℓ ≤ 𝓝 k)
      (hN₀ : Tendsto N ℓ (𝓝 N₀)) (hA : Tendsto (fun z => (F z).arg) ℓ (𝓝 θ))
      (hSect : ∀ᶠ z in ℓ, d7CircleTableSector (F z).arg=sec)
      (hShift : ∀ᶠ z in ℓ, ¬ physicalSameRadiusExitWedge F (cartPoint a b) I 1 (2*ρ) z) :
      Tendsto P ℓ (𝓝 (d7Prefactor N₀ (d7Weight t₀) (ζ k) θ *
        physicalAiryMatrix (ζ k) sec * d7Tail (ζ k) θ t₀)) := by
    have H := tendsto_physical_d7_fixed_sector_explicit_angle
      (hζ.tendsto.mono_left hsmall) hA hN₀ (ht.tendsto.mono_left hsmall) hζ₀ ht₀ sec
    apply H.congr'
    filter_upwards [hSect,hShift] with z hs hsh
    have hf : decide (physicalSameRadiusExitWedge F (cartPoint a b) I 1 (2*ρ) z)=false := by simp [hsh]
    change _ = d7ShiftExit (decide (physicalSameRadiusExitWedge F (cartPoint a b) I 1 (2*ρ) z))
      (d7PhysicalParametrix (actualD7OuterUnit a b d χ (deriv χ) z) (actualD7HalfWeightUnit d z)
       (d7CircleTableSector (F z).arg) (ζ z) (F z).arg) _
    rw [hf,hs]
    simp only [d7ShiftExit,Bool.false_eq_true,if_false,d7PhysicalParametrix,
      d7Prefactor,d7Tail,N,t,actualD7HalfWeightUnit,mul_assoc] <;> rfl
  have hSquare : t₀*t₀=Complex.exp (weightLog d k) := by
    change Complex.exp (weightLog d k/2)*Complex.exp (weightLog d k/2) = _
    rw [← Complex.exp_add]
    congr 1
    ring
  have hi := szegoInfinity_ne_zero a b χ (deriv χ) (weightLog d)
  obtain ⟨hgm,_,_,_⟩ := curvedGamma_traces HS.graph.height_pos hy hRight
  have hDet (g H : ℂ) (hg : g≠0) (hH : H≠0) (sec : Sector) (θ : ℝ) :
      (d7Prefactor (outerModel Dinf g H) (d7Weight t₀) (ζ k) θ *
        physicalAiryMatrix (ζ k) sec * d7Tail (ζ k) θ t₀).det≠0 := by
    have hI := outerModel_inverse Dinf g H hi hg hH
    let N₀ : Matˣ := ⟨outerModel Dinf g H,outerModelInv Dinf g H,hI.1,hI.2⟩
    let F₀ : Matˣ := actualD7HalfWeightUnit d k
    let M := d7PhysicalParametrix N₀ F₀ sec (ζ k) θ
    let Mi := (F₀:Mat)*d7Right (ζ k) θ*(physicalAiryMatrix (ζ k) sec)⁻¹*
      d7B0 (ζ k) θ*(↑F₀⁻¹:Mat)*(↑N₀⁻¹:Mat)
    have hInv : M*Mi=1 ∧ Mi*M=1 :=
      d7PhysicalParametrix_inverse_pair_tip N₀ F₀ sec (ζ k) θ hζ₀
    have hU : IsUnit M := ⟨⟨M,Mi,hInv.1,hInv.2⟩,rfl⟩
    have hEq : d7Prefactor (outerModel Dinf g H) (d7Weight t₀) (ζ k) θ *
        physicalAiryMatrix (ζ k) sec * d7Tail (ζ k) θ t₀=M := by
      simp only [d7Prefactor,d7Tail,M,d7PhysicalParametrix,N₀,F₀,actualD7HalfWeightUnit,t₀,t,mul_assoc] <;> rfl
    rw [hEq]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hU).ne_zero
  refine ⟨PW,PE, hSide _ nhdsWithin_le_nhds hNp hAW hSectW hShiftW,
    hSide _ nhdsWithin_le_nhds hNm hAE hSectE hShiftE,
    regular_K_Airy_parametrix_banks_core_jump Nm Np (ζ k) hζ₀ t₀ t₀ _ ht₀ ht₀ hSquare hJump,?_,?_⟩
  · exact hDet gp Dp (mul_ne_zero Complex.I_ne_zero hgm) (Complex.exp_ne_zero _) _ _
  · exact hDet gm Dm hgm (Complex.exp_ne_zero _) _ _

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_upper_K_negative_axis_P_two_banks
