import Nuttall.DeficitIOuterPhysicalPrefactor
import Nuttall.DeficitIAiryPrefactorJumps

/-! Literal actual D7 value-side units and prefactor constants.
They are the same Szegő/weight fields used by B's normalized rows.
No boundary trace, Airy jump or norm of the final jump is asserted. -/
namespace Nuttall.DeficitI

open Complex Set Metric
open Nuttall.DeficitI.TruncatedDeformation Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.SzegoRegularizedTrace Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.OuterLog Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.OuterPhysicalPrefactor Nuttall.DeficitI.Airy Nuttall.DeficitI.Airy.Saddle
open scoped Matrix Matrix.Norms.Operator

noncomputable section

set_option autoImplicit false

/-- The actual outer model and its existing analytic inverse, as
a genuine unit. No arbitrary inverse or new normalization. -/
def actualD7OuterUnit (a b d : ℝ) (χ χ' : ℝ→ℝ) (w : ℂ) :
    (Matrix (Fin 2) (Fin 2) ℂ)ˣ := by
  let I₀ := szegoInfinity a b χ χ' (weightLog d)
  let γ := curvedGamma a b χ w
  let D₀ := szegoFunction a b χ χ' (weightLog d) w
  have H := outerModel_inverse I₀ γ D₀ (szegoInfinity_ne_zero _ _ _ _ _)
    (curvedGamma_ne_zero _ _ _ _) (Complex.exp_ne_zero _)
  exact ⟨outerModel I₀ γ D₀,outerModelInv I₀ γ D₀,H.1,H.2⟩

/-- Both value projections are the existing, literal B fields. -/
theorem actualD7OuterUnit_value
    (a b d : ℝ) (χ χ' : ℝ→ℝ) (w : ℂ) :
    let dinf := szegoInfinity a b χ χ' (weightLog d)
    let γ := curvedGamma a b χ w
    let D := szegoFunction a b χ χ' (weightLog d) w
    (↑(actualD7OuterUnit a b d χ χ' w) : Matrix (Fin 2) (Fin 2) ℂ)=outerModel dinf γ D ∧
    (↑(actualD7OuterUnit a b d χ χ' w)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)=outerModelInv dinf γ D :=
  ⟨rfl,rfl⟩

/-- The diagonal half-weight unit at the same physical evaluation
point as N; its inverse is the opposite half-weight. -/
def actualD7HalfWeightUnit (d : ℝ) (w : ℂ) :
    (Matrix (Fin 2) (Fin 2) ℂ)ˣ := by
  let t := Complex.exp (weightLog d w/2)
  have H := d7Weight_inverse_pair t (Complex.exp_ne_zero _)
  exact ⟨d7Weight t,d7WeightInverse t,H.1,H.2⟩

/-- Exact B fixed-sector diagonal factors, including the inverse
entries. This is algebra on literal fields, not a new continuity
proof or a relabeling of P. -/
theorem actualD7HalfWeightUnit_value
    (d : ℝ) (w : ℂ) :
    let g := weightLog d w
    (↑(actualD7HalfWeightUnit d w) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (![Complex.exp (g/2),Complex.exp (-(g/2))]:Fin 2→ℂ) ∧
    (↑(actualD7HalfWeightUnit d w)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal (![Complex.exp (-(g/2)),Complex.exp (g/2)]:Fin 2→ℂ) := by
  intro g
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [actualD7HalfWeightUnit,d7Weight,d7WeightInverse,g,Complex.exp_neg]

/-- Structurally the same unshifted pointwise P as B's fixed-sector
analytic theorem, expressed using the two actual value-side units. -/
theorem actualD7PhysicalParametrix_value
    (a b d : ℝ) (χ χ' : ℝ→ℝ) (w ζ : ℂ) (S : Nuttall.DeficitI.Airy.Sector) :
    let g := weightLog d w
    let N := outerModel (szegoInfinity a b χ χ' (weightLog d))
      (curvedGamma a b χ w) (szegoFunction a b χ χ' (weightLog d) w)
    let Fplus := Matrix.diagonal (![Complex.exp (g/2),Complex.exp (-(g/2))]:Fin 2→ℂ)
    let Fminus := Matrix.diagonal (![Complex.exp (-(g/2)),Complex.exp (g/2)]:Fin 2→ℂ)
    d7PhysicalParametrix (actualD7OuterUnit a b d χ χ' w)
        (actualD7HalfWeightUnit d w) S ζ ζ.arg =
      N*Fplus*d7B0Inverse ζ ζ.arg*physicalAiryMatrix ζ S*d7RightInverse ζ ζ.arg*Fminus := by
  intro g N Fplus Fminus
  unfold d7PhysicalParametrix
  rw [(actualD7HalfWeightUnit_value d w).1,(actualD7HalfWeightUnit_value d w).2] <;> rfl

private theorem actualD7HalfWeightUnit_norms {d G : ℝ} {w : ℂ}
    (hG : ‖weightLog d w‖≤G) :
    ‖(↑(actualD7HalfWeightUnit d w) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ Real.exp (G/2) ∧
    ‖(↑(actualD7HalfWeightUnit d w)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ Real.exp (G/2) := by
  have hHalf : ‖weightLog d w/2‖≤G/2 := by
    rw [norm_div,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
    exact div_le_div_of_nonneg_right hG (by norm_num)
  obtain ⟨h,h'⟩ := norm_exp_and_inverse_le hHalf
  constructor
  · change ‖d7Weight (Complex.exp (weightLog d w/2))‖≤_
    rw [mat2_norm_eq_max_row_sum]
    simpa [d7Weight] using
      max_le h h'
  · change ‖d7WeightInverse (Complex.exp (weightLog d w/2))‖≤_
    rw [mat2_norm_eq_max_row_sum]
    simpa [d7WeightInverse] using
      max_le h' h

private theorem actualD7Circle_tip_distances
    {a b B ρ σ : ℝ} {w : ℂ}
    (hσ : σ=1 ∨ σ= -1) (hρ : 0<ρ) (hρb : ρ≤b) (hbB : b≤B)
    (hw : ‖w-cartPoint a (σ*b)‖=ρ) :
    ρ≤‖w-cartPoint a b‖ ∧ ρ≤‖w-cartPoint a (-b)‖ ∧
      ‖w-cartPoint a b‖≤3*B ∧ ‖w-cartPoint a (-b)‖≤3*B := by
  let A := cartPoint a b
  let D := cartPoint a (-b)
  have hAD : ‖A-D‖=2*b := by
    have H : A-D=((2*b:ℝ):ℂ)*Complex.I := by
      simp only [A,D,cartPoint]
      push_cast <;> ring
    rw [H,norm_mul,Complex.norm_I,mul_one,Complex.norm_of_nonneg (by linarith only [hρ,hρb])]
  have hDA : ‖D-A‖=2*b := (norm_sub_rev _ _).trans hAD
  have hU : ‖w-A‖≤‖w-D‖+2*b := by
    have H := norm_add_le (w-D) (D-A)
    rwa [sub_add_sub_cancel,hDA] at H
  have hD : ‖w-D‖≤‖w-A‖+2*b := by
    have H := norm_add_le (w-A) (A-D)
    rwa [sub_add_sub_cancel,hAD] at H
  have hLo : 2*b≤‖w-A‖+‖w-D‖ := by
    have H := norm_add_le (A-w) (w-D)
    rw [sub_add_sub_cancel,hAD,norm_sub_rev A w] at H
    exact H
  change ρ≤‖w-A‖ ∧ ρ≤‖w-D‖ ∧ ‖w-A‖≤3*B ∧ ‖w-D‖≤3*B
  have hOwnCap : ρ≤3*B := by linarith only [hρ,hρb,hbB]
  have hOtherCap : ρ+2*b≤3*B := by linarith only [hρb,hbB]
  rcases hσ with h|h
  · have H : ‖w-A‖=ρ := by simpa [A,h] using hw
    have hlo : ρ≤‖w-D‖ := by rw [H] at hLo; linarith only [hLo,hρb]
    have hhi : ‖w-D‖≤ρ+2*b := by simpa only [H] using hD
    exact ⟨H.ge,hlo,H.trans_le hOwnCap,hhi.trans hOtherCap⟩
  · have H : ‖w-D‖=ρ := by simpa [D,h] using hw
    have hlo : ρ≤‖w-A‖ := by rw [H] at hLo; linarith only [hLo,hρb]
    have hhi : ‖w-A‖≤ρ+2*b := by simpa only [H] using hU
    exact ⟨hlo,H.ge,hhi.trans hOtherCap,H.trans_le hOwnCap⟩

/-- Actual C51 pointwise positive value caps on either physical
circle, with the same HT/HS. The unit identities above and these
field caps are the value-side inputs of D7CircleTrace. -/
theorem actual_d7_circle_value_caps
    {a b Xr L δ Kmax d ρ M W σ : ℝ} {χ χ' : ℝ→ℝ} {w : ℂ}
    (HT : PhysicalCutTubeClearance a δ Kmax d ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ χ' (weightLog d)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain d) (physicalSzegoGuard a))
    (hL : 0≤L) (hσ : σ=1 ∨ σ= -1) (hρ : 0<ρ) (hρb : ρ≤b) (hbW : b≤W)
    (hM : 1<M) (hw : ‖w-cartPoint a (σ*b)‖=ρ) (hoff : w∉curvedCut b χ) :
    let N := actualD7OuterUnit a b d χ χ' w
    let F := actualD7HalfWeightUnit d w
    let G := physicalSzegoValueCap δ Kmax
    let K := 2*Real.exp (szegoInfinityExponentCap G L)*
      Real.exp (physicalSzegoExponentCap δ Kmax L)*Real.sqrt (Real.sqrt (3*W))
    0<K ∧
      ‖(↑N : Matrix (Fin 2) (Fin 2) ℂ)‖≤K/ρ^(1/4:ℝ) ∧
      ‖(↑N⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)‖≤K/ρ^(1/4:ℝ) ∧
      ‖(↑F : Matrix (Fin 2) (Fin 2) ℂ)‖≤Real.exp (G/2) ∧
      ‖(↑F⁻¹ : Matrix (Fin 2) (Fin 2) ℂ)‖≤Real.exp (G/2) ∧
      ‖Complex.exp (weightLog d w)‖≤Real.exp G := by
  intro N F G K
  obtain ⟨hloA,hloB,hhiA,hhiB⟩ := actualD7Circle_tip_distances hσ hρ hρb hbW hw
  have hb : 0<b := hρ.trans_le hρb
  have hW : 0<W := hb.trans_le hbW
  have ht : cartPoint a (σ*b)∈curvedCut b χ := by
    change (cartPoint a (σ*b)).im∈Icc (-b) b ∧
      (cartPoint a (σ*b)).re=χ (cartPoint a (σ*b)).im
    rw [cartPoint_im,cartPoint_re]
    rcases hσ with h|h
    · rw [h,one_mul,HS.graph.right_end]
      exact ⟨⟨by linarith only [hb],le_rfl⟩,rfl⟩
    · rw [h,neg_one_mul,HS.graph.left_end]
      exact ⟨⟨le_rfl,by linarith only [hb]⟩,rfl⟩
  have hTube : w∈physicalCutTube (curvedCut b χ) (M*ρ) := by
    change infDist w (curvedCut b χ)<M*ρ
    have H := infDist_le_dist_of_mem ht (x:=w)
    rw [dist_eq_norm,hw] at H
    exact H.trans_lt (by simpa only [one_mul] using mul_lt_mul_of_pos_right hM hρ)
  obtain ⟨hI,hIi⟩ := szegoInfinity_norm_and_inv_norm_le_of_local_data HS
  obtain ⟨hD,hDi⟩ := szegoFunction_norm_and_inv_norm_le_in_tube HT HS hL hTube hoff
  obtain ⟨hγ,hγi⟩ := curvedGamma_and_inv_le_of_tip_distances (by norm_num : (0:ℝ)<1)
    (by positivity : 0<3*W) hρ (by simpa only [one_mul] using hloA)
    (by simpa only [one_mul] using hloB) hhiA hhiB
  have hnorm := outerModel_norms_le hI hIi hD hDi hγ hγi
  have hRpow : Real.sqrt (Real.sqrt ρ)=ρ^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow (Real.sqrt ρ),Real.sqrt_eq_rpow ρ,←Real.rpow_mul hρ.le]
    norm_num
  have hK :
      2*Real.exp (szegoInfinityExponentCap G L)*
        Real.exp (physicalSzegoExponentCap δ Kmax L)*quarterLensBound 1 (3*W) ρ =
      K/ρ^(1/4:ℝ) := by
    rw [quarterLensBound_eq_ratio (by norm_num : (0:ℝ)<1) (by positivity : 0<3*W),div_one,hRpow]
    simp only [K,mul_div_assoc]
  have hG : ‖weightLog d w‖≤G := HS.value_bound w hTube
  obtain ⟨hF,hFi⟩ := actualD7HalfWeightUnit_norms hG
  refine ⟨?_,?_,?_,hF,hFi,(norm_exp_and_inverse_le hG).1⟩
  · dsimp [K]; positivity
  · exact hnorm.1.trans_eq hK
  · exact hnorm.2.trans_eq hK

end

#print axioms Nuttall.DeficitI.actualD7OuterUnit_value
#print axioms Nuttall.DeficitI.actualD7HalfWeightUnit_value
#print axioms Nuttall.DeficitI.actualD7PhysicalParametrix_value
#print axioms Nuttall.DeficitI.actual_d7_circle_value_caps

end Nuttall.DeficitI
