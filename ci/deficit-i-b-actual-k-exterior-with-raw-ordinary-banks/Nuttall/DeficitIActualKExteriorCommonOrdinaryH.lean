import Nuttall.DeficitIActualKOrdinaryLiteralY2
import Nuttall.DeficitIActualKOrdinaryLipShearLimits
import Nuttall.DeficitIActualKOuterModelOrdinaryBanks
import Nuttall.DeficitIRegularKExteriorHBankCancellation
import Nuttall.DeficitIMellinActualLensRowIdentity
import Nuttall.DeficitIMellinActualExteriorRow
import Nuttall.DeficitIRegularKCoreAndAiryBankJumps

namespace Nuttall.DeficitI
open Complex Set Filter HomogeneousRow TruncatedDeformation CurvedRoot CurvedQuarterRoot
open PhysicalPhaseAdapter LowerEndpointGraph VerticalRoot OuterLog OuterModel
open SzegoRegularizedTrace SzegoLocalTubeBound SzegoInfinity JumpAlgebra
open scoped Topology Matrix
noncomputable section

private theorem k_tendsto_vecMul
    {l : Filter ℂ} {Y : ℂ→Row2} {M : ℂ→Mat2} {Y₀ : Row2} {M₀ : Mat2}
    (hY : Tendsto Y l (𝓝 Y₀)) (hM : Tendsto M l (𝓝 M₀)) :
    Tendsto (fun w => Y w ᵥ* M w) l (𝓝 (Y₀ ᵥ* M₀)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  exact (((tendsto_pi_nhds.mp hY) 0).mul
    ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hM) 0)) j)).add
    (((tendsto_pi_nhds.mp hY) 1).mul
    ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hM) 1)) j))

private theorem k_opened_row_entries (x y t β : ℂ) :
    (![x*t⁻¹+(y*t)*β,y*t] : Row2) =
      (![x,y] : Row2) ᵥ* JumpAlgebra.gauge t ᵥ* lower β := by
  ext j
  fin_cases j <;>
    simp [JumpAlgebra.gauge,lower,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

/-- The same actual regular K banks, with their raw opened S limits
and exact weighted jump exported as well. These are the two S banks
to use in a disk, before dividing by P instead of N. -/
theorem actual_K_exterior_and_raw_ordinary_banks
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ))
    (c : Fin p→ℂ) {a b u h R lam dTube Xr L η B Gcap : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (hu : 0<u) (hh : 0<h) (hb : 0<b)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hRight : ∀ s∈Ioo (-b) b, a<χ s)
    {y : ℝ} (hy : y∈Ioo (-b) b) (Y₂plus : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let k := cartPoint (χ y) y
    let Y := physicalHomogeneousY c a b χ q τ d
    let ω := scaledMellinWeight q τ d
    let Y₂minus := Y₂plus-(kernelPolynomial c).eval k*ω k
    let Hp := fun w => physicalMellinLensRow (some true) q p a b u h R lam d ε χ c ell w
      ᵥ* physicalMellinOuterModelInv a b d χ w
    let Hm := fun w => physicalMellinLensRow (some false) q p a b u h R lam d ε χ c ell w
      ᵥ* physicalMellinOuterModelInv a b d χ w
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Tendsto (fun w=>Y w 1) (𝓝[betweenCuts a b χ] k) (𝓝 Y₂plus) →
    Tendsto (fun w=>Y w 1) (𝓝[rightPatch a b χ] k) (𝓝 Y₂minus) →
    (∃ H₀ : Row2, Tendsto Hp (𝓝[betweenCuts a b χ] k) (𝓝 H₀) ∧
      Tendsto Hm (𝓝[rightPatch a b χ] k) (𝓝 H₀)) ∧
    (∃ Sp Sm : Row2,
      Tendsto (physicalMellinLensRow (some true) q p a b u h R lam d ε χ c ell)
        (𝓝[betweenCuts a b χ] k) (𝓝 Sp) ∧
      Tendsto (physicalMellinLensRow (some false) q p a b u h R lam d ε χ c ell)
        (𝓝[rightPatch a b χ] k) (𝓝 Sm) ∧
      Sp = Sm ᵥ* core (Complex.exp (weightLog d k))) := by
  intro ε d ell k Y ω Y₂minus Hp Hm hdEq hClearA hR hYP hYM
  have HS' : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog d) U V W := hdEq ▸ HS
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hd : 0<d := mul_pos (mul_pos (by norm_num) hqR) (inv_pos.mpr (mellinW_spec hq hX).1)
  have hClear : 128≤d*χ y :=
    hClearA.trans (mul_le_mul_of_nonneg_left (hRight y hy).le hd.le)
  have hPos : 0<χ y := by
    by_contra! H
    nlinarith only [hClear,mul_nonpos_of_nonneg_of_nonpos hd.le H]
  let T₀ := BranchCompatibility.stripRoot a b k
  let G := fun w T => localG u h R lam ε w (rootSheet a u w T)
  let t := fun w => Complex.exp ((q:ℂ)*(G w (curvedRoot a b χ w)-ell/2))
  let tp := Complex.exp ((q:ℂ)*(G k (-T₀)-ell/2))
  let tm := Complex.exp ((q:ℂ)*(G k T₀-ell/2))
  let f := fun w => Complex.exp (weightLog d w)
  let φ := fun w => phaseWithRoot a u h R lam ε w (curvedRoot a b χ w)
  let β := fun w => (f w)⁻¹*Complex.exp (-((q:ℂ)*φ w))
  let ep := -((f k)⁻¹*(tm/tp))
  let em := (f k)⁻¹*(tp/tm)
  have htp : tp≠0 := Complex.exp_ne_zero _
  have htm : tm≠0 := Complex.exp_ne_zero _
  obtain ⟨hTP,hTM⟩ := actual_K_branch_free_gauge_traces ell hu hh hb ha hb₂ hDegree hy
    (hRight y hy) hPos
  obtain ⟨hBP,hBM⟩ := actual_K_ordinary_lip_shear_bank_limits ell hu hh hb hd ha hb₂ hDegree hy
    (hRight y hy) hClear
  let P := kernelPolynomial c
  let Yp : Row2 := ![P.eval k,Y₂plus]
  let Ym : Row2 := ![P.eval k,Y₂minus]
  have hYk : Yp=Ym ᵥ* upper (ω k) := by
    ext j
    fin_cases j <;> simp [Yp,Ym,Y₂minus,upper,P,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> ring
  have hk : k.im∈Ioo (-b) b := by simpa [k,cartPoint_im] using hy
  have hkC : 128≤d*k.re := by simpa [k,cartPoint_re] using hClear
  have hSquare : T₀^2=(k-(a:ℂ))^2+(b:ℂ)^2 := (BranchCompatibility.stripRoot_data (a:=a) hk).1
  have hW : ω k*(tm*tp)=f k := by
    have hExact := actual_K_scaledMellin_core_coefficient hq τ hX hu hh ha hb₂ hSquare hDegree hR hkC
    have he : tm*tp=Complex.exp ((q:ℂ)*(G k T₀+G k (-T₀)-ell)) := by
      dsimp only [tm,tp]
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [he]
    exact hExact
  let Dinf := szegoInfinity a b χ (deriv χ) (weightLog d)
  let gm := principalQuarter (cutRatio a b k)
  let gp := I*gm
  let Hlog := szegoH a b χ (deriv χ) (weightLog d) k
  let Dp := Complex.exp (weightLog d k/2+(-T₀)*Hlog)
  let Dm := Complex.exp (weightLog d k/2+T₀*Hlog)
  let Npi := outerModelInv Dinf gp Dp
  let Nmi := outerModelInv Dinf gm Dm
  have hN := actual_K_outer_model_ordinary_banks HS' hy (hRight y hy)
  have hNP : Tendsto (physicalMellinOuterModelInv a b d χ)
      (𝓝[betweenCuts a b χ] k) (𝓝 Npi) := hN.2.2.1
  have hNM : Tendsto (physicalMellinOuterModelInv a b d χ)
      (𝓝[rightPatch a b χ] k) (𝓝 Nmi) := hN.2.2.2.1
  obtain ⟨hgm,hgp,_,_⟩ := curvedGamma_traces hb hy (hRight y hy)
  obtain ⟨_,_,hDD⟩ := actual_localTube_szego_K_bank_traces HS' hy
  let Sp : Row2 := ![P.eval k*tp⁻¹+(Y₂plus*tp)*ep,Y₂plus*tp]
  let Sm : Row2 := ![P.eval k*tm⁻¹+(Y₂minus*tm)*em,Y₂minus*tm]
  have hEqual : Sp ᵥ* Npi=Sm ᵥ* Nmi := by
    have H := regular_K_exterior_H_two_banks_equal
      (dinf:=Dinf) (gm:=gm) (gp:=gp) (dm:=Dm) (dp:=Dp) (fm:=f k) hYk htm htp
      (by simpa only [mul_assoc] using hW) (Complex.exp_ne_zero _)
      (szegoInfinity_ne_zero a b χ (deriv χ) (weightLog d)) hgm hgp
      (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) ((mul_comm Dm Dp).trans hDD)
    rw [show Sp=Yp ᵥ* JumpAlgebra.gauge tp ᵥ* lower ep from k_opened_row_entries _ _ _ _,
      show Sm=Ym ᵥ* JumpAlgebra.gauge tm ᵥ* lower em from k_opened_row_entries _ _ _ _]
    simpa only [ep,em,Npi,Nmi,div_eq_mul_inv,mul_comm tp tm⁻¹] using H
  have hRow (region : Option Bool) (w : ℂ) :
      physicalMellinLensRow region q p a b u h R lam d ε χ c ell w =
      (![P.eval w*(t w)⁻¹+(Y w 1*t w)*physicalSLensCoefficient region q (f w) (φ w),
         Y w 1*t w] : Row2) := by
    have H := actualMellin_lensRow_eq_rawYUSRow (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c
      (fun s hs => (hRight s hs).le) hClearA region ell w
    rw [H]
    obtain ⟨h0,h1⟩ := physicalYUSRow_entries region q ell
      (G w (curvedRoot a b χ w)) (f w) (φ w) (Y w 0) (Y w 1)
    ext j
    fin_cases j
    · change physicalYUSRow region q ell (G w (curvedRoot a b χ w)) (f w) (φ w)
        (Y w 0) (Y w 1) 0 =
          P.eval w*(t w)⁻¹+(Y w 1*t w)*physicalSLensCoefficient region q (f w) (φ w)
      simpa only [physicalHomogeneousY_first,Complex.exp_neg,t,P,Y] using h0
    · exact h1
  have hS {l : Filter ℂ} {T Z E₁ : ℂ} {region : Option Bool}
      (hy1 : Tendsto (fun w => P.eval w) l (𝓝 (P.eval k)))
      (hy2 : Tendsto (fun w => Y w 1) l (𝓝 Z))
      (hg : Tendsto t l (𝓝 T)) (hg0 : T≠0)
      (he : Tendsto (fun w => physicalSLensCoefficient region q (f w) (φ w)) l (𝓝 E₁)) :
      Tendsto (fun w => physicalMellinLensRow region q p a b u h R lam d ε χ c ell w) l
        (𝓝 (![P.eval k*T⁻¹+(Z*T)*E₁,Z*T] : Row2)) := by
    simp only [hRow]
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases j
    · exact (hy1.mul (hg.inv₀ hg0)).add ((hy2.mul hg).mul he)
    · exact hy2.mul hg
  have hSP : Tendsto (fun w => physicalMellinLensRow (some true) q p a b u h R lam d ε χ c ell w)
      (𝓝[betweenCuts a b χ] k) (𝓝 Sp) :=
    hS (P.continuous.continuousAt.continuousWithinAt.tendsto) hYP hTP htp
      (by simpa only [physicalSLensCoefficient,ep,β,f,φ] using hBP.neg)
  have hSM : Tendsto (fun w => physicalMellinLensRow (some false) q p a b u h R lam d ε χ c ell w)
      (𝓝[rightPatch a b χ] k) (𝓝 Sm) :=
    hS (P.continuous.continuousAt.continuousWithinAt.tendsto) hYM hTM htm hBM
  have hRaw : Sp = Sm ᵥ* core (f k) := by
    have H := regular_K_S_two_banks_core_jump (fm:=f k) hYk htm htp
      (by simpa only [mul_assoc] using hW) (Complex.exp_ne_zero _)
    rw [show Sp=Yp ᵥ* JumpAlgebra.gauge tp ᵥ* lower ep from k_opened_row_entries _ _ _ _,
      show Sm=Ym ᵥ* JumpAlgebra.gauge tm ᵥ* lower em from k_opened_row_entries _ _ _ _]
    simpa only [ep,em,div_eq_mul_inv,mul_comm tp tm⁻¹] using H
  exact ⟨⟨Sp ᵥ* Npi,k_tendsto_vecMul hSP hNP,
    by rw [hEqual]; exact k_tendsto_vecMul hSM hNM⟩, ⟨Sp,Sm,hSP,hSM,hRaw⟩⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_K_exterior_common_ordinary_H

/-- The exterior-only projection, unchanged for all existing clients. -/
theorem actual_K_exterior_common_ordinary_H
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ))
    (c : Fin p→ℂ) {a b u h R lam dTube Xr L η B Gcap : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData a b Xr L η B Gcap χ (deriv χ) (weightLog dTube) U V W)
    (hu : 0<u) (hh : 0<h) (hb : 0<b)
    (ha : a=u-h) (hb₂ : b^2=4*u*h) (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hRight : ∀ s∈Ioo (-b) b, a<χ s)
    {y : ℝ} (hy : y∈Ioo (-b) b) (Y₂plus : ℂ) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let ell := upperVerticalGConstant a u h R lam ε
    let k := cartPoint (χ y) y
    let Y := physicalHomogeneousY c a b χ q τ d
    let ω := scaledMellinWeight q τ d
    let Y₂minus := Y₂plus-(kernelPolynomial c).eval k*ω k
    let Hp := fun w => physicalMellinLensRow (some true) q p a b u h R lam d ε χ c ell w
      ᵥ* physicalMellinOuterModelInv a b d χ w
    let Hm := fun w => physicalMellinLensRow (some false) q p a b u h R lam d ε χ c ell w
      ᵥ* physicalMellinOuterModelInv a b d χ w
    dTube=d → 128≤d*a → 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2)) →
    Tendsto (fun w=>Y w 1) (𝓝[betweenCuts a b χ] k) (𝓝 Y₂plus) →
    Tendsto (fun w=>Y w 1) (𝓝[rightPatch a b χ] k) (𝓝 Y₂minus) →
    ∃ H₀ : Row2, Tendsto Hp (𝓝[betweenCuts a b χ] k) (𝓝 H₀) ∧
      Tendsto Hm (𝓝[rightPatch a b χ] k) (𝓝 H₀) := by
  intro ε d ell k Y ω Y₂minus Hp Hm hdEq hClearA hR hYP hYM
  exact (actual_K_exterior_and_raw_ordinary_banks (h:=h) (R:=R) (lam:=lam) hq τ hX c HS
    hu hh hb ha hb₂ hDegree hRight hy Y₂plus hdEq hClearA hR hYP hYM).1


#print axioms Nuttall.DeficitI.actual_K_exterior_and_raw_ordinary_banks
