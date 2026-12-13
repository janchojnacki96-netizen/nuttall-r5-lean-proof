import Nuttall.DeficitIIFirstModeSignedKCoreGauge
import Nuttall.DeficitIIFirstModeOldKLiteralBanks
import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitIActualKBranchFreeGaugeTraces
import Nuttall.DeficitIRegularKCoreAndAiryBankJumps

namespace Nuttall.DeficitII

open Complex Set Filter MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.HomogeneousRow
open Nuttall.DeficitI.CurvedCauchyDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.JumpAlgebra

open scoped Topology Matrix BigOperators

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1800000 in
/-- Signed version of
    actual_K_tendsto_exp_gauge_of_root.

    B42 supplies the complementary-log guard.
    Integer q*lambda removes the principal
    logarithm of the saddle root itself. -/
theorem signed_K_tendsto_exp_gauge_of_root
    {q p : ℕ}
    {a b u h R lam ε : ℝ}
    {root : ℂ → ℂ}
    {w₀ T : ℂ} {S : Set ℂ}
    (ell : ℂ)
    (hu : 0 < u)
    (hh : 0 < h)
    (hw₀ : w₀ ∈ slitPlane)
    (ha : a=u-h)
    (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hT : T^2=(w₀-(a:ℂ))^2+(b:ℂ)^2)
    (hLim : Tendsto root
      (𝓝[S] w₀) (𝓝 T)) :

    let G := fun w t =>
      localG u h R lam ε w
        (rootSheet a u w t)

    Tendsto
      (fun w => Complex.exp
        ((q:ℂ)*(G w (root w)-ell/2)))
      (𝓝[S] w₀)
      (𝓝 (Complex.exp
        ((q:ℂ)*(G w₀ T-ell/2)))) := by

  intro G

  let v₀ := rootSheet a u w₀ T

  let v : ℂ → ℂ := fun w =>
    rootSheet a u w (root w)

  obtain ⟨hv,hprod,_⟩ :=
    actual_two_rootSheet_products
      hu ha hb₂ hT

  have hv' :
      v₀*rootSheet a u w₀ (-T)=
        -(h:ℂ)/(u:ℂ) := hv

  have hp' :
      (1-v₀)*(1-rootSheet a u w₀ (-T))=
        w₀/(u:ℂ) := hprod

  -- This is the only substantive change
  -- to the old ordinary-limit argument.

  have hvSlit : 1-v₀ ∈ slitPlane :=
    (signed_K_complementary_logs
      hu hh hw₀ hv' hp').1

  have hn : -(h:ℂ)/(u:ℂ) ≠ 0 :=
    div_ne_zero
      (neg_ne_zero.mpr
        (Complex.ofReal_ne_zero.mpr hh.ne'))
      (Complex.ofReal_ne_zero.mpr hu.ne')

  have hv₀ : v₀ ≠ 0 := by
    intro e
    exact hn (by rw [←hv',e,zero_mul])

  have hwLim :
      Tendsto (fun w : ℂ => w)
        (𝓝[S] w₀) (𝓝 w₀) :=
    tendsto_id.mono_left nhdsWithin_le_nhds

  have hvLim :
      Tendsto v (𝓝[S] w₀) (𝓝 v₀) := by
    unfold v v₀ rootSheet
    exact
      ((tendsto_const_nhds.sub hwLim).add
        hLim).div_const _

  have hL :
      Tendsto
        (fun w => Complex.log (1-v w))
        (𝓝[S] w₀)
        (𝓝 (Complex.log (1-v₀))) :=
    (analyticAt_clog hvSlit).continuousAt.tendsto.comp
      (tendsto_const_nhds.sub hvLim)

  -- Remove log(v) from exp(qG).
  -- No slit guard on v itself is needed.

  let A (w z l : ℂ) :=
    (((2/R-ε)*u:ℝ):ℂ)*z+
      (2-(ε:ℂ)*w)*l+
      (lam*Real.log h:ℝ)-(ε*h:ℝ)

  have hA' :
      Tendsto
        (fun w => A w (v w)
          (Complex.log (1-v w)))
        (𝓝[S] w₀)
        (𝓝 (A w₀ v₀
          (Complex.log (1-v₀)))) := by

    unfold A

    exact
      (((tendsto_const_nhds.mul hvLim).add
        ((tendsto_const_nhds.sub
          (tendsto_const_nhds.mul hwLim)).mul
            hL)).add
        tendsto_const_nhds).sub
          tendsto_const_nhds

  let t' : ℂ → ℂ := fun w =>
    Complex.exp ((q:ℂ)*
      A w (v w) (Complex.log (1-v w))) /
      (v w)^p *
      Complex.exp (-((q:ℂ)*(ell/2)))

  have hLimit :
      Tendsto t' (𝓝[S] w₀)
        (𝓝 (
          Complex.exp ((q:ℂ)*
            A w₀ v₀ (Complex.log (1-v₀))) /
            v₀^p *
            Complex.exp (-((q:ℂ)*(ell/2))))) :=
    (((tendsto_const_nhds.mul hA').cexp).div
      (hvLim.pow p)
      (pow_ne_zero p hv₀)).mul
        tendsto_const_nhds

  have hForm (w z : ℂ) (hz : z ≠ 0) :
      Complex.exp ((q:ℂ)*
        (localG u h R lam ε w z-ell/2)) =
      Complex.exp ((q:ℂ)*
        A w z (Complex.log (1-z)))/z^p *
        Complex.exp (-((q:ℂ)*(ell/2))) := by

    rw [mul_sub,sub_eq_add_neg,Complex.exp_add,
      actual_localG_exp_eq_inv_power hDegree hz]

  have he :
      t' =ᶠ[𝓝[S] w₀]
        (fun w => Complex.exp
          ((q:ℂ)*(G w (root w)-ell/2))) := by

    have hOp : IsOpen {z : ℂ | z ≠ 0} :=
      isOpen_ne_fun continuous_id continuous_const

    filter_upwards [
      hvLim.eventually (hOp.mem_nhds hv₀)]
      with w hw

    exact (hForm w (v w) hw).symm

  rw [←hForm w₀ v₀ hv₀] at hLimit

  exact hLimit.congr' he

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Literal opened first-mode row on regular K.

    B41 supplies the actual Cauchy jump.
    B42 supplies omega*tE*tW=f.
    The signed ordinary gauge limits above
    supply both actual opening shears.

    The weighted core jump is a conclusion.
    Neither the exterior model nor stopped H
    is assumed to have matching banks. -/
theorem firstMode_K_opened_row_ordinary_core_jump
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K : ℝ}
    {χ χ₂ : ℝ → ℝ}
    {U V W : Set ℂ}
    (c : Fin p → ℂ)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U
      (firstModeLogDomain d) W)
    (hu : 0 < u)
    (hh : 0 < h)
    (hd : 0 < d)
    (ha : a=u-h)
    (hb₂ : b^2=4*u*h)
    (hDegree : (q:ℝ)*lam=(p:ℝ))
    (hR :
      2/R=1+ε*(Real.log u+1-
        (9/4-2*Real.log 2)))
    (hDX : ∀ s ∈ Ioo (-b) b,
      HasDerivAt χ (deriv χ s) s)
    (hDC : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hD₂ : ∀ s ∈ Ioo (-b) b,
      HasDerivAt (deriv χ) (χ₂ s) s)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    {y : ℝ}
    (hy : y ∈ Ioo (-b) b) :

    let k := cartPoint (χ y) y

    let ell :=
      upperVerticalGConstant a u h R lam ε

    let S := fun region =>
      firstModeLensRow region
        q p a b u h R lam d ε χ c ell

    ∃ Sp Sm : Row2,

      Tendsto (S (some true))
        (𝓝[betweenCuts a b χ] k) (𝓝 Sp) ∧

      Tendsto (S (some false))
        (𝓝[rightPatch a b χ] k) (𝓝 Sm) ∧

      Sp=Sm ᵥ* core (firstModePrefactor d k) := by

  classical
  intro k ell S

  let west := 𝓝[betweenCuts a b χ] k
  let east := 𝓝[rightPatch a b χ] k

  let P := kernelPolynomial c
  let Y₂ := firstModeY₂ q p a b d ε χ c
  let ω := firstModeWeight q d ε
  let f := firstModePrefactor d

  let T₀ := stripRoot a b k

  let G := fun w T =>
    localG u h R lam ε w
      (rootSheet a u w T)

  let g := fun w T =>
    Complex.exp ((q:ℂ)*(G w T-ell/2))

  let t := fun w => g w (curvedRoot a b χ w)

  let tOpp := fun w =>
    g w (-curvedRoot a b χ w)

  let tp := g k (-T₀)
  let tm := g k T₀

  let φ := fun w =>
    phaseWithRoot a u h R lam ε w
      (curvedRoot a b χ w)

  let β := fun w =>
    (f w)⁻¹*Complex.exp (-((q:ℂ)*φ w))

  -- The actual cut point lies in the
  -- genuine first-mode logarithmic domain.

  have hkK : k ∈ curvedCut b χ := by
    change k.im ∈ Icc (-b) b ∧ k.re=χ k.im
    rw [show k.im=y from cartPoint_im _ _,
        show k.re=χ y from cartPoint_re _ _]
    exact ⟨Ioo_subset_Icc_self hy,rfl⟩

  have hkDom : k ∈ firstModeLogDomain d :=
    HS.tube_subset (HS.cut_subset hkK)

  have hkSlit : k ∈ slitPlane := hkDom.1

  have hf₀ : f k ≠ 0 := by
    change firstModePrefactor d k ≠ 0
    rw [←exp_firstModeLog hkDom]
    exact Complex.exp_ne_zero _

  -- B41: exact literal Y2 jump.

  obtain ⟨Y₂plus,hYP,hYM⟩ :=
    firstModeY₂_regular_K_ordinary_banks
      (q:=q) (ε:=ε) c hd hy
      HS.graph.graph_cont
      ⟨HS.graph.left_end,HS.graph.right_end⟩
      hDX hDC hD₂ hI hkSlit

  let Y₂minus := Y₂plus-P.eval k*ω k

  have hRight : a<χ y :=
    (HS.graph.graph_value y hy).1

  have hkIm : k.im ∈ Ioo (-b) b := by
    simpa only [k,cartPoint_im] using hy

  have hT :
      T₀^2=(k-(a:ℂ))^2+(b:ℂ)^2 :=
    (stripRoot_data (a:=a) hkIm).1

  have hTneg :
      (-T₀)^2=(k-(a:ℂ))^2+(b:ℂ)^2 := by
    rw [neg_sq,hT]

  obtain ⟨hRootW,hRootE⟩ :=
    curvedRoot_strip_traces
      HS.graph.height_pos hy hRight

  -- Four gauge limits: selected and opposite
  -- roots on both original physical banks.

  have hTP : Tendsto t west (𝓝 tp) :=
    signed_K_tendsto_exp_gauge_of_root
      (root:=curvedRoot a b χ)
      ell hu hh hkSlit
      ha hb₂ hDegree hTneg hRootW

  have hTM : Tendsto t east (𝓝 tm) :=
    signed_K_tendsto_exp_gauge_of_root
      (root:=curvedRoot a b χ)
      ell hu hh hkSlit
      ha hb₂ hDegree hT hRootE

  have hOppE : Tendsto tOpp east (𝓝 tp) :=
    signed_K_tendsto_exp_gauge_of_root
      (root:=fun w => -curvedRoot a b χ w)
      ell hu hh hkSlit
      ha hb₂ hDegree hTneg hRootE.neg

  have hOppW : Tendsto tOpp west (𝓝 tm) :=
    signed_K_tendsto_exp_gauge_of_root
      (root:=fun w => -curvedRoot a b χ w)
      ell hu hh hkSlit
      ha hb₂ hDegree hT
      (by simpa only [neg_neg] using hRootW.neg)

  have htp : tp ≠ 0 := Complex.exp_ne_zero _
  have htm : tm ≠ 0 := Complex.exp_ne_zero _

  -- Analytic first-mode prefactor at this point.
  -- No old right-half-plane condition.

  obtain ⟨hr,hg⟩ :=
    firstMode_factors_analyticAt hd hkSlit

  have hfA : AnalyticAt ℂ f k := by
    unfold f firstModePrefactor
    exact
      (((analyticAt_id :
        AnalyticAt ℂ (fun w : ℂ => w) k).cpow
          analyticAt_const hkSlit).mul hr).mul hg

  have hfInv :
      ContinuousAt (fun w => (f w)⁻¹) k :=
    hfA.continuousAt.inv₀ hf₀

  -- Literal opening coefficient is the ratio
  -- of opposite and selected gauges.

  have hBeta :
      β=fun w => (f w)⁻¹*(tOpp w/t w) := by

    funext w

    unfold β tOpp t g G φ phaseWithRoot

    congr 1

    rw [←Complex.exp_sub]

    congr 1

    ring

  have hBP :
      Tendsto β west (𝓝 ((f k)⁻¹*(tm/tp))) := by

    rw [hBeta]

    exact
      (hfInv.tendsto.mono_left
        nhdsWithin_le_nhds).mul
          (hOppW.div hTP htp)

  have hBM :
      Tendsto β east (𝓝 ((f k)⁻¹*(tp/tm))) := by

    rw [hBeta]

    exact
      (hfInv.tendsto.mono_left
        nhdsWithin_le_nhds).mul
          (hOppE.div hTM htm)

  -- B42: exact scalar core coefficient.
  -- Same point, same weight, same ell.

  have hCore : ω k*tm*tp=f k :=
    firstMode_two_sheet_core_coefficient_signed
      (q:=q) (p:=p) (d:=d)
      hu hh ha hb₂ hkSlit
      hT hDegree hR

  let ep := -((f k)⁻¹*(tm/tp))
  let em := (f k)⁻¹*(tp/tm)

  let Yp : Row2 := ![P.eval k,Y₂plus]
  let Ym : Row2 := ![P.eval k,Y₂minus]

  let Sp : Row2 :=
    ![P.eval k*tp⁻¹+(Y₂plus*tp)*ep,
      Y₂plus*tp]

  let Sm : Row2 :=
    ![P.eval k*tm⁻¹+(Y₂minus*tm)*em,
      Y₂minus*tm]

  -- Actual upward Y jump:
  -- WEST = EAST * upper(omega).

  have hYk : Yp=Ym ᵥ* upper (ω k) := by
    ext j
    fin_cases j <;>
      simp [Yp,Ym,Y₂minus,upper,
        Matrix.vecMul,dotProduct,
        Fin.sum_univ_two] <;> ring

  -- Identify the scalar normalization with
  -- the existing literal firstModeLensRow.

  have hOuterE (w : ℂ) :
      physicalMellinOuterExponential
        a b u h R lam ε (q:ℝ) χ ell w=t w := by

    unfold physicalMellinOuterExponential
      t g G rootSheet

    simp only [Complex.ofReal_natCast]

  have hRow (region : Option Bool) (w : ℂ) :
      S region w =
        (![P.eval w*(t w)⁻¹+
          (Y₂ w*t w)*
            physicalSLensCoefficient
              region q (f w) (φ w),
          Y₂ w*t w] : Row2) := by

    simp only [S,firstModeLensRow,
      firstModeNormalizedRow,hOuterE,
      div_eq_mul_inv,P,Y₂,f,φ]

  have hS
      {l : Filter ℂ} {T Z E₁ : ℂ}
      {region : Option Bool}
      (hy1 : Tendsto (fun w => P.eval w)
        l (𝓝 (P.eval k)))
      (hy2 : Tendsto Y₂ l (𝓝 Z))
      (ht : Tendsto t l (𝓝 T))
      (ht₀ : T ≠ 0)
      (he : Tendsto
        (fun w =>
          physicalSLensCoefficient
            region q (f w) (φ w))
        l (𝓝 E₁)) :
      Tendsto (S region) l
        (𝓝 (![P.eval k*T⁻¹+(Z*T)*E₁,Z*T] :
          Row2)) := by

    rw [show S region = _ from funext (hRow region)]

    apply tendsto_pi_nhds.mpr

    intro j
    fin_cases j

    · exact
        (hy1.mul (ht.inv₀ ht₀)).add
          ((hy2.mul ht).mul he)

    · exact hy2.mul ht

  have hSP :
      Tendsto (S (some true)) west (𝓝 Sp) :=
    hS
      (P.continuous.continuousAt.continuousWithinAt.tendsto)
      hYP hTP htp
      (by simpa only [
        physicalSLensCoefficient,ep,β]
          using hBP.neg)

  have hSM :
      Tendsto (S (some false)) east (𝓝 Sm) :=
    hS
      (P.continuous.continuousAt.continuousWithinAt.tendsto)
      hYM hTM htm hBM

  -- Exact row algebra already checked
  -- in Deficit I.

  have hEntries (x z t₀ e : ℂ) :
      (![x*t₀⁻¹+(z*t₀)*e,z*t₀] : Row2) =
        (![x,z] : Row2) ᵥ*
          JumpAlgebra.gauge t₀ ᵥ*
          lower e := by

    ext j
    fin_cases j <;>
      simp [JumpAlgebra.gauge,lower,
        Matrix.vecMul,dotProduct,Fin.sum_univ_two]

  have hSJ : Sp=Sm ᵥ* core (f k) := by

    have hj :=
      regular_K_S_two_banks_core_jump
        (fm:=f k)
        hYk htm htp hCore hf₀

    rw [show Sp=Yp ᵥ*
          JumpAlgebra.gauge tp ᵥ* lower ep
          from hEntries _ _ _ _,
        show Sm=Ym ᵥ*
          JumpAlgebra.gauge tm ᵥ* lower em
          from hEntries _ _ _ _]

    simpa only [ep,em,div_eq_mul_inv,
      mul_comm tp tm⁻¹] using hj

  exact ⟨Sp,Sm,hSP,hSM,hSJ⟩

end
end Nuttall.DeficitII
