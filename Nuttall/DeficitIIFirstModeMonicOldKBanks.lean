import Nuttall.DeficitIIFirstModeStoppedMatrixInfinity
import Nuttall.DeficitIIFirstModeSignedKBankGauges
import Nuttall.DeficitIIFirstModeOldKOuterCancellation
import Nuttall.DeficitIMellinActualLevelParity
import Mathlib.Tactic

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

set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

/-- B42 at the calibrated level.

    The physical integer p is independent
    of every polynomial coefficient count.
    The two half-period factors cancel. -/
theorem c88_calibrated_two_sheet_core
    {q p : ℕ}
    {a b u h R lam d e : ℝ}
    {w T : ℂ}

    (hu : 0<u) (hh : 0<h)
    (ha : a=u-h)
    (hb₂ : b^2=4*u*h)

    (hw : w∈slitPlane)
    (hT : T^2=(w-(a:ℂ))^2+(b:ℂ)^2)

    (hRank : (q:ℝ)*lam=(p:ℝ))

    (hR : 2/R=1+e*(Real.log u+1-
      (9/4-2*Real.log 2))) :

    let ell :=
      calibratedMellinLevel a u h R lam e

    let g (t : ℂ) :=
      Complex.exp ((q:ℂ)*(
        localG u h R lam e w
          (rootSheet a u w t)-ell/2))

    firstModeWeight q d e w*g T*g (-T) =
      firstModePrefactor d w := by

  intro ell g

  let ellU :=
    upperVerticalGConstant a u h R lam e

  let gU (t : ℂ) :=
    Complex.exp ((q:ℂ)*(
      localG u h R lam e w
        (rootSheet a u w t)-ellU/2))

  have hCore :
      firstModeWeight q d e w*gU T*gU (-T) =
        firstModePrefactor d w :=
    firstMode_two_sheet_core_coefficient_signed
      (q:=q) (p:=p) (d:=d)
      hu hh ha hb₂ hw hT hRank hR

  have hRankC :
      (q:ℂ)*(lam:ℂ)=(p:ℂ) := by
    exact_mod_cast hRank

  have hLevel :
      ellU-ell=2*(lam:ℂ)*(Real.pi:ℂ)*I :=
    upperVerticalGConstant_sub_calibratedMellinLevel
      hu hh

  have hArg :
      (q:ℂ)*(ellU-ell) =
        (p:ℂ)*(2*(Real.pi:ℂ)*I) := by

    rw [hLevel]

    linear_combination
      (2*(Real.pi:ℂ)*I)*hRankC

  have hExp :
      Complex.exp ((q:ℂ)*(ellU-ell))=1 := by

    rw [hArg,Complex.exp_nat_mul]

    have hOne :
        Complex.exp (2*(Real.pi:ℂ)*I)=1 := by

      rw [show 2*(Real.pi:ℂ)*I =
        (Real.pi:ℂ)*I+(Real.pi:ℂ)*I by ring,
        Complex.exp_add,
        Complex.exp_pi_mul_I]

      norm_num

    rw [hOne,one_pow]

  have hPair :
      g T*g (-T) =
        (gU T*gU (-T))*
          Complex.exp ((q:ℂ)*(ellU-ell)) := by

    dsimp only [g,gU]

    simp only [←Complex.exp_add]

    congr 1
    ring

  calc
    _ = firstModeWeight q d e w*
          (g T*g (-T)) :=
      mul_assoc _ _ _

    _ = firstModeWeight q d e w*
          (gU T*gU (-T)) := by
      rw [hPair,hExp,mul_one]

    _ = _ := by
      rw [←mul_assoc]
      exact hCore

/-- The missing B43 producer with separate
    physical rank p and coefficient count m.

    Both limits are actual opened-row limits
    at the original regular physical K point. -/
theorem c88_opened_K_calibrated_banks
    {q p m : ℕ}
    {a b u h R lam d e Xr L η B K : ℝ}
    {χ χ₂ : ℝ → ℝ}
    {U V W : Set ℂ}

    (c : Fin m → ℂ)

    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U
      (firstModeLogDomain d) W)

    (hu : 0<u) (hh : 0<h) (hd : 0<d)
    (ha : a=u-h)
    (hb₂ : b^2=4*u*h)

    (hRank : (q:ℝ)*lam=(p:ℝ))

    (hR : 2/R=1+e*(Real.log u+1-
      (9/4-2*Real.log 2)))

    (hDX : ∀ s∈Ioo (-b) b,
      HasDerivAt χ (deriv χ s) s)

    (hDC : ContinuousOn
      (deriv χ) (Ioo (-b) b))

    (hD₂ : ∀ s∈Ioo (-b) b,
      HasDerivAt (deriv χ) (χ₂ s) s)

    (hI : Integrable
      (firstModeSourceDensity
        q m a b d e χ c))

    {y : ℝ} (hy : y∈Ioo (-b) b) :

    let k := cartPoint (χ y) y

    let ell :=
      calibratedMellinLevel a u h R lam e

    let S := fun region =>
      firstModeLensRow region
        q m a b u h R lam d e χ c ell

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
  let Y₂ := firstModeY₂ q m a b d e χ c
  let ω := firstModeWeight q d e
  let f := firstModePrefactor d

  let T₀ := stripRoot a b k

  let g (w T : ℂ) :=
    Complex.exp ((q:ℂ)*(
      localG u h R lam e w
        (rootSheet a u w T)-ell/2))

  let t (w : ℂ) := g w (curvedRoot a b χ w)
  let tOpp (w : ℂ) :=
    g w (-curvedRoot a b χ w)

  let tp := g k (-T₀)
  let tm := g k T₀

  let φ (w : ℂ) :=
    phaseWithRoot a u h R lam e w
      (curvedRoot a b χ w)

  let β (w : ℂ) :=
    (f w)⁻¹*Complex.exp (-((q:ℂ)*φ w))

  have hkK : k∈curvedCut b χ := by

    change k.im∈Icc (-b) b ∧ k.re=χ k.im

    simp only [k,cartPoint_re,cartPoint_im]

    exact ⟨Ioo_subset_Icc_self hy,True.intro⟩

  have hkDom : k∈firstModeLogDomain d :=
    HS.tube_subset (HS.cut_subset hkK)

  have hkSlit : k∈slitPlane := hkDom.1

  have hf₀ : f k≠0 := by
    change firstModePrefactor d k≠0
    rw [←exp_firstModeLog hkDom]
    exact Complex.exp_ne_zero _

  -- B41: actual Cauchy limits for Fin m,
  -- with no rank-dependent moment condition.
  obtain ⟨Yp,hYP,hYM⟩ :=
    firstModeY₂_regular_K_ordinary_banks
      (q:=q) (p:=m) (ε:=e)
      c hd hy HS.graph.graph_cont
      ⟨HS.graph.left_end,HS.graph.right_end⟩
      hDX hDC hD₂ hI hkSlit

  let Ym := Yp-P.eval k*ω k

  have hkIm : k.im∈Ioo (-b) b := by
    simpa only [k,cartPoint_im] using hy

  have hT :
      T₀^2=(k-(a:ℂ))^2+(b:ℂ)^2 :=
    (stripRoot_data (a:=a) hkIm).1

  have hTneg :
      (-T₀)^2=(k-(a:ℂ))^2+(b:ℂ)^2 := by
    rw [neg_sq,hT]

  obtain ⟨hRootW,hRootE⟩ :=
    curvedRoot_strip_traces
      HS.graph.height_pos hy
      (HS.graph.graph_value y hy).1

  -- Existing signed B42 gauge limits,
  -- using PHYSICAL rank p, not m.
  have hTP : Tendsto t west (𝓝 tp) :=
    signed_K_tendsto_exp_gauge_of_root
      (q:=q) (p:=p) (R:=R) (ε:=e)
      (root:=curvedRoot a b χ)
      ell hu hh hkSlit
      ha hb₂ hRank hTneg hRootW

  have hTM : Tendsto t east (𝓝 tm) :=
    signed_K_tendsto_exp_gauge_of_root
      (q:=q) (p:=p) (R:=R) (ε:=e)
      (root:=curvedRoot a b χ)
      ell hu hh hkSlit
      ha hb₂ hRank hT hRootE

  have hOppE : Tendsto tOpp east (𝓝 tp) :=
    signed_K_tendsto_exp_gauge_of_root
      (q:=q) (p:=p) (R:=R) (ε:=e)
      (root:=fun w => -curvedRoot a b χ w)
      ell hu hh hkSlit
      ha hb₂ hRank hTneg hRootE.neg

  have hOppW : Tendsto tOpp west (𝓝 tm) :=
    signed_K_tendsto_exp_gauge_of_root
      (q:=q) (p:=p) (R:=R) (ε:=e)
      (root:=fun w => -curvedRoot a b χ w)
      ell hu hh hkSlit
      ha hb₂ hRank hT
      (by simpa only [neg_neg] using hRootW.neg)

  have htp : tp≠0 := Complex.exp_ne_zero _
  have htm : tm≠0 := Complex.exp_ne_zero _

  have hfA : AnalyticAt ℂ f k := by

    obtain ⟨hr,hg⟩ :=
      firstMode_factors_analyticAt hd hkSlit

    unfold f firstModePrefactor

    exact
      (((analyticAt_id :
        AnalyticAt ℂ (fun w : ℂ => w) k).cpow
          analyticAt_const hkSlit).mul hr).mul hg

  have hfInv :
      ContinuousAt (fun w => (f w)⁻¹) k :=
    hfA.continuousAt.inv₀ hf₀

  have hBeta :
      β=fun w => (f w)⁻¹*(tOpp w/t w) := by

    funext w
    unfold β tOpp t g φ phaseWithRoot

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

  -- The new calibrated B42 identity.
  have hCore : ω k*tm*tp=f k :=
    c88_calibrated_two_sheet_core
      (q:=q) (p:=p) (R:=R) (d:=d)
      hu hh ha hb₂ hkSlit hT hRank hR

  let ep := -((f k)⁻¹*(tm/tp))
  let em := (f k)⁻¹*(tp/tm)

  let Sp : Row2 :=
    ![P.eval k*tp⁻¹+(Yp*tp)*ep,Yp*tp]

  let Sm : Row2 :=
    ![P.eval k*tm⁻¹+(Ym*tm)*em,Ym*tm]

  have hOuterE (w : ℂ) :
      physicalMellinOuterExponential
        a b u h R lam e (q:ℝ) χ ell w=t w := by

    unfold physicalMellinOuterExponential
      t g rootSheet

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

  have hLimit
      {l : Filter ℂ} {T Z E₁ : ℂ}
      {region : Option Bool}
      (hl : l≤𝓝 k)
      (hY : Tendsto Y₂ l (𝓝 Z))
      (hT : Tendsto t l (𝓝 T))
      (hT₀ : T≠0)
      (hShear : Tendsto
        (fun w => physicalSLensCoefficient
          region q (f w) (φ w))
        l (𝓝 E₁)) :

      Tendsto (S region) l
        (𝓝 (![P.eval k*T⁻¹+(Z*T)*E₁,
          Z*T] : Row2)) := by

    rw [show S region = _ from funext (hRow region)]

    have hP :=
      P.continuous.continuousAt.tendsto.mono_left hl

    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases j

    · exact
        (hP.mul (hT.inv₀ hT₀)).add
          ((hY.mul hT).mul hShear)

    · exact hY.mul hT

  have hSP : Tendsto (S (some true)) west (𝓝 Sp) :=
    hLimit nhdsWithin_le_nhds hYP hTP htp
      (by simpa only [
        physicalSLensCoefficient,ep,β]
          using hBP.neg)

  have hSM : Tendsto (S (some false)) east (𝓝 Sm) :=
    hLimit nhdsWithin_le_nhds hYM hTM htm hBM

  -- Existing exact weighted core algebra.
  let Vp : Row2 := ![P.eval k,Yp]
  let Vm : Row2 := ![P.eval k,Ym]

  have hYJump : Vp=Vm ᵥ* upper (ω k) := by

    ext j
    fin_cases j <;>
      simp [Vp,Vm,Ym,upper,
        Matrix.vecMul,dotProduct,
        Fin.sum_univ_two] <;> ring

  have hEntries (x z t₀ E₁ : ℂ) :
      (![x*t₀⁻¹+(z*t₀)*E₁,z*t₀] : Row2) =
        (![x,z] : Row2) ᵥ*
          JumpAlgebra.gauge t₀ ᵥ* lower E₁ := by

    ext j
    fin_cases j <;>
      simp [JumpAlgebra.gauge,lower,
        Matrix.vecMul,dotProduct,
        Fin.sum_univ_two]

  have hJump : Sp=Sm ᵥ* core (f k) := by

    have J :=
      regular_K_S_two_banks_core_jump
        (fm:=f k) hYJump htm htp hCore hf₀

    rw [show Sp=Vp ᵥ*
          JumpAlgebra.gauge tp ᵥ* lower ep
          from hEntries _ _ _ _,
        show Sm=Vm ᵥ*
          JumpAlgebra.gauge tm ᵥ* lower em
          from hEntries _ _ _ _]

    simpa only [ep,em,div_eq_mul_inv,
      mul_comm tp tm⁻¹] using J

  exact ⟨Sp,Sm,hSP,hSM,hJump⟩

/-- C88: common banks of the actual C85
    monic matrix on a regular exterior K point.

    hDisk and the two labels are the physical
    geometry receipts from B47.

    No equality of H banks is assumed. -/
theorem c88_monic_exterior_K_common_banks
    (stop : D10ActualStoppedContour)
    (q n : ℕ)
    {e Xr L η B K : ℝ}

    (S : TempoA16Saddle e
      (((n+1:ℕ):ℝ)/(q:ℝ)))

    (χ χ₂ : ℝ → ℝ)
    {U W : Set ℂ}

    (HS : SzegoLocalTubeData
      S.a S.b Xr L η B K χ (deriv χ)
      (firstModeLog (4*(q:ℝ)*e)) U
      (firstModeLogDomain (4*(q:ℝ)*e)) W)

    (hq : 0<q) (he : 0<e)

    (hI : ∀ j : ℕ,
      Integrable (firstModeMonomialDensity
        q j S.a S.b (4*(q:ℝ)*e) e χ))

    (hDX : ∀ s∈Ioo (-S.b) S.b,
      HasDerivAt χ (deriv χ s) s)

    (hDC : ContinuousOn
      (deriv χ) (Ioo (-S.b) S.b))

    (hD₂ : ∀ s∈Ioo (-S.b) S.b,
      HasDerivAt (deriv χ) (χ₂ s) s)

    {y : ℝ} (hy : y∈Ioo (-S.b) S.b) :

    let d := 4*(q:ℝ)*e

    let ℓ := tempoD10Functional
      q d e S.a S.b χ hI

    let k := cartPoint (χ y) y

    let label :=
      d8ActualStoppedOuterLensLabel
        stop.E stop.Q (e^8) stop.F χ

    let west := 𝓝[betweenCuts S.a S.b χ] k
    let east := 𝓝[rightPatch S.a S.b χ] k

    let H := c85StoppedCDMatrix stop q n S χ ℓ

    (∀ tip : Bool,
      (stop.E tip).ρ<
        ‖k-(stop.E tip).chart.tip‖) →

    (∀ᶠ z in west, label z=some true) →

    (∀ᶠ z in east, label z=some false) →

    ∃ M : Mat2,
      Tendsto H west (𝓝 M) ∧
      Tendsto H east (𝓝 M) := by

  classical

  intro d ℓ k label west east H
    hDisk hLW hLE

  let lam := ((n+1:ℕ):ℝ)/(q:ℝ)

  let ell := calibratedMellinLevel
    S.a S.u S.h S.R lam e

  have hqR : 0<(q:ℝ) := by exact_mod_cast hq

  have hd : 0<d := by
    unfold d
    positivity

  have hu : 0<S.u := by
    linarith only [S.u_lower]

  have hRank :
      (q:ℝ)*lam=((n+1:ℕ):ℝ) := by
    unfold lam
    field_simp [hqR.ne'] <;> ring

  have hR :
      2/S.R=1+e*(Real.log S.u+1-
        (9/4-2*Real.log 2)) := by
    simpa [tempoSaddleC] using S.solve

  let Row (i : Fin 2) (w : ℂ) :=
    (firstModeStoppedH
      stop q (n+2)
      S.a S.b S.u S.h S.R
      lam d e (e^8) χ
      (c81CDCoeff ℓ n i) ell w).ofLp

  have hRows (i : Fin 2) :
      ∃ v : Row2,
        Tendsto (Row i) west (𝓝 v) ∧
        Tendsto (Row i) east (𝓝 v) := by

    let c := c81CDCoeff ℓ n i

    have hIc : Integrable
        (firstModeSourceDensity
          q (n+2) S.a S.b d e χ c) := by

      simpa only [pow_zero,one_mul] using
        (c81_literal_source_moment
          q d e S.a S.b χ hI c 0).1

    have hOpened :=
      c88_opened_K_calibrated_banks
        (q:=q) (p:=n+1) (m:=n+2)
        (R:=S.R) (lam:=lam) (e:=e) (V := firstModeLogDomain d)
        c HS hu S.h_pos hd S.a_eq S.b_eq
        hRank hR hDX hDC hD₂ hIc hy

    -- B44: cancel the SAME weighted S and N
    -- jumps, using their actual ordinary limits.
    have hRaw :=
      firstMode_K_outer_raw_common_banks
        (q:=q) (p:=n+2)
        (u:=S.u) (h:=S.h) (R:=S.R)
        (lam:=lam) (ε:=e) (V := firstModeLogDomain d)
        c ell HS hy hOpened

    -- Restore the literal stopped selector.
    exact firstMode_stopped_exterior_K_common_banks_of_labels
      (q:=q) (p:=n+2)
      (u:=S.u) (h:=S.h) (R:=S.R)
      (lam:=lam) (ε:=e) (y:=y)
      stop c ell hDisk hLW hLE hRaw

  choose v hWest hEast using hRows

  let l (i : Fin 2) :=
    cdTempoLeftGauge ((q:ℂ)*ell/2) i i

  let M : Mat2 := fun i j => l i*v i j

  refine ⟨M,?_,?_⟩

  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j

    change Tendsto
      (fun z => l i*Row i z j)
      west (𝓝 (l i*v i j))

    exact (tendsto_const_nhds (x:=l i)).mul
      ((tendsto_pi_nhds.mp (hWest i)) j)

  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j

    change Tendsto
      (fun z => l i*Row i z j)
      east (𝓝 (l i*v i j))

    exact (tendsto_const_nhds (x:=l i)).mul
      ((tendsto_pi_nhds.mp (hEast i)) j)

end
end Nuttall.DeficitII
