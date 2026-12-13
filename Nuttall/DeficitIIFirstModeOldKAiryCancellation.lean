import Nuttall.DeficitIIFirstModeOldKOuterCancellation
import Nuttall.DeficitIIFirstModeAiryCircleValues
import Nuttall.DeficitIActualUpperKNegativeAxisPTwoBanks
import Nuttall.DeficitIActualUpperKOrdinaryWedgeInactive
import Nuttall.DeficitIActualInsideDiskKOrdinarySignedModelBanks
import Nuttall.DeficitIActualKOrdinaryBankReflection

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix ComplexConjugate

noncomputable section

set_option autoImplicit false

/-- Exact LOCAL matrix-bank receipt.
    No stopped-row or representation assumption. -/
abbrev FirstModeKParametrixBanks
    (P : ℂ → Mat)
    (a b d : ℝ)
    (χ : ℝ → ℝ)
    (y : ℝ) : Prop :=
  let k := cartPoint (χ y) y

  ∃ Pp Pm : Mat,

    Tendsto P
      (𝓝[betweenCuts a b χ] k) (𝓝 Pp) ∧

    Tendsto P
      (𝓝[rightPatch a b χ] k) (𝓝 Pm) ∧

    Pp=Pm*core (firstModePrefactor d k) ∧

    Pp.det≠0 ∧ Pm.det≠0

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Literal upper Airy banks at any regular
    old-K point strictly inside the physical disk.

    Actual geometry supplies both angle limits
    and inactivity of the outgoing wedge.

    B44 supplies the literal outer matrix banks. -/
theorem firstMode_upper_inside_K_parametrix_banks
    (G : D10ActualStoppedContour)
    {q ρ a b d Xr L η B K y : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    {Lc F₁ F₂ φ : ℂ → ℂ}
    {dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate
      (cartPoint a b) Lc
      G.Q.R G.Q.S dlo dhi G.Q.K)
    (C : Chart G.Q (cartPoint a b)
      (G.F true) F₁ F₂ D.Z D.Z₁ 1)
    (hq : 0 < q)
    (hd : 0 < d)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U
      (firstModeLogDomain d) W)
    (hy : y ∈ Ioo (-b) b)
    (hρ : 0 < ρ)
    (hdhi : 0 < dhi)
    (hρR : 2*ρ ≤ G.Q.R)
    (hρS : G.Q.U*(2*ρ) ≤ G.Q.S)
    (hSmall : G.Q.K*(2*ρ) ≤ G.Q.V⁻¹/8)
    (hAxis :
      ∀ r ∈ Icc 0 G.Q.S,
        D.Z (-(r:ℂ)) ∈ curvedCut b χ)
    (hSingle :
      ∃ v : ℂ,
        curvedCut b χ ∩
          {z : ℂ | ‖z-cartPoint a b‖=ρ}={v})
    (hNear :
      ‖cartPoint (χ y) y-cartPoint a b‖<ρ) :

    FirstModeKParametrixBanks
      (firstModeUpperCircleValue
        q ρ a b d χ (G.F true) φ)
      a b d χ y := by

  classical

  let k := cartPoint (χ y) y

  let west := 𝓝[betweenCuts a b χ] k
  let east := 𝓝[rightPatch a b χ] k

  let F := G.F true

  let P :=
    firstModeUpperCircleValue
      q ρ a b d χ F φ

  have hb := HS.graph.height_pos

  have hEnds : χ (-b)=a ∧ χ b=a :=
    ⟨HS.graph.left_end,HS.graph.right_end⟩

  have hkK : k ∈ curvedCut b χ := by
    change k.im ∈ Icc (-b) b ∧ k.re=χ k.im
    rw [show k.im=y from cartPoint_im _ _,
        show k.re=χ y from cartPoint_re _ _]
    exact ⟨Ioo_subset_Icc_self hy,rfl⟩

  have hkDom : k ∈ firstModeLogDomain d :=
    HS.tube_subset (HS.cut_subset hkK)

  -- Actual physical chart admission.

  have hkR : k ∈ closedBall (cartPoint a b) G.Q.R := by
    rw [mem_closedBall,dist_eq_norm]
    exact hNear.le.trans (by linarith only [hρR,hρ])

  have hkpos : 0 < ‖k-cartPoint a b‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hh := congrArg Complex.im (sub_eq_zero.mp he)
    rw [show k.im=y from cartPoint_im _ _,
        cartPoint_im] at hh
    exact hy.2.ne hh

  have hFc : ContinuousAt F k :=
    (C.forward _ hkR).1.continuousAt

  obtain ⟨hRe,hIm,hBanks⟩ :=
    actual_inside_disk_K_ordinary_signed_model_banks
      true C hρ hρR hρS hb
      hEnds HS.graph.graph_cont hAxis
      hy hNear hSingle

  have hW : ∀ᶠ z in west, 0<(F z).im := by

    filter_upwards [
      hBanks.filter_mono
        (show west ≤ 𝓝 k from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin :
        ∀ᶠ z in west, z ∈ betweenCuts a b χ)]
      with z hB hz

    have hh := hB.1 hz.2.2

    change (-(1:ℝ))*(F z).im<0 at hh

    linarith only [hh]

  have hE : ∀ᶠ z in east, (F z).im<0 := by

    filter_upwards [
      hBanks.filter_mono
        (show east ≤ 𝓝 k from nhdsWithin_le_nhds),
      (self_mem_nhdsWithin :
        ∀ᶠ z in east, z ∈ rightPatch a b χ)]
      with z hB hz

    have hh := hB.2 hz.2.2

    change 0<(-(1:ℝ))*(F z).im at hh

    linarith only [hh]

  -- Two different ordinary argument limits.

  obtain ⟨hAW,hAE,hSectW,hSectE⟩ :=
    actual_upper_K_negative_axis_argument_and_table_banks
      hFc hRe hIm hW hE

  -- The actual outgoing wedge is absent.

  obtain ⟨hShiftW,hShiftE⟩ :=
    actual_upper_K_wedge_inactive_ordinary_banks
      D C hρ hdhi hρR hρS hSmall hAxis
      hkpos hNear.le hAW hAE

  -- B44: literal first-mode N banks.

  let N := fun z : ℂ =>
    (↑(firstModeOuterUnit a b d χ z) : Mat)

  obtain ⟨Np,Nm,hNp,hNm,hNpi,hNmi,
    hPd,hMd,hNJ⟩ :=
    firstMode_K_outer_model_ordinary_banks (V := V) HS hy

  let Cq := (((q^(2/3:ℝ)):ℝ):ℂ)
  let ζ := fun z : ℂ => Cq*F z

  let t := fun z : ℂ =>
    Complex.exp (firstModeLog d z/2)

  let t₀ := t k

  have hζ : ContinuousAt ζ k :=
    continuousAt_const.mul hFc

  have hζ₀ : ζ k ≠ 0 := by
    apply mul_ne_zero
    · exact Complex.ofReal_ne_zero.mpr
        (Real.rpow_pos_of_pos hq _).ne'
    · intro he
      exact hRe.ne (by
        change (F k).re=0
        rw [he,Complex.zero_re])

  have ht₀ : t₀ ≠ 0 :=
    Complex.exp_ne_zero _

  have ht : ContinuousAt t k := by

    have hL :=
      firstModeLog_analyticOnNhd hd k hkDom

    exact (hL.div_const (c:=(2:ℂ))).cexp.continuousAt

  have hSquare :
      t₀*t₀=firstModePrefactor d k := by

    simpa only [t₀,t,pow_two] using
      firstModeHalfWeight_sq hkDom

  let PW :=
    d7Prefactor Np (d7Weight t₀) (ζ k) Real.pi *
      physicalAiryMatrix (ζ k) Ray.negative.plusSide *
      d7Tail (ζ k) Real.pi t₀

  let PE :=
    d7Prefactor Nm (d7Weight t₀) (ζ k) (-Real.pi) *
      physicalAiryMatrix (ζ k) Ray.negative.minusSide *
      d7Tail (ζ k) (-Real.pi) t₀

  -- Existing moving-angle Airy theorem.

  have hSide
      {l : Filter ℂ} {N₀ : Mat} {θ : ℝ}
      (sec : Sector)
      (hl : l ≤ 𝓝 k)
      (hN₀ : Tendsto N l (𝓝 N₀))
      (hA : Tendsto (fun z => (F z).arg) l (𝓝 θ))
      (hSect : ∀ᶠ z in l,
        d7CircleTableSector (F z).arg=sec)
      (hShift : ∀ᶠ z in l,
        ¬ physicalSameRadiusExitWedge
          F (cartPoint a b) I 1 (2*ρ) z) :

      Tendsto P l
        (𝓝 (d7Prefactor N₀ (d7Weight t₀) (ζ k) θ *
          physicalAiryMatrix (ζ k) sec *
          d7Tail (ζ k) θ t₀)) := by

    have H :=
      tendsto_physical_d7_fixed_sector_explicit_angle
        (hζ.tendsto.mono_left hl)
        hA hN₀
        (ht.tendsto.mono_left hl)
        hζ₀ ht₀ sec

    apply H.congr'

    filter_upwards [hSect,hShift] with z hs hsh

    have hf :
        decide (physicalSameRadiusExitWedge
          F (cartPoint a b) I 1 (2*ρ) z)=false := by
      simp [hsh]

    change _ =
      d7ShiftExit
        (decide (physicalSameRadiusExitWedge
          F (cartPoint a b) I 1 (2*ρ) z))
        (d7PhysicalParametrix
          (firstModeOuterUnit a b d χ z)
          (firstModeHalfWeightUnit d z)
          (d7CircleTableSector (F z).arg)
          (ζ z) (F z).arg) _

    rw [hf,hs]

    simp only [d7ShiftExit,Bool.false_eq_true,
      if_false,d7PhysicalParametrix,
      d7Prefactor,d7Tail,N,t,
      firstModeHalfWeightUnit,mul_assoc] <;> rfl

  -- Invertibility of the limiting Airy
  -- matrices is derived, not assumed.

  have hDet
      (N₀ : Mat) (hN₀ : N₀.det=1)
      (sec : Sector) (θ : ℝ) :

      (d7Prefactor N₀ (d7Weight t₀) (ζ k) θ *
        physicalAiryMatrix (ζ k) sec *
        d7Tail (ζ k) θ t₀).det≠0 := by

    have hUnit : IsUnit N₀.det := by
      rw [hN₀]
      exact isUnit_one

    let NU : Matˣ :=
      ⟨N₀,N₀⁻¹,
        Matrix.mul_nonsing_inv _ hUnit,
        Matrix.nonsing_inv_mul _ hUnit⟩

    let FU := firstModeHalfWeightUnit d k

    let M :=
      d7PhysicalParametrix NU FU sec (ζ k) θ

    let Mi :=
      (FU:Mat)*d7Right (ζ k) θ*
        (physicalAiryMatrix (ζ k) sec)⁻¹*
        d7B0 (ζ k) θ*
        (↑FU⁻¹:Mat)*(↑NU⁻¹:Mat)

    have hI : M*Mi=1 ∧ Mi*M=1 :=
      d7PhysicalParametrix_inverse_pair_tip
        NU FU sec (ζ k) θ hζ₀

    have hU : IsUnit M :=
      ⟨⟨M,Mi,hI.1,hI.2⟩,rfl⟩

    have hEq :
        d7Prefactor N₀ (d7Weight t₀) (ζ k) θ *
          physicalAiryMatrix (ζ k) sec *
          d7Tail (ζ k) θ t₀ = M := by

      simp only [d7Prefactor,d7Tail,M,
        d7PhysicalParametrix,NU,FU,
        firstModeHalfWeightUnit,t₀,t,mul_assoc] <;> rfl

    rw [hEq]

    exact
      ((Matrix.isUnit_iff_isUnit_det _).1 hU).ne_zero

  have hNJ' :
      Np=Nm*d7WeightedCore (firstModePrefactor d k) :=
    hNJ

  have hPJ : PW=PE*core (firstModePrefactor d k) :=
    regular_K_Airy_parametrix_banks_core_jump
      Nm Np (ζ k) hζ₀ t₀ t₀
      (firstModePrefactor d k)
      ht₀ ht₀ hSquare hNJ'

  change ∃ Pp Pm : Mat,
    Tendsto P west (𝓝 Pp) ∧
    Tendsto P east (𝓝 Pm) ∧
    Pp=Pm*core (firstModePrefactor d k) ∧
    Pp.det≠0 ∧ Pm.det≠0

  exact ⟨PW,PE,
    hSide _ nhdsWithin_le_nhds
      hNp hAW hSectW hShiftW,
    hSide _ nhdsWithin_le_nhds
      hNm hAE hSectE hShiftE,
    hPJ,
    hDet Np hPd _ _,
    hDet Nm hMd _ _⟩

set_option maxHeartbeats 1600000 in
/-- Reflection of matrices only.
    The original coefficient row is not reflected. -/
theorem firstMode_lower_K_reflected_parametrix_banks
    {a b d Xr L η B K y : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U
      (firstModeLogDomain d) W)
    (hd : 0 < d)
    (hy : y ∈ Ioo (-b) b)
    (hEven : ∀ s ∈ Ioo (-b) b, χ (-s)=χ s)
    (PU : ℂ → Mat)
    (hPU : FirstModeKParametrixBanks
      PU a b d χ (-y)) :

    FirstModeKParametrixBanks
      (fun w => (PU (conj w)).map conj)
      a b d χ y := by

  classical

  let k := cartPoint (χ y) y
  let km := cartPoint (χ (-y)) (-y)

  obtain ⟨Pp,Pm,hp,hm,hJ,hDp,hDm⟩ := hPU

  obtain ⟨hW,hE⟩ :=
    actual_K_conj_tendsto_same_ordinary_banks
      (a:=a) hy hEven

  have hyM : -y ∈ Ioo (-b) b :=
    ⟨by linarith only [hy.2],
      by linarith only [hy.1]⟩

  have hDom (s : ℝ) (hs : s ∈ Ioo (-b) b) :
      cartPoint (χ s) s ∈ firstModeLogDomain d := by

    apply HS.tube_subset
    apply HS.cut_subset

    change
      (cartPoint (χ s) s).im ∈ Icc (-b) b ∧
      (cartPoint (χ s) s).re =
        χ (cartPoint (χ s) s).im

    rw [cartPoint_re,cartPoint_im]

    exact ⟨Ioo_subset_Icc_self hs,rfl⟩

  have hkDom : k ∈ firstModeLogDomain d :=
    hDom y hy

  have hkmDom : km ∈ firstModeLogDomain d :=
    hDom (-y) hyM

  have hK : conj k=km := by

    apply Complex.ext

    · simp only [Complex.conj_re,k,km,
        cartPoint_re,hEven y hy]

    · simp only [Complex.conj_im,k,km,cartPoint_im]

  have hwgt :
      conj (firstModePrefactor d km) =
        firstModePrefactor d k := by

    rw [←exp_firstModeLog hkmDom,
        ←exp_firstModeLog hkDom,
        ←hK,
        firstModeLog_conj_of_domain hd hkDom,
        Complex.exp_conj,Complex.conj_conj]

  have hCont :
      Continuous (fun M : Mat => M.map conj) := by

    apply continuous_pi
    intro i

    apply continuous_pi
    intro j

    exact Complex.continuous_conj.comp
      ((continuous_apply j).comp (continuous_apply i))

  have hCore (f : ℂ) :
      (core f).map conj=core (conj f) := by

    ext i j

    fin_cases i <;> fin_cases j <;>
      simp [core,map_neg,Complex.conj_inv]

  have hDet (M : Mat) (hM : M.det≠0) :
      (M.map conj).det≠0 := by

    have he : (M.map conj).det=conj M.det := by

      rw [Matrix.det_fin_two,Matrix.det_fin_two]

      change
        conj (M 0 0)*conj (M 1 1)-
          conj (M 0 1)*conj (M 1 0)=_

      rw [map_sub,map_mul,map_mul]

    rw [he]

    intro hz

    exact hM (by
      simpa only [Complex.conj_conj,map_zero]
        using congrArg (conj : ℂ → ℂ) hz)

  refine ⟨Pp.map conj,Pm.map conj,
    hCont.continuousAt.tendsto.comp (hp.comp hW),
    hCont.continuousAt.tendsto.comp (hm.comp hE),
    ?_,hDet Pp hDp,hDet Pm hDm⟩

  rw [hJ,Matrix.map_mul (f:=conj),hCore,hwgt]

set_option maxHeartbeats 1000000 in
/-- The actual opened S row and the literal
    in-disk P have matching weighted jumps.

    The common S*P^{-1} value is a conclusion.
    The local S receipt is precisely B43. -/
theorem firstMode_K_Airy_raw_common_banks
    {q p : ℕ}
    {a b u h R lam d ε y : ℝ}
    {χ : ℝ → ℝ}
    (c : Fin p → ℂ)
    (ell : ℂ)
    (P : ℂ → Mat)
    (hP : FirstModeKParametrixBanks
      P a b d χ y) :

    let k := cartPoint (χ y) y

    let S := fun region =>
      firstModeLensRow region
        q p a b u h R lam d ε χ c ell

    (∃ Sp Sm : Row2,
      Tendsto (S (some true))
        (𝓝[betweenCuts a b χ] k) (𝓝 Sp) ∧
      Tendsto (S (some false))
        (𝓝[rightPatch a b χ] k) (𝓝 Sm) ∧
      Sp=Sm ᵥ* core (firstModePrefactor d k)) →

    ∃ v : Row2,

      Tendsto
        (fun z => S (some true) z ᵥ* (P z)⁻¹)
        (𝓝[betweenCuts a b χ] k) (𝓝 v) ∧

      Tendsto
        (fun z => S (some false) z ᵥ* (P z)⁻¹)
        (𝓝[rightPatch a b χ] k) (𝓝 v) := by

  intro k S hOpened

  obtain ⟨Sp,Sm,hSp,hSm,hSJ⟩ := hOpened

  obtain ⟨Pp,Pm,hPp,hPm,hPJ,hPd,hMd⟩ := hP

  exact d8ActualK_common_weighted_S_P_limits
    hSp hSm hPp hPm hSJ hPJ hPd hMd

end
end Nuttall.DeficitII
