import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitIActualKOuterModelOrdinaryBanks
import Nuttall.DeficitIActualStoppedHUpperKCommonOrdinaryBanks

namespace Nuttall.DeficitII

open Complex Set Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.SzegoRegularizedTrace
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoInfinity
open Nuttall.DeficitI.OuterModel
open Nuttall.DeficitI.JumpAlgebra

open scoped Topology Matrix

noncomputable section

set_option autoImplicit false

-- The corresponding Deficit I helpers are private.

private theorem b44_gaugeInv_continuousAt
    {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt JumpAlgebra.gaugeInv z := by

  apply tendsto_pi_nhds.mpr
  intro i

  apply tendsto_pi_nhds.mpr
  intro j

  fin_cases i <;> fin_cases j <;>
    simp [JumpAlgebra.gaugeInv]

  all_goals first
    | exact tendsto_id
    | exact tendsto_id.inv₀ hz

private theorem b44_gauge_continuousAt
    {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt JumpAlgebra.gauge z := by

  apply tendsto_pi_nhds.mpr
  intro i

  apply tendsto_pi_nhds.mpr
  intro j

  fin_cases i <;> fin_cases j <;>
    simp [JumpAlgebra.gauge]

  all_goals first
    | exact tendsto_id
    | exact tendsto_id.inv₀ hz

/-- The inverse used in the literal first-mode
    stopped row is exactly the matrix inverse
    of the same firstModeOuterUnit. -/
theorem firstModeOuterModelInv_eq_nonsing_inv
    (a b d : ℝ)
    (χ : ℝ → ℝ)
    (w : ℂ) :
    firstModeOuterModelInv a b d χ w =
      (↑(firstModeOuterUnit a b d χ w) :
        Mat2)⁻¹ := by

  let Dinf :=
    szegoInfinity a b χ (deriv χ)
      (firstModeLog d)

  let γ := curvedGamma a b χ w

  let Dw :=
    szegoFunction a b χ (deriv χ)
      (firstModeLog d) w

  let N := outerModel Dinf γ Dw
  let Ni := outerModelInv Dinf γ Dw

  change Ni=N⁻¹

  have hi : Dinf ≠ 0 :=
    szegoInfinity_ne_zero _ _ _ _ _

  have hg : γ ≠ 0 :=
    curvedGamma_ne_zero _ _ _ _

  have hD : Dw ≠ 0 :=
    Complex.exp_ne_zero _

  have hDet : N.det=1 :=
    outerModel_det Dinf γ Dw hi hg hD

  have hDet₀ : N.det ≠ 0 := by
    rw [hDet]
    exact one_ne_zero

  have hNNi : N*Ni=1 :=
    (outerModel_inverse
      Dinf γ Dw hi hg hD).1

  have hInvN : N⁻¹*N=1 :=
    Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hDet₀)

  calc
    Ni = 1*Ni := (one_mul _).symm
    _ = (N⁻¹*N)*Ni := by rw [hInvN]
    _ = N⁻¹*(N*Ni) := by rw [mul_assoc]
    _ = N⁻¹ := by rw [hNNi,mul_one]

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Literal N and inverse-N ordinary banks.

    Both boundary matrices have determinant one.
    Their weighted jump is derived from the
    actual quarter-root and Szego traces. -/
theorem firstMode_K_outer_model_ordinary_banks
    {a b d Xr L η B K : ℝ}
    {χ : ℝ → ℝ}
    {U V W : Set ℂ}
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U
      (firstModeLogDomain d) W)
    {y : ℝ}
    (hy : y ∈ Ioo (-b) b) :

    let k := cartPoint (χ y) y

    let N := fun w : ℂ =>
      (↑(firstModeOuterUnit a b d χ w) : Mat2)

    let Ni := firstModeOuterModelInv a b d χ

    ∃ Np Nm : Mat2,

      Tendsto N
        (𝓝[betweenCuts a b χ] k) (𝓝 Np) ∧

      Tendsto N
        (𝓝[rightPatch a b χ] k) (𝓝 Nm) ∧

      Tendsto Ni
        (𝓝[betweenCuts a b χ] k) (𝓝 Np⁻¹) ∧

      Tendsto Ni
        (𝓝[rightPatch a b χ] k) (𝓝 Nm⁻¹) ∧

      Np.det=1 ∧ Nm.det=1 ∧

      Np=Nm*core (firstModePrefactor d k) := by

  classical
  intro k N Ni

  let Γ := curvedGamma a b χ

  let gm := principalQuarter (cutRatio a b k)
  let gp := I*gm

  let Dz :=
    szegoFunction a b χ (deriv χ)
      (firstModeLog d)

  let Dinf :=
    szegoInfinity a b χ (deriv χ)
      (firstModeLog d)

  let T₀ := stripRoot a b k

  let H₀ :=
    szegoH a b χ (deriv χ)
      (firstModeLog d) k

  let Dp :=
    Complex.exp
      (firstModeLog d k/2+(-T₀)*H₀)

  let Dm :=
    Complex.exp
      (firstModeLog d k/2+T₀*H₀)

  let Np := outerModel Dinf gp Dp
  let Nm := outerModel Dinf gm Dm

  have hRight : a<χ y :=
    (HS.graph.graph_value y hy).1

  have hkK : k ∈ curvedCut b χ := by

    change k.im ∈ Icc (-b) b ∧
      k.re=χ k.im

    rw [show k.im=y from cartPoint_im _ _,
        show k.re=χ y from cartPoint_re _ _]

    exact ⟨Ioo_subset_Icc_self hy,rfl⟩

  have hkDom : k ∈ firstModeLogDomain d :=
    HS.tube_subset (HS.cut_subset hkK)

  -- Actual fourth-root traces.

  obtain ⟨hgm,hgp,hΓp,hΓm⟩ :=
    curvedGamma_traces
      HS.graph.height_pos hy hRight

  have hgp₀ : gp ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero hgm

  -- General Szego trace theorem instantiated
  -- with the literal firstModeLog.

  obtain ⟨hDp,hDm,hprod⟩ :=
    actual_localTube_szego_K_bank_traces HS hy

  have hDp₀ : Dp ≠ 0 :=
    Complex.exp_ne_zero _

  have hDm₀ : Dm ≠ 0 :=
    Complex.exp_ne_zero _

  have hi : Dinf ≠ 0 :=
    szegoInfinity_ne_zero _ _ _ _ _

  have hProd :
      Dm*Dp=firstModePrefactor d k := by

    change Dp*Dm=Complex.exp (firstModeLog d k)
      at hprod

    exact
      (mul_comm Dm Dp).trans
        (hprod.trans (exp_firstModeLog hkDom))

  -- Literal model trace, with neither
  -- a full-theta weight nor an asymptotic model.

  have hOut {l : Filter ℂ} {g e : ℂ}
      (hg : Tendsto Γ l (𝓝 g))
      (he : Tendsto Dz l (𝓝 e))
      (hg₀ : g ≠ 0)
      (he₀ : e ≠ 0) :
      Tendsto N l (𝓝 (outerModel Dinf g e)) := by

    have h1 :=
      (b44_gaugeInv_continuousAt hg₀).tendsto.comp hg

    have h2 :=
      (b44_gauge_continuousAt he₀).tendsto.comp he

    change Tendsto
      (fun z => JumpAlgebra.gaugeInv Dinf *
        (outerBasis *
          JumpAlgebra.gaugeInv (Γ z) *
          outerBasisInv) *
        JumpAlgebra.gauge (Dz z))
      l _

    exact
      (tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul h1).mul
          tendsto_const_nhds)).mul h2

  have hNP :
      Tendsto N
        (𝓝[betweenCuts a b χ] k)
        (𝓝 Np) :=
    hOut hΓp hDp hgp₀ hDp₀

  have hNM :
      Tendsto N
        (𝓝[rightPatch a b χ] k)
        (𝓝 Nm) :=
    hOut hΓm hDm hgm hDm₀

  have hPd : Np.det=1 :=
    outerModel_det Dinf gp Dp hi hgp₀ hDp₀

  have hMd : Nm.det=1 :=
    outerModel_det Dinf gm Dm hi hgm hDm₀

  have hPd₀ : Np.det ≠ 0 := by
    rw [hPd]
    exact one_ne_zero

  have hMd₀ : Nm.det ≠ 0 := by
    rw [hMd]
    exact one_ne_zero

  have hInvEq :
      Ni=fun w => (N w)⁻¹ := by

    funext w

    exact
      firstModeOuterModelInv_eq_nonsing_inv
        a b d χ w

  have hNIP :
      Tendsto Ni
        (𝓝[betweenCuts a b χ] k)
        (𝓝 Np⁻¹) := by

    rw [hInvEq]

    exact
      (physical_matrix_inverse_continuousAt
        hPd₀).tendsto.comp hNP

  have hNIM :
      Tendsto Ni
        (𝓝[rightPatch a b χ] k)
        (𝓝 Nm⁻¹) := by

    rw [hInvEq]

    exact
      (physical_matrix_inverse_continuousAt
        hMd₀).tendsto.comp hNM

  have hJump :
      Np=Nm*core (firstModePrefactor d k) :=
    outerModel_jump
      hgm hgp hDm₀ hDp₀ hProd

  exact ⟨Np,Nm,hNP,hNM,hNIP,hNIM,
    hPd,hMd,hJump⟩

set_option maxHeartbeats 1800000 in
/-- Cancel the actual weighted S and N jumps.

    The input is exactly B43's LOCAL opened-row
    receipt at the same regular physical K point.

    The output concerns raw S*N^{-1}, not
    the inside-disk Airy branch of stopped H. -/
theorem firstMode_K_outer_raw_common_banks
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K : ℝ}
    {χ : ℝ → ℝ}
    {U V W : Set ℂ}
    (c : Fin p → ℂ)
    (ell : ℂ)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U
      (firstModeLogDomain d) W)
    {y : ℝ}
    (hy : y ∈ Ioo (-b) b) :

    let k := cartPoint (χ y) y

    let S := fun region =>
      firstModeLensRow region
        q p a b u h R lam d ε χ c ell

    let Raw :=
      firstModeLipRawRow
        q p a b u h R lam d ε χ c ell

    (∃ Sp Sm : Row2,

      Tendsto (S (some true))
        (𝓝[betweenCuts a b χ] k) (𝓝 Sp) ∧

      Tendsto (S (some false))
        (𝓝[rightPatch a b χ] k) (𝓝 Sm) ∧

      Sp=Sm ᵥ* core (firstModePrefactor d k)) →

    ∃ v : Row2,

      Tendsto (fun z => (Raw (some true) z).ofLp)
        (𝓝[betweenCuts a b χ] k) (𝓝 v) ∧

      Tendsto (fun z => (Raw (some false) z).ofLp)
        (𝓝[rightPatch a b χ] k) (𝓝 v) := by

  intro k S Raw hOpened

  obtain ⟨Sp,Sm,hSp,hSm,hSJ⟩ := hOpened

  obtain ⟨Np,Nm,hNp,hNm,hNpi,hNmi,
    hPd,hMd,hNJ⟩ :=
    firstMode_K_outer_model_ordinary_banks (V := V) HS hy

  have hPd₀ : Np.det ≠ 0 := by
    rw [hPd]
    exact one_ne_zero

  have hMd₀ : Nm.det ≠ 0 := by
    rw [hMd]
    exact one_ne_zero

  -- Existing generic weighted cancellation:
  -- the matrix called P in that theorem
  -- is now instantiated by the actual N.

  obtain ⟨v,hWest,hEast⟩ :=
    d8ActualK_common_weighted_S_P_limits
      hSp hSm hNp hNm hSJ hNJ hPd₀ hMd₀

  have hRaw (region : Option Bool) (z : ℂ) :
      (Raw region z).ofLp =
        S region z ᵥ*
          (↑(firstModeOuterUnit
            a b d χ z) : Mat2)⁻¹ := by

    change
      S region z ᵥ*
        firstModeOuterModelInv a b d χ z =
      _

    rw [firstModeOuterModelInv_eq_nonsing_inv]

  refine ⟨v,?_,?_⟩

  · simpa only [hRaw] using hWest

  · simpa only [hRaw] using hEast

set_option maxHeartbeats 1800000 in
/-- Transfer the cancelled raw banks to the
    LITERAL stopped row, strictly outside BOTH
    actual Airy disks.

    Only geometric selector receipts are required.
    Neither equality of H banks nor a global
    Cauchy representation is an input. -/
theorem firstMode_stopped_exterior_K_common_banks_of_labels
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε : ℝ}
    {χ : ℝ → ℝ}
    (c : Fin p → ℂ)
    (ell : ℂ)
    {y : ℝ} :

    let k := cartPoint (χ y) y

    let H :=
      firstModeStoppedH
        G q p a b u h R lam d ε (ε^8)
        χ c ell

    let Raw :=
      firstModeLipRawRow
        q p a b u h R lam d ε χ c ell

    let label :=
      d8ActualStoppedOuterLensLabel
        G.E G.Q (ε^8) G.F χ

    let west := 𝓝[betweenCuts a b χ] k
    let east := 𝓝[rightPatch a b χ] k

    (∀ tip : Bool,
      (G.E tip).ρ <
        ‖k-(G.E tip).chart.tip‖) →

    (∀ᶠ z in west, label z=some true) →

    (∀ᶠ z in east, label z=some false) →

    (∃ v : Row2,
      Tendsto (fun z => (Raw (some true) z).ofLp)
        west (𝓝 v) ∧
      Tendsto (fun z => (Raw (some false) z).ofLp)
        east (𝓝 v)) →

    ∃ v : Row2,
      Tendsto (fun z => (H z).ofLp)
        west (𝓝 v) ∧
      Tendsto (fun z => (H z).ofLp)
        east (𝓝 v) := by

  intro k H Raw label west east
    hDisk hLabelW hLabelE hRaw

  obtain ⟨v,hW,hE⟩ := hRaw

  have hDiskN (tip : Bool) :
      ∀ᶠ z : ℂ in 𝓝 k,
        (G.E tip).ρ <
          ‖z-(G.E tip).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually
      (Ioi_mem_nhds (hDisk tip))

  have hTransfer
      {l : Filter ℂ}
      {region : Option Bool}
      (hl : l ≤ 𝓝 k)
      (hTag : ∀ᶠ z in l, label z=region) :
      (fun z => (Raw region z).ofLp) =ᶠ[l]
        fun z => (H z).ofLp := by

    filter_upwards [
      (hDiskN false).filter_mono hl,
      (hDiskN true).filter_mono hl,
      hTag] with z h₀ h₁ hz

    have hD (tip : Bool) :
        (G.E tip).ρ ≤
          ‖z-(G.E tip).chart.tip‖ := by

      cases tip
      · exact h₀.le
      · exact h₁.le

    have he :=
      firstModeStoppedH_outer
        G q p a b u h R lam d ε (ε^8)
        χ c ell hD

    change H z=Raw (label z) z at he

    rw [hz] at he

    exact congrArg
      (fun row : D8Row => row.ofLp) he.symm

  exact ⟨v,
    hW.congr'
      (hTransfer nhdsWithin_le_nhds hLabelW),
    hE.congr'
      (hTransfer nhdsWithin_le_nhds hLabelE)⟩

end
end Nuttall.DeficitII
