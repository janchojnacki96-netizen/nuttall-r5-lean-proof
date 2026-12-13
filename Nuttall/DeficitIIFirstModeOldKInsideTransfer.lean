import Nuttall.DeficitIIFirstModeOldKAiryCancellation

namespace Nuttall.DeficitII

open Complex Set Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.CurvedQuarterRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.JumpAlgebra
open Nuttall.DeficitI.Airy
open Nuttall.DeficitI.Airy.Saddle

open scoped Topology Matrix

noncomputable section

set_option autoImplicit false

set_option maxHeartbeats 1800000 in
/-- Literal stopped H inside either actual disk.

    Local S jump: B43.
    Local P jump: B45.
    Only geometric selector receipts remain
    as additional inputs. -/
theorem firstMode_stopped_inside_K_common_banks_of_labels
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε y : ℝ}
    {χ : ℝ → ℝ}
    (c : Fin p → ℂ)
    (ell : ℂ)
    (tip : Bool) :

    let k := cartPoint (χ y) y

    let φ := fun z =>
      phaseWithRoot a u h R lam ε z
        (curvedRoot a b χ z)

    let PU :=
      firstModeUpperCircleValue
        (q:ℝ) (ε^8) a b d χ (G.F true) φ

    let P :=
      if tip then PU else OuterReflection.lowerParametrixReflection PU

    let H :=
      firstModeStoppedH
        G q p a b u h R lam d ε (ε^8)
        χ c ell

    let S := fun region =>
      firstModeLensRow region
        q p a b u h R lam d ε χ c ell

    let west := 𝓝[betweenCuts a b χ] k
    let east := 𝓝[rightPatch a b χ] k

    ‖k-(G.E tip).chart.tip‖<(G.E tip).ρ →

    (G.E (!tip)).ρ <
      ‖k-(G.E (!tip)).chart.tip‖ →

    (∀ᶠ z in west,
      endpointCircleLensRegion tip
        (G.F tip z)=some true) →

    (∀ᶠ z in east,
      endpointCircleLensRegion tip
        (G.F tip z)=some false) →

    FirstModeKParametrixBanks P a b d χ y →

    (∃ Sp Sm : Row2,
      Tendsto (S (some true)) west (𝓝 Sp) ∧
      Tendsto (S (some false)) east (𝓝 Sm) ∧
      Sp=Sm ᵥ* core (firstModePrefactor d k)) →

    ∃ v : Row2,
      Tendsto (fun z => (H z).ofLp)
        west (𝓝 v) ∧
      Tendsto (fun z => (H z).ofLp)
        east (𝓝 v) := by

  classical

  intro k φ PU P H S west east
    hIn hOther hLabelW hLabelE hP hOpened

  obtain ⟨v,hW,hE⟩ :=
    firstMode_K_Airy_raw_common_banks
      (q:=q) (a:=a) (b:=b) (d:=d)
      (u:=u) (h:=h) (R:=R)
      (lam:=lam) (ε:=ε) (y:=y)
      (χ:=χ)
      c ell P hP hOpened

  have hInN :
      ∀ᶠ z : ℂ in 𝓝 k,
        ‖z-(G.E tip).chart.tip‖<(G.E tip).ρ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually
      (Iio_mem_nhds hIn)

  have hOutN :
      ∀ᶠ z : ℂ in 𝓝 k,
        (G.E (!tip)).ρ <
          ‖z-(G.E (!tip)).chart.tip‖ :=
    ((continuous_id.sub continuous_const).norm.continuousAt.tendsto).eventually
      (Ioi_mem_nhds hOther)

  have hTransfer
      {l : Filter ℂ} {region : Option Bool}
      (hl : l ≤ 𝓝 k)
      (hTag : ∀ᶠ z in l,
        endpointCircleLensRegion tip
          (G.F tip z)=region) :

      (fun z => S region z ᵥ* (P z)⁻¹)
        =ᶠ[l] fun z => (H z).ofLp := by

    filter_upwards [
      hInN.filter_mono hl,
      hOutN.filter_mono hl,
      hTag] with z hzIn hzOut hzTag

    cases tip

    · -- Actual LOWER disk.

      have he :
          H z =
            WithLp.toLp 2
              (S (endpointCircleLensRegion false
                (G.F false z)) z ᵥ*
                (OuterReflection.lowerParametrixReflection PU z)⁻¹) := by

        simp only [H,firstModeStoppedH,
          if_pos hzIn,S,PU,φ,
          Bool.false_eq_true,if_false]

      rw [hzTag] at he

      change
        S region z ᵥ*
          (OuterReflection.lowerParametrixReflection PU z)⁻¹ =
          (H z).ofLp

      rw [he]

    · -- Actual UPPER disk.

      have he :
          H z =
            WithLp.toLp 2
              (S (endpointCircleLensRegion true
                (G.F true z)) z ᵥ*
                (PU z)⁻¹) := by

        simp only [H,firstModeStoppedH,
          if_neg (not_lt_of_ge (show (G.E false).ρ ≤ ‖z - (G.E false).chart.tip‖ from hzOut.le)),
          if_pos hzIn,S,PU,φ,if_true]

      rw [hzTag] at he

      change
        S region z ᵥ* (PU z)⁻¹ =
          (H z).ofLp

      rw [he]

  exact ⟨v,
    hW.congr'
      (hTransfer nhdsWithin_le_nhds hLabelW),
    hE.congr'
      (hTransfer nhdsWithin_le_nhds hLabelE)⟩

end
end Nuttall.DeficitII
