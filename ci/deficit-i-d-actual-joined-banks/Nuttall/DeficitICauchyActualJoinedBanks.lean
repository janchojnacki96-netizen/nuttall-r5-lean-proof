import Nuttall.DeficitICauchyJoinedBankDiagonal
import Nuttall.DeficitICauchyJoinedGraphOppositeScaledBlocks

/-!
# Two actual joined banks on one supplied physical guard

The opposite entries come from the physical opposite-bank separation.
The diagonal gates are discharged by the existing oriented short-arc
bounds. The two real parent lengths and both exact subdivision counts
remain visible in the result. No existence of a common guard is asserted.
-/

noncomputable section

open Set
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensGlobalBlend

namespace Nuttall.DeficitI

/-- Geometric projections only. The conclusion need not elaborate a
proof-dependent collector constructor under a large dependent `let`. -/
def D8JoinedBankCells.realizesGraph {κ L : ℝ}
    (A : D8JoinedBankCells (cauchyArcSubdivision_count κ L))
    (γ v : ℝ → ℂ) (ε B : ℝ) : Prop :=
  A.point = (fun i s => γ (cauchyArcSubdivision_start κ L i+s)) ∧
    A.tangent = (fun i s => v (cauchyArcSubdivision_start κ L i+s)) ∧
    A.length = cauchyArcSubdivision_length κ L ∧ A.curvature = κ ∧
    A.sign = ε ∧ A.nearCap = (B+1)/2 ∧ A.farCap = (B+1)/(2*Real.pi)

/-- The assembled output on the exact sum of the two finite cell index sets. -/
def d8JoinedBanksCollected {nP nM : ℕ} (P : D8JoinedBankCells nP) (M : D8JoinedBankCells nM)
    (ρ CP CM C : ℝ) : Prop :=
    let K := max (max 4 C) (max (max P.nearCap P.farCap) (max M.nearCap M.farCap))
    let I := Sum (Fin nP) (Fin nM)
    let q : I → ℝ → ℂ := Sum.elim P.point M.point
    let v : I → ℝ → ℂ := Sum.elim P.tangent M.tangent
    let L : I → ℝ := Sum.elim (fun _ => P.length) (fun _ => M.length)
    let sgn : I → ℝ := Sum.elim (fun _ => P.sign) (fun _ => M.sign)
    let D (τ : ℝ) : I → CauchyArcOp := Sum.elim (P.diagonal τ 0) (M.diagonal τ 0)
    (P.length ≤ ρ ∧ M.length ≤ ρ) ∧
    ((nP : ℝ) ≤ CP/ρ ∧ (nM : ℝ) ≤ CM/ρ) ∧
    ∃ B : ℝ → CauchyContourBlocks (fun _ : I => CauchyArcL2),
      (∀ i τ, B τ i i = D τ i) ∧
      (∀ i j, i ≠ j → ∀ τ, B τ i j = B 0 i j) ∧
      (∀ i j, i ≠ j → CauchyEndpointBlockRep (Icc 0 (L i)) (Icc 0 (L j))
        (q i) (q j) (v j) (sgn j : ℂ) (B 0 i j)) ∧
      (∀ τ, τ = 1 ∨ τ = -1 → ∀ i j, ‖B τ i j‖ ≤ K) ∧
      (∀ τ, τ = 1 ∨ τ = -1 →
        ‖cauchyContourAssemble (B τ)‖ ≤ ((nP : ℝ)+(nM : ℝ))^2*K) ∧
      (∀ τ, τ = 1 ∨ τ = -1 →
        ‖cauchyContourAssemble (B τ)‖ ≤ (CP+CM)^2*K*(ρ^2)⁻¹) ∧
      cauchyContourAssemble (B 1) - cauchyContourAssemble (B (-1)) =
        cauchyContourDiag (fun i => cauchyArcL2Projection (L i))

set_option maxHeartbeats 400000 in
theorem d8JoinedPhysical_scaled_collect
    {Y : Set ℝ} {χ xP xM : ℝ → ℝ}
    {l r a w ρ β Lip R ηP yP loP aP bP hiP BP KP ηM yM loM aM bM hiM BM KM εP εM : ℝ}
    (hw : 0 < w) (hρ : 0 < ρ) (hρR : ρ ≤ R) (hβ : 0 < β) (hβ₁ : β ≤ 1) (hLip₀ : 0 ≤ Lip)
    (hPlus : ∀ y ∈ Y, y < r ∨ y ≤ l → β*ρ ≤ xP y-χ y)
    (hMinus : ∀ y ∈ Y, y < r ∨ y ≤ l → β*ρ ≤ χ y-xM y)
    (hηP : ηP = 1 ∨ ηP = -1) (hηM : ηM = 1 ∨ ηM = -1)
    (hYP : MapsTo (fun t : ℝ => yP+ηP*t) (Icc aP bP) Y)
    (hYM : MapsTo (fun t : ℝ => yM+ηM*t) (Icc aM bM) Y)
    (habP : aP < bP) (habM : aM < bM)
    (hεP : εP = 1 ∨ εP = -1) (hεM : εM = 1 ∨ εM = -1) :
    let gP := joinedPhysical l r a w ρ true χ xP
    let gM := joinedPhysical l r a w ρ false χ xM
    (∀ y ∈ Y, ∀ z ∈ Y, |gM y-gM z| ≤ Lip*|y-z|) →
    ∀ (HP : CauchyRegularCurveData (d8GuardedGraphPoint gP ηP yP)
      (d8GuardedGraphVelocity gP ηP yP) (d8GuardedGraphAcceleration gP ηP yP)
      loP aP bP hiP 1 KP (BP+1)),
    ∀ (HM : CauchyRegularCurveData (d8GuardedGraphPoint gM ηM yM)
      (d8GuardedGraphVelocity gM ηM yM) (d8GuardedGraphAcceleration gM ηM yM)
      loM aM bM hiM 1 KM (BM+1)),
    let vP := d8GuardedGraphVelocity gP ηP yP
    let vM := d8GuardedGraphVelocity gM ηM yM
    let LP := cauchyCurveArclength vP aP bP
    let LM := cauchyCurveArclength vM aM bM
    let κP := cauchyArcScaleCurvature (2*KP) ρ
    let κM := cauchyArcScaleCurvature (2*KM) ρ
    let nP := cauchyArcSubdivision_count κP LP
    let nM := cauchyArcSubdivision_count κM LM
    let γP := cauchyCurveArclengthParam (d8GuardedGraphPoint gP ηP yP) vP aP loP hiP
    let γM := cauchyCurveArclengthParam (d8GuardedGraphPoint gM ηM yM) vM aM loM hiM
    let wP := cauchyCurveArclengthTangent vP aP loP hiP
    let wM := cauchyCurveArclengthTangent vM aM loM hiM
    let CP := R+LP*max ((2*KP)*R) 1
    let CM := R+LM*max ((2*KM)*R) 1
    let C := 1/(2*Real.pi*((2*β)/Real.sqrt (1+Lip^2)))
    ∃ (P : D8JoinedBankCells nP) (M : D8JoinedBankCells nM),
      P.realizesGraph (κ := κP) (L := LP) γP wP εP BP ∧
      M.realizesGraph (κ := κM) (L := LM) γM wM εM BM ∧
      d8JoinedBanksCollected P M ρ CP CM C := by
  intro gP gM hLip HP HM vP vM LP LM κP κM nP nM γP γM wP wM CP CM C
  let P : D8JoinedBankCells nP := d8GuardedGraph_scaledBankCells
    (g := gP) (η := ηP) (y₀ := yP) (lo := loP) (a := aP) (b := bP) (hi := hiP)
    (BG := BP) (KG := KP) (ρ := ρ) (ε := εP) hηP HP habP hεP
  let M : D8JoinedBankCells nM := d8GuardedGraph_scaledBankCells
    (g := gM) (η := ηM) (y₀ := yM) (lo := loM) (a := aM) (b := bM) (hi := hiM)
    (BG := BM) (KG := KM) (ρ := ρ) (ε := εM) hηM HM habM hεM
  have hpGeom : P.realizesGraph (κ := κP) (L := LP) γP wP εP BP :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmGeom : M.realizesGraph (κ := κM) (L := LM) γM wM εM BM :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨P, M, hpGeom, hmGeom, ?_⟩
  let K := max (max 4 C) (max (max P.nearCap P.farCap) (max M.nearCap M.farCap))
  let I := Sum (Fin nP) (Fin nM)
  have hP₀ := (d8GuardedGraph_finiteArclength hηP HP).1
  have hM₀ := (d8GuardedGraph_finiteArclength hηM HM).1
  have hLP : 0 ≤ LP := hP₀.toFiniteArcData.length_nonneg
  have hLM : 0 ≤ LM := hM₀.toFiniteArcData.length_nonneg
  have hlenP : P.length ≤ ρ := cauchyArcScaleSubdivision_length_le (2*KP) hρ hLP
  have hlenM : M.length ≤ ρ := cauchyArcScaleSubdivision_length_le (2*KM) hρ hLM
  have hnP : (nP : ℝ) ≤ CP/ρ :=
    cauchyArcScaleSubdivision_count_le (κ := 2*KP) (L := LP) (A := LP)
      hP₀.curvature_nonneg hLP hρ hρR le_rfl
  have hnM : (nM : ℝ) ≤ CM/ρ :=
    cauchyArcScaleSubdivision_count_le (κ := 2*KM) (L := LM) (A := LM)
      hM₀.curvature_nonneg hLM hρ hρR le_rfl
  have hCount : (Fintype.card I : ℝ) ≤ (CP+CM)/ρ := by
    simpa only [I,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,add_div] using add_le_add hnP hnM
  have h4 : (4 : ℝ) ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hC : C ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hAP : max P.nearCap P.farCap ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hAM : max M.nearCap M.farCap ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hσ : ‖(εM : ℂ)‖ = 1 := by
    rcases hεM with h | h <;> simp [h]
  have hτ : ‖(εP : ℂ)‖ = 1 := by
    rcases hεP with h | h <;> simp [h]
  have hCross (i : Fin nP) (j : Fin nM) :
      d8JoinedCellPair (P.point i) (M.point j) (P.tangent i) (M.tangent j)
        P.length M.length P.sign M.sign C := by
    exact d8JoinedPhysical_opposite_scaled_crossOperators
      (Y := Y) (χ := χ) (xP := xP) (xM := xM) (l := l) (r := r) (a := a)
      (w := w) (ρ := ρ) (β := β) (M := Lip)
      (ηP := ηP) (yP := yP) (loP := loP) (aP := aP) (bP := bP) (hiP := hiP)
      (BP := BP) (KP := KP) (ηM := ηM) (yM := yM) (loM := loM)
      (aM := aM) (bM := bM) (hiM := hiM) (BM := BM) (KM := KM)
      (σ := (εM : ℂ)) (τ := (εP : ℂ))
      hw hρ hβ hβ₁ hLip₀ hPlus hMinus hηP hηM hYP hYM hσ hτ hLip HP HM i j
  obtain ⟨B, hD, hsame, hrep, hentry, hnorm, hjump⟩ :=
    d8JoinedBanks_collect P M ((le_max_left _ _).trans hAP) ((le_max_right _ _).trans hAP)
      ((le_max_left _ _).trans hAM) ((le_max_right _ _).trans hAM) hC hCross
      (fun i τ ht => (P.orientedDiagonal_norm_le i ht 0).trans h4)
      (fun j τ ht => (M.orientedDiagonal_norm_le j ht 0).trans h4)
      P.orientedDiagonal_jump M.orientedDiagonal_jump
  exact ⟨⟨hlenP, hlenM⟩, ⟨hnP, hnM⟩, B, hD, hsame, hrep, hentry, hnorm,
    (fun τ ht => cauchyContourAssemble_norm_le_scale (B τ) hρ
      ((by norm_num : (0 : ℝ) ≤ 4).trans h4) hCount (hentry τ ht)), hjump⟩

end Nuttall.DeficitI
