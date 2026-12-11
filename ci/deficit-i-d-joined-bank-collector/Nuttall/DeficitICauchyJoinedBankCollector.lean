import Nuttall.DeficitICauchyJoinedGraphSelfBlocks
import Nuttall.DeficitICauchyContourAssembly

/-!
# Finite physical collector for two subdivided joined banks

Use the checked same-bank neighbors/far pairs and an independently certified
pair for each opposite-bank cell. The diagonal is the oriented short-arc
trace. The finite norm here retains its exact count dependence.
-/

noncomputable section

open Set

namespace Nuttall.DeficitI

def d8JoinedCellPair (γ η v w : ℝ → ℂ) (L M ε δ cap : ℝ) : Prop :=
  ∃ T U : CauchyArcOp, ‖T‖ ≤ cap ∧ ‖U‖ ≤ cap ∧
    CauchyEndpointBlockRep (Icc 0 L) (Icc 0 M) γ η w (δ : ℂ) T ∧
    CauchyEndpointBlockRep (Icc 0 M) (Icc 0 L) η γ v (ε : ℂ) U

structure D8JoinedBankCells (n : ℕ) where
  point : Fin n → ℝ → ℂ
  tangent : Fin n → ℝ → ℂ
  length : ℝ
  curvature : ℝ
  sign : ℝ
  sign_choice : sign = 1 ∨ sign = -1
  short : ∀ i, CauchyArcData (point i) (tangent i) curvature length
  nearCap : ℝ
  farCap : ℝ
  near : ∀ i j : Fin n, i.val+1 = j.val →
    d8JoinedCellPair (point i) (point j) (tangent i) (tangent j) length length sign sign nearCap
  far : ∀ i j : Fin n, i.val+2 ≤ j.val →
    d8JoinedCellPair (point i) (point j) (tangent i) (tangent j) length length sign sign farCap

/-- Populate one bank from the literal signed-height graph and its exact
arclength cells, with the same subdivision curvature as the opposite pair. -/
def d8GuardedGraph_scaledBankCells
    {g : ℝ → ℝ} {η y₀ lo a b hi BG KG ρ ε : ℝ}
    (hη : η = 1 ∨ η = -1)
    (H : CauchyRegularCurveData (d8GuardedGraphPoint g η y₀)
      (d8GuardedGraphVelocity g η y₀) (d8GuardedGraphAcceleration g η y₀)
      lo a b hi 1 KG (BG+1)) (hab : a < b) (hε : ε = 1 ∨ ε = -1) :
    let v := d8GuardedGraphVelocity g η y₀
    let L := cauchyCurveArclength v a b
    let κ := max (2*KG) (1/ρ)
    D8JoinedBankCells (cauchyArcSubdivision_count κ L) := by
  intro v L κ
  let γ := cauchyCurveArclengthParam (d8GuardedGraphPoint g η y₀) v a lo hi
  let V := cauchyCurveArclengthTangent v a lo hi
  let ℓ := cauchyArcSubdivision_length κ L
  let P (i : Fin (cauchyArcSubdivision_count κ L)) (s : ℝ) :=
    γ (cauchyArcSubdivision_start κ L i+s)
  let W (i : Fin (cauchyArcSubdivision_count κ L)) (s : ℝ) :=
    V (cauchyArcSubdivision_start κ L i+s)
  have hκ : 2*KG ≤ κ := le_max_left _ _
  have hunit : ‖(ε : ℂ)‖ = 1 := by
    rcases hε with h | h <;> simp [h]
  have hself := d8GuardedGraph_selfSubdivision (κ := κ) hη H hκ
  have hoff := d8GuardedGraph_selfSubdivision_crossOperators (κ := κ) hη H hab hκ hunit hunit
  exact {
    point := P, tangent := W, length := ℓ, curvature := κ
    sign := ε, sign_choice := hε
    short := hself.1
    nearCap := (BG+1)/2, farCap := (BG+1)/(2*Real.pi)
    near := hoff.1, far := hoff.2 }

namespace D8JoinedBankCells

def diagonal {n : ℕ} (A : D8JoinedBankCells n) (τ h : ℝ) (i : Fin n) : CauchyArcOp :=
  cauchyArcNormalOp (A.short i) (A.sign : ℂ) (A.sign*τ) h

/-- The true directed same-bank block: neighboring in arclength uses the
touching witness; non-neighboring uses the separated witness. -/
theorem offdiag {n : ℕ} (A : D8JoinedBankCells n) {K : ℝ}
    (hNear : A.nearCap ≤ K) (hFar : A.farCap ≤ K) {i j : Fin n} (hij : i ≠ j) :
    ∃ T : CauchyArcOp, ‖T‖ ≤ K ∧
      CauchyEndpointBlockRep (Icc 0 A.length) (Icc 0 A.length)
        (A.point i) (A.point j) (A.tangent j) (A.sign : ℂ) T := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · by_cases hN : i.val+1 = j.val
    · obtain ⟨T, U, hT, _, hTR, _⟩ := A.near i j hN
      exact ⟨T, hT.trans hNear, hTR⟩
    · have hF : i.val+2 ≤ j.val := by omega
      obtain ⟨T, U, hT, _, hTR, _⟩ := A.far i j hF
      exact ⟨T, hT.trans hFar, hTR⟩
  · by_cases hN : j.val+1 = i.val
    · obtain ⟨T, U, _, hU, _, hUR⟩ := A.near j i hN
      exact ⟨U, hU.trans hNear, hUR⟩
    · have hF : j.val+2 ≤ i.val := by omega
      obtain ⟨T, U, _, hU, _, hUR⟩ := A.far j i hF
      exact ⟨U, hU.trans hFar, hUR⟩

end D8JoinedBankCells

/-- Collect the two actual banks into one finite Hilbert operator. Same-bank
entries come from their diagonal, neighbor or far witnesses. Opposite
entries retain both ordered physical integrals and their original source
signs. The two diagonal inputs are exactly the existing short-arc estimates,
stated separately here so no private proof or geometric guard is copied. -/
theorem d8JoinedBanks_collect {nP nM : ℕ}
    (P : D8JoinedBankCells nP) (M : D8JoinedBankCells nM) {K C : ℝ}
    (hPN : P.nearCap ≤ K) (hPF : P.farCap ≤ K) (hMN : M.nearCap ≤ K) (hMF : M.farCap ≤ K)
    (hCK : C ≤ K)
    (hCross : ∀ i j, d8JoinedCellPair (P.point i) (M.point j) (P.tangent i) (M.tangent j)
      P.length M.length P.sign M.sign C)
    (hDP : ∀ i τ, τ = 1 ∨ τ = -1 → ‖P.diagonal τ 0 i‖ ≤ K)
    (hDM : ∀ i τ, τ = 1 ∨ τ = -1 → ‖M.diagonal τ 0 i‖ ≤ K)
    (hJP : ∀ i, P.diagonal 1 0 i - P.diagonal (-1) 0 i = cauchyArcL2Projection P.length)
    (hJM : ∀ i, M.diagonal 1 0 i - M.diagonal (-1) 0 i = cauchyArcL2Projection M.length) :
    let I := Sum (Fin nP) (Fin nM)
    let q : I → ℝ → ℂ := Sum.elim P.point M.point
    let v : I → ℝ → ℂ := Sum.elim P.tangent M.tangent
    let L : I → ℝ := Sum.elim (fun _ => P.length) (fun _ => M.length)
    let sgn : I → ℝ := Sum.elim (fun _ => P.sign) (fun _ => M.sign)
    let D (τ : ℝ) : I → CauchyArcOp := Sum.elim (P.diagonal τ 0) (M.diagonal τ 0)
    ∃ B : ℝ → CauchyContourBlocks (fun _ : I => CauchyArcL2),
      (∀ i τ, B τ i i = D τ i) ∧
      (∀ i j, i ≠ j → ∀ τ, B τ i j = B 0 i j) ∧
      (∀ i j, i ≠ j → CauchyEndpointBlockRep (Icc 0 (L i)) (Icc 0 (L j))
        (q i) (q j) (v j) (sgn j : ℂ) (B 0 i j)) ∧
      (∀ τ, τ = 1 ∨ τ = -1 → ∀ i j, ‖B τ i j‖ ≤ K) ∧
      (∀ τ, τ = 1 ∨ τ = -1 →
        ‖cauchyContourAssemble (B τ)‖ ≤ ((nP : ℝ)+(nM : ℝ))^2*K) ∧
      cauchyContourAssemble (B 1) - cauchyContourAssemble (B (-1)) =
        cauchyContourDiag (fun i => cauchyArcL2Projection (L i)) := by
  classical
  intro I q v L sgn D
  have ho (i j : I) (h : i ≠ j) :
      ∃ T : CauchyArcOp, ‖T‖ ≤ K ∧
        CauchyEndpointBlockRep (Icc 0 (L i)) (Icc 0 (L j))
          (q i) (q j) (v j) (sgn j : ℂ) T := by
    rcases i with i | i <;> rcases j with j | j
    · exact P.offdiag hPN hPF (fun e => h (congrArg (fun x : Fin nP => (Sum.inl x : I)) e))
    · obtain ⟨T,U,hT,_,hTR,_⟩ := hCross i j
      exact ⟨T,hT.trans hCK,hTR⟩
    · obtain ⟨T,U,_,hU,_,hUR⟩ := hCross j i
      exact ⟨U,hU.trans hCK,hUR⟩
    · exact M.offdiag hMN hMF (fun e => h (congrArg (fun x : Fin nM => (Sum.inr x : I)) e))
  let B (τ : ℝ) (i j : I) : CauchyArcOp :=
    if h : i = j then D τ i else (ho i j h).choose
  have hd (i : I) (τ : ℝ) : B τ i i = D τ i := by
    unfold B
    rw [dite_eq_left rfl]
  have hf (i j : I) (hij : i ≠ j) (τ : ℝ) : B τ i j = (ho i j hij).choose := by
    unfold B
    rw [dite_eq_right hij]
  have hb (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) (i j : I) : ‖B τ i j‖ ≤ K := by
    by_cases hij : i = j
    · subst j
      rw [hd]
      rcases i with i | i
      · exact hDP i τ hτ
      · exact hDM i τ hτ
    · rw [hf i j hij τ]
      exact (ho i j hij).choose_spec.1
  refine ⟨B,hd,fun i j hij τ => (hf i j hij τ).trans (hf i j hij 0).symm,?_,hb,?_,?_⟩
  · intro i j hij
    rw [hf i j hij 0]
    exact (ho i j hij).choose_spec.2
  · intro τ hτ
    have H := cauchyContourAssemble_norm_le_card_sq (B τ) (hb τ hτ)
    simpa only [I,Fintype.card_sum,Fintype.card_fin,Nat.cast_add] using H
  · apply cauchyContourAssemble_jump
    · intro i
      rw [hd,hd]
      rcases i with i | i
      · exact hJP i
      · exact hJM i
    · intro i j hij
      exact (hf i j hij 1).trans (hf i j hij (-1)).symm

end Nuttall.DeficitI
