import Nuttall.DeficitICauchyNativeCentralMiddlePanes
import Nuttall.DeficitID8RowNorm
import Nuttall.DeficitIMellinActualLensRowIdentity
import Nuttall.DeficitIMellinActualExteriorRow

/-! Evaluate the four actual open middle panes with the raw branches
of B's slab, and compare their values with C on the same physical
native probe. The zero padding outside these four panes is not a
definition of the global contour row. -/

noncomputable section
open Complex Set Filter MeasureTheory
open Nuttall.DeficitI.LensHorizontalOverlap Nuttall.DeficitI.LensPhysicalOrientation
open scoped Topology Matrix BigOperators

namespace Nuttall.DeficitI

/-- The actual coefficient row, fixed normalization level and
physical inverse outer model used on each open B pane and C probe. -/
def d8ActualMellinLipRawRow
    (q p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ → ℝ)
    (c : Fin p → ℂ) (ell : ℂ) (r : Option Bool) (z : ℂ) : D8Row :=
  WithLp.toLp 2 (physicalMellinLensRow r q p a b u h R lam d ε χ c ell z
    ᵥ* physicalMellinOuterModelInv a b d χ z)

/-- On the open slab this is exactly the four raw branch
evaluations of B, with disjoint supports. -/
def d8ActualCentralMiddlePaneH
    (q p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ → ℝ)
    (c : Fin p → ℂ) (ell : ℂ) (ρ α β frameL frameR : ℝ) (z : ℂ) : D8Row :=
  ∑ k : Bool × Bool, (d8ActualCentralMiddleOpenPane χ ρ α β frameL frameR k.1 k.2).indicator
    (d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell
      (if k.2 then some (!k.1) else none)) z

private theorem d8ActualCentralMiddleOpenPane_no_overlap
    {χ : ℝ → ℝ} {ρ α β frameL frameR : ℝ} (hρ : 0 < ρ)
    {i j : Bool × Bool} (hNe : i ≠ j) {z : ℂ}
    (hi : z ∈ d8ActualCentralMiddleOpenPane χ ρ α β frameL frameR i.1 i.2)
    (hj : z ∈ d8ActualCentralMiddleOpenPane χ ρ α β frameL frameR j.1 j.2) : False := by
  obtain ⟨i,hi'⟩ := i
  obtain ⟨j,hj'⟩ := j
  cases i <;> cases hi' <;> cases j <;> cases hj' <;>
    simp [d8ActualCentralMiddleOpenPane,mem_Ioo] at hNe hi hj
  all_goals linarith only [hρ,hi.2.1,hi.2.2,hj.2.1,hj.2.2]

theorem d8ActualCentralMiddlePaneH_eq_raw
    (q p : ℕ) (a b u h R lam d ε : ℝ) (χ : ℝ → ℝ)
    (c : Fin p → ℂ) (ell : ℂ) {ρ α β frameL frameR : ℝ} (hρ : 0 < ρ)
    {right inner : Bool} {z : ℂ}
    (hz : z ∈ d8ActualCentralMiddleOpenPane χ ρ α β frameL frameR right inner) :
    d8ActualCentralMiddlePaneH q p a b u h R lam d ε χ c ell ρ α β frameL frameR z =
      d8ActualMellinLipRawRow q p a b u h R lam d ε χ c ell
        (if inner then some (!right) else none) z := by
  classical
  unfold d8ActualCentralMiddlePaneH
  rw [Fintype.sum_eq_single (right,inner)]
  · exact indicator_of_mem hz _
  · intro j hj
    exact indicator_of_notMem
      (fun h => d8ActualCentralMiddleOpenPane_no_overlap hρ hj h hz) _

set_option maxHeartbeats 1200000 in
theorem d8NativeCentralMiddlePaneH_agrees_on_actual_probes
    (E : Bool → CauchyLensEndpointAssemblyData)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource)
    (R : D8StoppedArcRefinement M) (circle : Bool → ℝ) (right : Bool)
    {q p : ℕ} {a b u h R₀ lam d ε ρ α β frameL frameR lo hi V s χ' : ℝ}
    {χ : ℝ → ℝ} (c : Fin p → ℂ) (ell : ℂ) (hρ : 0 < ρ)
    (i : Fin (R right (.inr none)).cells.count) :
    let W := R right (.inr none)
    let j : D8StoppedArcIndex E M R := ⟨.inr (right,.inr none),i⟩
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R) j
    let w := A.point s
    let v := A.tangent s
    let Z (τ t : ℝ) := openedLipPhysicalNormal w v
      ((d8StoppedContourOrientation circle (fun _ => d8StoppedLipParent_direction) j.1)*τ) t
    CauchyPhysicalGraphHeightBudget W.parentPoint (fun y => χ y+sideSign right*ρ)
      W.parentLength lo hi V →
    s ∈ Ioo 0 W.length →
    HasDerivAt χ χ' w.im → w.im ∈ Ioo α β →
    frameL < χ w.im-ρ → χ w.im+ρ < frameR →
    let G := openedGraphLipRegion (fun y => χ y-ρ) (fun y => χ y+ρ) χ
    let H := d8ActualCentralMiddlePaneH q p a b u h R₀ lam d ε χ c ell ρ α β frameL frameR
    let raw := d8ActualMellinLipRawRow q p a b u h R₀ lam d ε χ c ell
    let r (τ : ℝ) := if (if τ=1 then right else !right) then some (!right) else none
    ∀ τ : ℝ, τ = 1 ∨ τ = -1 →
      ∀ᶠ t in 𝓝[>] (0:ℝ),
        H (Z τ t) = raw (G (Z τ t)) (Z τ t) ∧
        H (Z τ t) = raw (r τ) (Z τ t) := by
  intro W j A w v Z B hs hχ hBand hFrameL hFrameR G H raw r τ hτ
  have hPane := d8NativeCentralMiddleProbe_eventually_same_panes E M R circle right hρ
    i B hs hχ hBand hFrameL hFrameR τ hτ
  filter_upwards [hPane] with t ht
  have hA : H (Z τ t) = raw (r τ) (Z τ t) :=
    d8ActualCentralMiddlePaneH_eq_raw q p a b u h R₀ lam d ε χ c ell hρ ht.1
  have hG : G (Z τ t) = r τ := ht.2
  exact ⟨hA.trans (congrArg (fun r' => raw r' (Z τ t)) hG.symm),hA⟩

end Nuttall.DeficitI
