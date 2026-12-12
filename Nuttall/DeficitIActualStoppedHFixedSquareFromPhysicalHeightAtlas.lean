import Nuttall.DeficitIActualStoppedHSortedTrimmedSlabOnSquare
import Nuttall.DeficitIActualStoppedHSortedSquareExhaustion
import Nuttall.DeficitIActualStoppedHeightStackResidueTarget

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation LensCommonCollar
open scoped Topology BigOperators Interval Matrix
noncomputable section

set_option maxHeartbeats 4500000 in
/-- Actual fixed square from the finite ordered augmented physical atlas.
The unique pole face and all no-pole receipts are proved, not supplied
as per-slab data. All contour sources, densities, orientation, fixes
and the two limits use the same actual stopped H. -/
theorem actual_stopped_H_fixed_square_of_physical_height_atlas
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R₀ lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (R : D8StoppedArcRefinement M)
    {L : Bool → ℂ → ℂ} {r S dlo dhi K : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (E tip).chart.tip (L tip)
      (r tip) (S tip) (dlo tip) (dhi tip) (K tip))
    (C₁ : ℝ)
    (circle : Bool → ℝ) (kind : Bool → D8StoppedLipParent → D8StoppedContinuationDirection)
    (Hminus : D8StoppedArcIndex E M R → ℝ → D8Row)
    (Δ : D8StoppedArcIndex E M R → ℝ → D8JumpMatrix)
    (z : ℂ) (k : Fin 2) (T : ℝ) {n : ℕ} (Y : Fin (n+2) → ℝ)
    (hBot : Y 0 = -T) (hTop : Y (Fin.last (n+1)) = T)
    (hY : StrictMono Y)
    (m : Fin (n+1) → ℕ)
    (X X₁ X₂ : (i : Fin (n+1)) → Fin (m i+2) → ℝ → ℝ)
    (label : (i : Fin (n+1)) → Fin (m i) → D8AugmentedHeightParent E M R)
    (start stop : ℝ → (i : Fin (n+1)) → Fin (m i) → ℝ) :
    let H := fun w => (d8ActualStoppedH E Q F q p a b u h R₀ lam d ε ρ χ c ell w).ofLp k
    let W := fun w => H w/(w-z)
    let C := fun y => graphHorizontal W y (-T) T
    let V := fun y => W (cartPoint T y)*I-W (cartPoint (-T) y)*I
    let outer := (C (-T) + (∫ y in (-T)..T, W (cartPoint T y)*I)) -
      (C T + (∫ y in (-T)..T, W (cartPoint (-T) y)*I))
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M R)
    let y := fun j s => ((A j).point s).im
    let G := fun j s =>
      (cauchyArcCauchyScale (d8StoppedContourOrientation circle kind j.1:ℂ) *
        ((A j).tangent s/((A j).point s-z))) * (d8RowMul (Hminus j s) (Δ j s)).ofLp k
    let trim := fun j δ => ((A j).support ∩ {s : ℝ | ∀ v∈Set.range Y, δ≤|y j s-v|}) ∩ {s : ℝ | |y j s|≤T}
    let carrier := ⋃ t, d8AugmentedHeightParentCarrier E M R D C₁ b χ t
    let lo := fun i : Fin (n+1) => Y i.castSucc
    let hi := fun i : Fin (n+1) => Y i.succ
    let α := fun (δ : ℝ) (i : Fin (n+1)) => lo i + δ
    let β := fun (δ : ℝ) (i : Fin (n+1)) => hi i - δ
    let comp := fun (δ : ℝ) (i : Fin (n+1)) (f : Fin (m i+1)) => extendFrom (physicalHorizontalStripFace (X i) (α δ i) (β δ i) f) H
    let localNative := fun (δ : ℝ) (i : Fin (n+1)) (j : Fin (m i)) =>
      match label i j with
      | Sum.inl l => ∫ s in start δ i j..stop δ i j, G l s
      | Sum.inr _ => 0
    let Native := fun (δ : ℝ) (i : Fin (n+1)) => ∑ j : Fin (m i), localNative δ i j
    (∀ j, ((A j).support ∩ y j ⁻¹' Set.range Y).Finite) →
    (∀ j, IntegrableOn (G j) (A j).support volume) →
    (∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∑ i, Native δ i = ∑ j, ∫ s in trim j δ, G j s) →
    (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => C (Y i.castSucc+δ)) (𝓝[>] (0:ℝ)) (𝓝 (C (Y i.castSucc)))) →
    (∀ i : Fin (n+1), Tendsto (fun δ : ℝ => C (Y i.succ-δ)) (𝓝[>] (0:ℝ)) (𝓝 (C (Y i.succ)))) →
    Tendsto (fun δ : ℝ => ∑ i : Fin (n+1), ∫ t in (Y i.castSucc+δ)..(Y i.succ-δ), V t)
      (𝓝[>] (0:ℝ)) (𝓝 ((∫ t in (-T)..T, W (cartPoint T t)*I) -
        (∫ t in (-T)..T, W (cartPoint (-T) t)*I))) →
    (-T < z.im ∧ z.im < T) → (-T < z.re ∧ z.re < T) →
    z.im ∉ Set.range Y → z ∉ carrier →
    (∀ i t, t∈Ioo (lo i) (hi i) → X i 0 t = -T) →
    (∀ i t, t∈Ioo (lo i) (hi i) → X i (Fin.last (m i+1)) t = T) →
    (∀ i t, t∈Ioo (lo i) (hi i) → StrictMono (fun e => X i e t)) →
    (∀ i e t, t∈Ioo (lo i) (hi i) → HasDerivAt (X i e) (X₁ i e t) t ∧ HasDerivAt (X₁ i e) (X₂ i e t) t) →
    (∀ i e t, t∈Ioo (lo i) (hi i) → e≠0 → e≠Fin.last (m i+1) → cartPoint (X i e t) t∈carrier) →
    (∀ i w, w∈carrier → w.im∈Ioo (lo i) (hi i) → ∃ e, w.re=X i e w.im) →
    (∀ i w, w.im∈Ioo (lo i) (hi i) → w∉carrier → AnalyticAt ℂ H w) →
    (∀ t∈Icc (-T) T, ContinuousAt H (cartPoint (-T) t) ∧ ContinuousAt H (cartPoint T t)) →
    (∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i : Fin (n+1),
      (∀ (f : Fin (m i+1)) t, t∈Icc (α δ i) (β δ i) → ∃ v : ℂ,
        Tendsto H (𝓝[{w : ℂ | X i f.castSucc w.im < w.re}] (cartPoint (X i f.castSucc t) t)) (𝓝 v)) ∧
      (∀ (f : Fin (m i+1)) t, t∈Icc (α δ i) (β δ i) → ∃ v : ℂ,
        Tendsto H (𝓝[{w : ℂ | w.re < X i f.succ w.im}] (cartPoint (X i f.succ t) t)) (𝓝 v)) ∧
      (∀ t∈({α δ i, β δ i} : Set ℝ), IntervalIntegrable (fun x : ℝ => W (cartPoint x t)) volume
        (X i 0 t) (X i (Fin.last (m i+1)) t)) ∧
      (∀ e : Fin (m i),
        cauchyArcCauchyScale 1 *
          (graphUpward (fun w => comp δ i e.castSucc w/(w-z)) (α δ i) (β δ i) (X i e.castSucc.succ) (X₁ i e.castSucc.succ) -
           graphUpward (fun w => comp δ i e.succ w/(w-z)) (α δ i) (β δ i) (X i e.succ.castSucc) (X₁ i e.succ.castSucc)) =
          localNative δ i e)) →
    H z = cauchyArcCauchyScale 1 * outer +
      ∑ j, ∫ s in (A j).support ∩ {s : ℝ | |y j s|≤T}, G j s := by
  intro H W C V outer A y G trim carrier lo hi α β comp localNative Native
    hHits hInt hCover hLower hUpper hWall hzim hzre hzY hzC
    hFirst hLast hOrd hJet hEdgeSet hFib hLoc hWallC hBands
  classical
  have hzn₁ : Y 0 < z.im := by simpa only [hBot] using hzim.1
  have hzn₂ : z.im < Y (Fin.last (n+1)) := by simpa only [hTop] using hzim.2
  obtain ⟨target, _, hTarget⟩ :=
    actual_height_stack_unique_trimmed_residue_face_on_carrier carrier Y hY
      (subset_rfl : Set.range Y ⊆ Set.range Y) (fun i => m i+1) X
      hFirst hLast hOrd z hzn₁ hzn₂ hzre.1 hzre.2 hzY hEdgeSet hzC
  apply actual_stopped_H_fixed_square_from_sorted_slabs E Q F q p a b u h R₀ lam d ε ρ χ c ell
    M R circle kind Hminus Δ z k T Y hBot hTop target.1 Native
    hHits hInt hCover hLower hUpper hWall
  filter_upwards [hTarget,hBands,(self_mem_nhdsWithin : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), 0<δ)]
    with δ ht hb hδ
  intro i
  let f : Option (Fin (m i+1)) :=
    if h : i=target.1 then some (h.symm ▸ target.2) else none
  have hF (e : Fin (m i+1)) : f=some e ↔ Sigma.mk i e=target := by
    by_cases hi' : i=target.1
    · obtain ⟨j,jj⟩ := target
      dsimp only at hi'
      subst i
      simp [f, eq_comm]
    · constructor
      · simp [f,hi']
      · intro he
        exact (hi' (congrArg Sigma.fst he)).elim
  have hSome : f.isSome = decide (i=target.1) := by
    by_cases hi' : i=target.1 <;> simp [f,hi']
  have hδpos : 0 < δ := hδ
  have hαi : lo i < α δ i := by dsimp only [α]; linarith only [hδpos]
  have hβi : β δ i < hi i := by dsimp only [β]; linarith only [hδpos]
  have hαβi : α δ i < β δ i := ht.1 i
  have hyL : Y 0 ≤ lo i := hY.monotone (Fin.zero_le _)
  have hyR : hi i ≤ Y (Fin.last (n+1)) := hY.monotone (Fin.le_last _)
  rw [hBot] at hyL
  rw [hTop] at hyR
  have hInc : Icc (α δ i) (β δ i) ⊆ Icc (-T) T :=
    Icc_subset_Icc (hyL.trans hαi.le) (hβi.le.trans hyR)
  have hCWall (right : Bool) :
      ContinuousOn (fun t : ℝ => W (cartPoint (if right then T else -T) t)*I)
        (Icc (α δ i) (β δ i)) := by
    have hCart : Continuous (cartPoint (if right then T else -T)) := by
      unfold cartPoint
      fun_prop
    intro t ht'
    have hWallAt : ContinuousAt H (cartPoint (if right then T else -T) t) := by
      cases right
      · simpa only [Bool.false_eq_true,if_false] using (hWallC t (hInc ht')).1
      · simpa only [if_true] using (hWallC t (hInc ht')).2
    have hNZ : cartPoint (if right then T else -T) t - z ≠ 0 := by
      intro he
      have he' := congrArg Complex.re (sub_eq_zero.mp he)
      rw [cartPoint_re] at he'
      cases right
      · exact hzre.1.ne (by simpa only [Bool.false_eq_true,if_false] using he')
      · exact hzre.2.ne' (by simpa only [if_true] using he')
    let x : ℝ := if right then T else -T
    have hDiff : ContinuousAt (fun w : ℂ => w-z) (cartPoint x t) :=
      continuousAt_id.sub continuousAt_const
    have hWeight : ContinuousAt (fun w : ℂ => W w*I) (cartPoint x t) :=
      (hWallAt.div hDiff hNZ).mul (continuousAt_const : ContinuousAt (fun _ : ℂ => I) (cartPoint x t))
    have hPathT : Tendsto (cartPoint x) (𝓝 t) (𝓝 (cartPoint x t)) := hCart.continuousAt
    have hAt : ContinuousAt (fun v : ℝ => W (cartPoint x v)*I) t :=
      hWeight.tendsto.comp hPathT
    exact hAt.continuousWithinAt
  have hIntR : IntervalIntegrable (fun t => W (cartPoint T t)*I) volume (α δ i) (β δ i) :=
    (by simpa only [if_true,uIcc_of_le hαβi.le] using hCWall true :
      ContinuousOn (fun t => W (cartPoint T t)*I) (uIcc (α δ i) (β δ i))).intervalIntegrable
  have hIntL : IntervalIntegrable (fun t => W (cartPoint (-T) t)*I) volume (α δ i) (β δ i) :=
    (by simpa only [Bool.false_eq_true,if_false,uIcc_of_le hαβi.le] using hCWall false :
      ContinuousOn (fun t => W (cartPoint (-T) t)*I) (uIcc (α δ i) (β δ i))).intervalIntegrable
  have hSlab := actual_stopped_H_sorted_trimmed_slab_cauchy_on_square
    E Q F q p a b u h R₀ lam d ε ρ χ c ell M R D C₁ circle kind Hminus Δ
    z k T (X i) (X₁ i) (X₂ i) (label i) (start δ i) (stop δ i) hαi hαβi hβi f
    (hOrd i) (hJet i) (hFib i) (hLoc i) (hb i).1 (hb i).2.1 (hb i).2.2.1 (hb i).2.2.2
    (fun e he => by
      have ht' := (hF e).mp he
      let ie : Σ j : Fin (n+1), Fin (m j+1) := ⟨i,e⟩
      change z ∈ physicalHorizontalStripFace (X ie.1)
        (α δ ie.1) (β δ ie.1) ie.2
      change ie = target at ht'
      rw [ht']
      exact ht.2.1)
    (fun e he => ht.2.2 i e (fun hz => he ((hF e).mpr hz)))
    (hFirst i) (hLast i) (fun t ht' => hWallC t (hInc ht')) hIntR hIntL
  have hSlab' : (if f.isSome then H z else 0) =
      cauchyArcCauchyScale 1 *
        (C (α δ i) - C (β δ i) + (∫ t in α δ i..β δ i, V t)) +
      Native δ i := hSlab
  rw [hSome] at hSlab'
  change (if i=target.1 then H z else 0) =
    cauchyArcCauchyScale 1 *
      (C (α δ i) - C (β δ i) + (∫ t in α δ i..β δ i, V t)) +
    Native δ i
  simpa only [decide_eq_true_eq] using hSlab'

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_fixed_square_of_physical_height_atlas
