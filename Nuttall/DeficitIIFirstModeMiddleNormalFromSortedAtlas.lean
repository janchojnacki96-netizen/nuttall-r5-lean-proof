import Nuttall.DeficitIIFirstModeMiddlePointDataFromSortedAtlas

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation LensCommonCollar
open CurvedRoot LensHorizontalOverlap LowerEndpointGraph LensPhysicalOrientation SzegoLocalTubeBound
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false

/-- The selected augmented-band row supplies the native point data
for the exact two normal traces and signed jump. No interval inverse
or globally padded frame is needed for this local conclusion. -/
theorem firstMode_native_middle_normal_probes_from_sorted_atlas
    (G : D10ActualStoppedContour)
    {q p : ℕ} {a₀ b₀ u h R lam d ε Xr L η B₀ K : ℝ} {U W : Set ℂ}
    {χ : ℝ → ℝ}
    (right : Bool) (splice : Option Bool)
    (child : Fin (G.R right (Sum.inr splice)).cells.count)
    {g : ℝ → ℝ} {a b speed lo hi s : ℝ}
    (B : CauchyPhysicalGraphHeightBudget
      (G.R right (Sum.inr splice)).parentPoint g
      (G.R right (Sum.inr splice)).parentLength a b speed)
    {Dsrc : Bool → ℂ → ℂ} {dlo dhi : Bool → ℝ}
    (D : ∀ tip, PhysicalEndpointInverseCertificate (G.E tip).chart.tip (Dsrc tip)
      G.Q.R G.Q.S (dlo tip) (dhi tip) G.Q.K)
    (c : Fin p → ℂ)
    (HS : SzegoLocalTubeData a₀ b₀ Xr L η B₀ K χ (deriv χ) (firstModeLog d) U (firstModeLogDomain d) W)
    (hd : 0 < d) (hu : 0 < u)
    (hI : Integrable (firstModeSourceDensity q p a₀ b₀ d ε χ c))
    (circle : Bool → ℝ)
    {stopL stopU : ℝ} {gL gc gU : ℝ → ℝ} {lL rL u₀ u₁ : ℝ}
    (N : D8StoppedLipLabelCarriers (G.N right) (G.E false).chart.Z (G.E true).chart.Z
      (ε^8) G.Q.c₁ G.Q.C₁ stopL stopU (endpointLensUpper false right)
      (endpointLensUpper true right) gL gc gU lL rL u₀ u₁)
    (MD : D8LipMiddleData gL gc gU lL rL u₀ u₁)
    (hGraph : d8LipMiddleAbscissa rL u₀ gL gc gU =
      d8ActualStoppedLensMiddleAbscissa G.E G.Q (ε^8) χ right)
    {levels : Set ℝ} {n : ℕ} :
    let src : D8StoppedArcIndex G.E G.N G.R := ⟨Sum.inr (right,Sum.inr splice),child⟩
    let A := d10StoppedSource G.E G.N G.R src
    let y := (A.point s).im
    let T := d8AugmentedHeightParentCarrier G.E G.N G.R D G.Q.C₁ b₀ χ
    s∈Ioo 0 (G.R right (Sum.inr splice)).length →
    y∈Ioo lo hi →
    ∀ (rows : ∀ p : D8AugmentedHeightParent G.E G.N G.R, D8HeightBandArcRows (T p) lo hi)
      (ord : Fin n ≃ (Sigma fun p : D8AugmentedHeightParent G.E G.N G.R => Fin (rows p).count)),
      D8ActualNativeBandFragments A levels (rows (Sum.inl src)) →
      let rail := d8ActualStoppedLensMiddleAbscissa G.E G.Q (ε^8) χ
      (y∈Ioo (-b₀) b₀ ∧ y≠0 ∧ y∈Ioo
        (d8ActualStoppedLensSeam G.E G.Q false) (d8ActualStoppedLensSeam G.E G.Q true)) →
      (ContinuousAt (rail false) y ∧ ContinuousAt (rail true) y ∧
        rail false y<χ y ∧ χ y<rail true y) →
      (∀ tip, (G.E tip).ρ < ‖A.point s-(G.E tip).chart.tip‖) →
      A.point s∈U →
      let w := A.point s
      let orient := d8StoppedContourOrientation circle
        (fun _ => d8StoppedLipParent_direction) src.1
      let ell := upperVerticalGConstant a₀ u h R lam ε
      let H := firstModeStoppedH G q p a₀ b₀ u h R lam d ε (ε^8) χ c ell
      let Raw := firstModeLipRawRow q p a₀ b₀ u h R lam d ε χ c ell
      let tagW := if right then some false else none
      let tagE := if right then none else some true
      let Δ := firstModeLensDelta (q:ℝ) a₀ b₀ d χ w
        (phaseWithRoot a₀ u h R lam ε w (curvedRoot a₀ b₀ χ w))
      Raw tagW w = d8RowMul (Raw tagE w) (1+Δ) ∧
      ∀ k : Fin 2,
        Tendsto (fun v => (H (openedLipPhysicalNormal w (A.tangent s) orient v)).ofLp k)
          (𝓝[>] (0:ℝ)) (𝓝 ((Raw tagW w).ofLp k)) ∧
        Tendsto (fun v => (H (openedLipPhysicalNormal w (A.tangent s) (-orient) v)).ofLp k)
          (𝓝[>] (0:ℝ)) (𝓝 ((Raw tagE w).ofLp k)) := by
  intro src A y T hs hy rows ord frag rail hRegular hRails hDisk hTube w orient ell H Raw tagW tagE Δ
  obtain ⟨j,l,r,hlabel,hRow,hSupp,hLR,hsI,hPt,hJet,hVel,hSlope,hDX⟩ :=
    firstMode_native_middle_point_data_of_sorted_atlas G right splice child B D b₀ χ hs hy rows ord frag
  change A.point s = cartPoint ((rows (ord j).1).X (ord j).2 y) y at hPt
  let X : Fin 3 → ℝ → ℝ := fun _ => (rows (ord j).1).X (ord j).2
  let label : Fin 1 → D8AugmentedHeightParent G.E G.N G.R := fun _ => Sum.inl src
  have hRow' (t : ℝ) (ht : t∈Ioo lo hi) :
      cartPoint (X (0 : Fin 1).castSucc.succ t) t∈T (label 0) := by
    have hh := hRow t ht
    rw [hlabel] at hh
    exact hh
  have hDisk' (tip : Bool) :
      (G.E tip).ρ < ‖cartPoint (X (0 : Fin 1).castSucc.succ y) y-(G.E tip).chart.tip‖ := by
    change (G.E tip).ρ < ‖cartPoint ((rows (ord j).1).X (ord j).2 y) y-(G.E tip).chart.tip‖
    rw [← hPt]
    exact hDisk tip
  have hTube' : cartPoint (X (0 : Fin 1).castSucc.succ y) y∈U := by
    change cartPoint ((rows (ord j).1).X (ord j).2 y) y∈U
    rw [← hPt]
    exact hTube
  exact firstMode_native_middle_normal_probes_at_point (h:=h) (R:=R) (lam:=lam)
    G D c HS hd hu hI right splice child B circle ((rows (ord j).1).X₁ (ord j).2)
    hLR N MD hGraph X label 0 rfl hy.1 hy.2 hRow'
    hRegular hRails hDisk' hTube' hSupp ⟨hsI,hPt,hJet,hVel,hSlope,hDX⟩

end
end Nuttall.DeficitII
