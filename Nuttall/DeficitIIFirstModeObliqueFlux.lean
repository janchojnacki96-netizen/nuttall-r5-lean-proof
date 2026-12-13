import Nuttall.DeficitIIFirstModeAiryObliqueGerm
import Nuttall.DeficitIActualSortedStrictFaceAvoidsInternalOblique
import Nuttall.DeficitICauchyPhysicalTrimmedFaceCompletion
import Nuttall.DeficitICauchyFiniteFaceFlux
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Filter Metric MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LowerEndpointGraph
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoPhysicalTube
open Nuttall.DeficitI.PhysicalCutClearance

open scoped Topology Matrix BigOperators Interval

open scoped Classical

noncomputable section

set_option autoImplicit false

/-- Both genuine ordinary banks of ONE sorted edge.
    The value of H on the edge is not prescribed. -/
def B19cCommonBanks
    {n : ℕ} (H : ℂ → ℂ)
    (X : Fin (n+2) → ℝ → ℝ)
    (i : Fin n) (α β : ℝ) : Prop :=
  let mid := i.castSucc.succ
  ∀ y ∈ Icc α β, ∃ v : ℂ,
    Tendsto H
      (𝓝[{z : ℂ | z.re < X mid z.im}]
        (cartPoint (X mid y) y)) (𝓝 v) ∧
    Tendsto H
      (𝓝[{z : ℂ | X mid z.im < z.re}]
        (cartPoint (X mid y) y)) (𝓝 v)

set_option maxHeartbeats 2600000 in
/-- B19b -> actual sorted ordinary banks.

    The same physical family E/N/R and the
    same inverse chart are retained. -/
theorem firstMode_upperOblique_sorted_common_banks
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K r : ℝ}
    {χ : ℝ → ℝ} {W : Set ℂ}
    {Lc : Bool → ℂ → ℂ}
    {dlo dhi : Bool → ℝ}
    {F₁ F₂ : ℂ → ℂ}
    (D : ∀ tip,
      PhysicalEndpointInverseCertificate
        (G.E tip).chart.tip (Lc tip)
        G.Q.R G.Q.S (dlo tip) (dhi tip) G.Q.K)
    (C : Chart G.Q (cartPoint a b)
      (G.F true) F₁ F₂
      (D true).Z (D true).Z₁ 1)
    (c : Fin p → ℂ) (ell : ℂ) (k : Fin 2)
    (hq : 0 < q) (hd : 0 < d) (hu : 0 < u)
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d)
      (physicalCutTube (curvedCut b χ) r)
      (firstModeLogDomain d) W)
    (hI : Integrable
      (firstModeSourceDensity q p a b d ε χ c))
    (hTip : (G.E true).chart.tip = cartPoint a b)
    (hRad : ∀ tip : Bool, (G.E tip).ρ = ε^8)
    (hTube : ε^8 ≤ r)
    (hdhi : 0 < dhi true)
    (hC₁ : 2*dhi true ≤ G.Q.C₁)
    (hRho : (G.E true).ρ ≤ G.Q.R)
    (hChartId : ∀ z,
      G.F true z =
        Lc true (z-(G.E true).chart.tip))
    (hBranch :
      ∀ l ∈ closedBall (0:ℂ) G.Q.S ∩ slitPlane,
        phaseWithRoot a u h R lam ε
          ((D true).Z l)
          (curvedRoot a b χ ((D true).Z l)) =
            -(4/3:ℂ)*l^(3/2:ℂ))
    {n : ℕ}
    (X : Fin (n+2) → ℝ → ℝ)
    (i : Fin n)
    {lo hi α β : ℝ}
    (hα : lo < α) (hβ : β < hi)
    (hCont : ∀ e, ContinuousOn (X e) (Ioo lo hi))
    (hOrd : ∀ y ∈ Ioo lo hi,
      StrictMono (fun e => X e y))
    (hFib :
      ∀ z ∈ ⋃ j, d8AugmentedHeightParentCarrier
        G.E G.N G.R D G.Q.C₁ b χ j,
        z.im ∈ Ioo lo hi →
          ∃ e, z.re = X e z.im)
    (hPoint : ∀ y ∈ Icc α β,
      let w := cartPoint (X i.castSucc.succ y) y
      w ∈ ball (cartPoint a b) G.Q.R ∧
      G.F true w ∈ ball (0:ℂ) G.Q.S ∧
      ‖w-(G.E true).chart.tip‖ < (G.E true).ρ ∧
      (G.E false).ρ < ‖w-(G.E false).chart.tip‖ ∧
      w ∉ range (physicalMomentPoint a b χ) ∧
      w.im ≠ 0 ∧
      0 < (G.F true w).im ∧
      (G.F true w).arg = 2*Real.pi/3) :
    B19cCommonBanks
      (fun z => (firstModeStoppedH
        G q p a b u h R lam d ε (ε^8)
        χ c ell z).ofLp k)
      X i α β := by

  classical

  let H := fun z => (firstModeStoppedH
    G q p a b u h R lam d ε (ε^8)
    χ c ell z).ofLp k

  let mid := i.castSucc.succ

  change B19cCommonBanks H X i α β
  intro y hy

  let w := cartPoint (X mid y) y

  obtain ⟨hw,hModel,hIn,hOther,hSrc,hIm,hMi,hAngle⟩ :=
    hPoint y hy

  obtain ⟨A,hA,hEq⟩ :=
    firstModeStoppedH_upperOblique_common_germ
      G C c ell hq hd hu HS hI hTip hRad hTube
      hw hModel hIn hOther hSrc hIm hMi hBranch

  have hy' : w.im ∈ Ioo lo hi := by
    rw [show w.im = y from cartPoint_im _ _]
    exact ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩

  have hw' : w.re = X mid w.im := by
    simp only [w,cartPoint_re,cartPoint_im]

  have hS : 0 ≤ G.Q.S :=
    (G.Q.t₀_pos.trans
      (G.Q.t₀_lt_t₁.trans G.Q.t₁_lt_S)).le

  have hFc :=
    (C.forward w (ball_subset_closedBall hw)).1.continuousAt

  have hDiskN : ∀ᶠ z in 𝓝 w,
      ‖z-(G.E true).chart.tip‖ < (G.E true).ρ :=
    ((show Continuous (fun z : ℂ => ‖z-(G.E true).chart.tip‖) by fun_prop).continuousAt.tendsto).eventually
        (Iio_mem_nhds hIn)

  have hModelN : ∀ᶠ z in 𝓝 w,
      G.F true z ∈ ball (0:ℂ) G.Q.S :=
    hFc.tendsto.eventually
      (isOpen_ball.mem_nhds hModel)

  have hGuard : ∀ᶠ z in 𝓝 w,
      z ∈ closedBall (G.E true).chart.tip (G.E true).ρ ∧
      G.F true z ∈ closedBall (0:ℂ) G.Q.S ∧
      G.F true z = Lc true (z-(G.E true).chart.tip) := by
    filter_upwards [hDiskN,hModelN] with z hz hm
    exact ⟨mem_closedBall.mpr
      (by simpa only [dist_eq_norm] using hz.le),
      ball_subset_closedBall hm,hChartId z⟩

  let side (west : Bool) : Set ℂ :=
    {z | if west then z.re < X mid z.im
      else X mid z.im < z.re}

  have hBank (west : Bool) :
      Tendsto H (𝓝[side west] w) (𝓝 (A w k)) := by

    have hOff :
        ∀ᶠ z in 𝓝[side west] w,
          (G.F true z).arg ≠ 2*Real.pi/3 := by
      simpa only [side,if_true] using
        actual_sorted_strict_face_eventually_avoids_chart_oblique
          G.E G.F G.N G.R D G.Q.C₁ b χ
          true true west X mid hy' hw'
          hCont hOrd hdhi hC₁ hRho hS hFib hGuard

    have hAgree :
        (fun z => A z k) =ᶠ[𝓝[side west] w] H := by
      filter_upwards [
        hOff,
        hEq.filter_mono
          (nhdsWithin_le_nhds (s := side west))]
        with z hz he
      exact (congrFun (he.2 hz) k).symm

    exact ((hA k).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' hAgree

  exact ⟨A w k,
    by simpa only [side,if_true] using hBank true,
    by simpa only [side,Bool.false_eq_true,if_false]
      using hBank false⟩

/-- The selected artificial edge contributes zero
    to the weighted boundary sum of the actual band.

    Other face completions are deliberately left
    as separate receipts. -/
theorem b19c_trimmed_band_flux_without_edge
    {n : ℕ}
    (X X₁ X₂ : Fin (n+2) → ℝ → ℝ)
    (H : ℂ → ℂ) (i : Fin n) (pole : ℂ)
    {α β : ℝ} (hαβ : α < β)
    (hD : ∀ e y, y ∈ Icc α β →
      HasDerivAt (X e) (X₁ e y) y)
    (hC : ∀ e, ContinuousOn (X₁ e) (Icc α β))
    (hD₂ : ∀ e y, y ∈ Ioo α β →
      HasDerivAt (X₁ e) (X₂ e y) y)
    (hOrd : ∀ y ∈ Icc α β,
      StrictMono (fun e => X e y))
    (hBanks : B19cCommonBanks H X i α β)
    (htop : pole.im ≠ β)
    (hbottom : pole.im ≠ α)
    (hEdge : ∀ e, pole.re ≠ X e pole.im) :
    let F := fun j : Fin (n+1) =>
      extendFrom (physicalHorizontalStripFace X α β j) H
    let W := fun j z => F j z/(z-pole)
    let B := fun j : Fin (n+1) =>
      graphHorizontal (W j) α
        (X j.castSucc α) (X j.succ α)
    let T := fun j : Fin (n+1) =>
      graphHorizontal (W j) β
        (X j.castSucc β) (X j.succ β)
    let L := fun j : Fin (n+1) =>
      graphUpward (W j) α β
        (X j.castSucc) (X₁ j.castSucc)
    let R := fun j : Fin (n+1) =>
      graphUpward (W j) α β
        (X j.succ) (X₁ j.succ)
    (∀ j, ContinuousOn (F j)
      (physicalClosedHorizontalStripFace X α β j)) →
    (∀ j, DifferentiableOn ℂ (F j)
      (physicalHorizontalStripFace X α β j)) →
    (∀ j, EqOn (F j) H
      (physicalHorizontalStripFace X α β j)) →
    R i.castSucc - L i.succ = 0 ∧
    (∑ j : Fin (n+1),
      if pole ∈ physicalHorizontalStripFace X α β j
      then (2*(Real.pi:ℂ)*I)*H pole
      else 0) =
      (∑ j, B j) - (∑ j, T j) +
      R (Fin.last n) - L 0 +
      ∑ j : Fin n,
        if j=i then 0 else R j.castSucc-L j.succ := by

  classical
  intro F W B T L R hClosed hOpen hSame

  let mid := i.castSucc.succ

  have hMid : mid = i.succ.castSucc := Fin.ext rfl

  have hX (e : Fin (n+2)) :
      ContinuousOn (X e) (Icc α β) :=
    fun y hy => (hD e y hy).continuousAt.continuousWithinAt

  have hWidth (j : Fin (n+1)) (y : ℝ)
      (hy : y ∈ Icc α β) :
      X j.castSucc y < X j.succ y :=
    hOrd y hy (by
      change j.val < j.val+1
      omega)

  have hClosure (j : Fin (n+1)) :=
    physical_closed_band_face_subset_closure
      X hαβ j (hX _) (hX _) (hWidth j)

  -- Recover BOTH completed face values
  -- exclusively from their strict-bank limits.

  have hEqBank (y : ℝ) (hy : y ∈ Icc α β) :
      F i.castSucc (cartPoint (X mid y) y) =
      F i.succ (cartPoint (X mid y) y) := by

    obtain ⟨v,hW,hE⟩ := hBanks y hy

    let P := cartPoint (X mid y) y

    have hWcl :
        P ∈ physicalClosedHorizontalStripFace
          X α β i.castSucc := by
      change P.im ∈ Icc α β ∧
        P.re ∈ Icc
          (X i.castSucc.castSucc P.im) (X mid P.im)
      simp only [P,cartPoint_re,cartPoint_im]
      exact ⟨hy,⟨(hOrd y hy).monotone
        (by change i.val ≤ i.val+1; omega),le_rfl⟩⟩

    have hEcl :
        P ∈ physicalClosedHorizontalStripFace
          X α β i.succ := by
      change P.im ∈ Icc α β ∧
        P.re ∈ Icc
          (X i.succ.castSucc P.im) (X i.succ.succ P.im)
      simp only [P,cartPoint_re,cartPoint_im,←hMid]
      exact ⟨hy,⟨le_rfl,(hOrd y hy).monotone
        (by change i.val+1 ≤ i.val+2; omega)⟩⟩

    have hWU :
        physicalHorizontalStripFace X α β i.castSucc ⊆
          {z : ℂ | z.re < X mid z.im} :=
      fun z hz => hz.2.2

    have hEV :
        physicalHorizontalStripFace X α β i.succ ⊆
          {z : ℂ | X mid z.im < z.re} := by
      intro z hz
      change X mid z.im < z.re
      rw [hMid]
      exact hz.2.1

    have h₁ := extendFrom_eq (hClosure _ hWcl)
      (hW.mono_left (nhdsWithin_mono _ hWU))

    have h₂ := extendFrom_eq (hClosure _ hEcl)
      (hE.mono_left (nhdsWithin_mono _ hEV))

    exact h₁.trans h₂.symm

  -- Same physical graph, same tangent and
  -- same Cauchy denominator.

  have hZero : R i.castSucc-L i.succ = 0 := by
    change
      graphUpward (W i.castSucc) α β (X mid) (X₁ mid) -
      graphUpward (W i.succ) α β
        (X i.succ.castSucc) (X₁ i.succ.castSucc) = 0
    rw [←hMid]
    apply sub_eq_zero.mpr
    unfold graphUpward
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : y ∈ Icc α β := by
      simpa only [uIcc_of_le hαβ.le] using hy
    have he := hEqBank y hy'
    have hP : cartPoint (X mid y) y =
        (X mid y:ℂ)+(y:ℂ)*I := by
      unfold cartPoint
      ring
    rw [hP] at he
    simp only [W,he]

  -- Reuse the audited per-face Cauchy theorem.

  have hFlux :=
    physical_closed_height_band_face_weighted_flux
      hαβ.le X X₁ X₂ F pole
      hD hC hD₂ hOrd hClosed hOpen
      htop hbottom hEdge

  have hPer (j : Fin (n+1)) :
      physicalClosedBandFaceWeightedFlux X X₁ α β F pole j =
        if pole ∈ physicalHorizontalStripFace X α β j
        then (2*(Real.pi:ℂ)*I)*H pole else 0 := by
    by_cases hj : pole ∈ physicalHorizontalStripFace X α β j
    · rw [if_pos hj,(hFlux j).1 hj,hSame j hj]
    · rw [if_neg hj,(hFlux j).2 hj]

  have hLR :
      (∑ j, R j)-(∑ j, L j) =
        R (Fin.last n)-L 0+
          ∑ j : Fin n, (R j.castSucc-L j.succ) := by
    rw [Fin.sum_univ_castSucc R,
      Fin.sum_univ_succ L,Finset.sum_sub_distrib]
    ring

  have hErase :
      (∑ j : Fin n, (R j.castSucc-L j.succ)) =
        ∑ j : Fin n,
          if j=i then 0 else R j.castSucc-L j.succ := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j=i
    · subst j
      simpa using hZero
    · rw [if_neg hj]

  refine ⟨hZero,?_⟩

  calc
    _ = ∑ j : Fin (n+1),
        physicalClosedBandFaceWeightedFlux
          X X₁ α β F pole j :=
      Finset.sum_congr rfl (fun j _ => (hPer j).symm)
    _ = (∑ j, B j)-(∑ j, T j)+
          ((∑ j, R j)-(∑ j, L j)) := by
      change (∑ j, (B j-T j+R j-L j)) = _
      simp only [Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      ring
    _ = _ := by rw [hLR,hErase]; ring

/-- Cancel an artificial horizontal cut INSIDE
    the same regular band and ordered family.

    No equality is required at graph crossings. -/
theorem b19c_same_band_horizontal_slice_cancel
    {n : ℕ}
    (X : Fin (n+2) → ℝ → ℝ)
    (H : ℂ → ℂ) (pole : ℂ)
    {α γ β : ℝ}
    (hαγ : α < γ) (hγβ : γ < β)
    (hX : ∀ e, ContinuousOn (X e) (Icc α β))
    (hOrd : ∀ y ∈ Icc α β,
      StrictMono (fun e => X e y))
    (hLoc : ∀ j : Fin (n+1), ∀ t,
      t ∈ Ioo (X j.castSucc γ) (X j.succ γ) →
        ContinuousAt H (cartPoint t γ))
    (hI : ∀ j : Fin (n+1),
      IntervalIntegrable
        (fun t => H (cartPoint t γ)/(cartPoint t γ-pole))
        volume (X j.castSucc γ) (X j.succ γ)) :
    let F := fun l r (j : Fin (n+1)) =>
      extendFrom (physicalHorizontalStripFace X l r j) H
    (∑ j, graphHorizontal
      (fun z => F γ β j z/(z-pole)) γ
      (X j.castSucc γ) (X j.succ γ)) -
    (∑ j, graphHorizontal
      (fun z => F α γ j z/(z-pole)) γ
      (X j.castSucc γ) (X j.succ γ)) = 0 := by

  classical
  intro F

  have hγ : γ ∈ Icc α β := ⟨hαγ.le,hγβ.le⟩

  have hOne (j : Fin (n+1)) :
      graphHorizontal
        (fun z => F γ β j z/(z-pole)) γ
        (X j.castSucc γ) (X j.succ γ) =
      graphHorizontal
        (fun z => F α γ j z/(z-pole)) γ
        (X j.castSucc γ) (X j.succ γ) := by

    let l := X j.castSucc γ
    let r := X j.succ γ
    let f := fun t : ℝ =>
      H (cartPoint t γ)/(cartPoint t γ-pole)

    have hlr : l < r :=
      hOrd γ hγ (by
        change j.val < j.val+1
        omega)

    have hWidth (y : ℝ) (hy : y ∈ Icc α β) :
        X j.castSucc y < X j.succ y :=
      hOrd y hy (by change j.val < j.val+1; omega)

    have hValues (t : ℝ) (ht : t ∈ Ioo l r) :
        F α γ j (cartPoint t γ) = H (cartPoint t γ) ∧
        F γ β j (cartPoint t γ) = H (cartPoint t γ) := by

      have hLower :
          cartPoint t γ ∈
            physicalClosedHorizontalStripFace X α γ j := by
        simpa only [physicalClosedHorizontalStripFace,
          mem_setOf_eq,cartPoint_re,cartPoint_im] using
          And.intro
            (show γ ∈ Icc α γ from ⟨hαγ.le,le_rfl⟩)
            (Ioo_subset_Icc_self ht)

      have hUpper :
          cartPoint t γ ∈
            physicalClosedHorizontalStripFace X γ β j := by
        simpa only [physicalClosedHorizontalStripFace,
          mem_setOf_eq,cartPoint_re,cartPoint_im] using
          And.intro
            (show γ ∈ Icc γ β from ⟨le_rfl,hγβ.le⟩)
            (Ioo_subset_Icc_self ht)

      have hLsub : Icc α γ ⊆ Icc α β :=
        Icc_subset_Icc le_rfl hγβ.le

      have hUsub : Icc γ β ⊆ Icc α β :=
        Icc_subset_Icc hαγ.le le_rfl

      have hLcl :=
        physical_closed_band_face_subset_closure
          X hαγ j ((hX _).mono hLsub)
          ((hX _).mono hLsub)
          (fun y hy => hWidth y (hLsub hy)) hLower

      have hUcl :=
        physical_closed_band_face_subset_closure
          X hγβ j ((hX _).mono hUsub)
          ((hX _).mono hUsub)
          (fun y hy => hWidth y (hUsub hy)) hUpper

      exact ⟨extendFrom_eq hLcl
        (hLoc j t ht).continuousWithinAt,
        extendFrom_eq hUcl
          (hLoc j t ht).continuousWithinAt⟩

    -- The right graph intersection has zero
    -- one-dimensional Lebesgue measure.

    have hOff : ∀ᵐ t : ℝ ∂volume, t ≠ r := by
      rw [ae_iff]
      have he : {t : ℝ | ¬ t ≠ r} = {r} := by
        ext t
        simp
      rw [he,measure_singleton]

    let x := fun s : ℕ => if s=0 then l else r

    let T := fun (_ : ℕ) t =>
      F α γ j (cartPoint t γ)/(cartPoint t γ-pole)

    let B := fun (_ : ℕ) t =>
      F γ β j (cartPoint t γ)/(cartPoint t γ-pole)

    have hCommon :
        ∀ᵐ t : ℝ ∂volume, t ∈ uIoc l r →
          T 0 t=f t ∧ B 0 t=f t := by
      filter_upwards [hOff] with t hn ht
      have ht' : t ∈ Ioc l r := by
        simpa only [uIoc_of_le hlr.le] using ht
      obtain ⟨hL,hU⟩ := hValues t
        ⟨ht'.1,lt_of_le_of_ne ht'.2 hn⟩
      exact ⟨congrArg
        (fun v : ℂ => v/(cartPoint t γ-pole)) hL,
        congrArg
          (fun v : ℂ => v/(cartPoint t γ-pole)) hU⟩

    have hx : ∀ s < 1,
        IntervalIntegrable f volume (x s) (x (s+1)) := by
      intro s hs
      have he : s=0 := by omega
      subst s
      simpa [x,l,r,f] using hI j

    have ht : ∀ s < 1, ∀ᵐ t : ℝ ∂volume,
        t ∈ uIoc (x s) (x (s+1)) → T s t=f t := by
      intro s hs
      have he : s=0 := by omega
      subst s
      filter_upwards [hCommon] with t hh hmem
      exact (hh (by simpa [x] using hmem)).1

    have hb : ∀ s < 1, ∀ᵐ t : ℝ ∂volume,
        t ∈ uIoc (x s) (x (s+1)) → B s t=f t := by
      intro s hs
      have he : s=0 := by omega
      subst s
      filter_upwards [hCommon] with t hh hmem
      exact (hh (by simpa [x] using hmem)).2

    have hCancel :=
      graphFlux_artificial_slice_cancel
        f x x 1 1 T B rfl rfl hx hx ht hb

    have hCart (t : ℝ) :
        cartPoint t γ = (t:ℂ)+(γ:ℂ)*I := by
      unfold cartPoint
      ring

    apply sub_eq_zero.mp
    simpa [x,T,B,l,r,graphHorizontal,hCart] using hCancel

  apply sub_eq_zero.mpr
  exact Finset.sum_congr rfl (fun j _ => hOne j)

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.firstMode_upperOblique_sorted_common_banks

#print axioms Nuttall.DeficitII.b19c_trimmed_band_flux_without_edge

#print axioms Nuttall.DeficitII.b19c_same_band_horizontal_slice_cancel
