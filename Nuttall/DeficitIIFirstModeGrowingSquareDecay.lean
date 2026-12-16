import Nuttall.DeficitIIFirstModeNormalizedDecay
import Nuttall.DeficitIIFirstModeStoppedRow
import Nuttall.DeficitIActualStoppedHGrowingSquareFlux
import Nuttall.DeficitISzegoLocalInfinity

namespace Nuttall.DeficitII

open Complex Set Filter Metric Bornology MeasureTheory
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation
open Nuttall.DeficitI.CurvedRoot
open Nuttall.DeficitI.LensCommonCollar
open Nuttall.DeficitI.LensHorizontalOverlap
open Nuttall.DeficitI.PhysicalCutClearance
open Nuttall.DeficitI.SzegoLocalTubeBound
open Nuttall.DeficitI.SzegoLocalInfinity

open scoped Topology Matrix Interval

noncomputable section

set_option autoImplicit false

private theorem firstMode_cocompact_eventually_norm_ge (r : ℝ) :
    ∀ᶠ z : ℂ in cocompact ℂ, r ≤ ‖z‖ := by
  have h : (closedBall (0 : ℂ) r)ᶜ ∈ cocompact ℂ :=
    (isCompact_closedBall (0 : ℂ) r).compl_mem_cocompact
  filter_upwards [h] with z hz
  have h' : z ∉ closedBall (0 : ℂ) r := hz
  rw [Metric.mem_closedBall, dist_zero_right] at h'
  exact (lt_of_not_ge h').le

set_option maxHeartbeats 2600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Uniform far-field decay of the SAME literal
    first-mode stopped row.

    The normalized decay is the existing B11/D7
    receipt. No representation is assumed. -/
theorem firstModeStoppedH_decay_cocompact
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε Xr L η B K δ Kmax : ℝ}
    {χ : ℝ → ℝ} {U V W : Set ℂ}
    (c : Fin p → ℂ) (ell : ℂ)
    (F₁ F₂ Z₁ : Bool → ℂ → ℂ)
    (C : ∀ tip : Bool,
      Chart G.Q (G.E tip).chart.tip
        (G.F tip) (F₁ tip) (F₂ tip)
        (G.E tip).chart.Z (Z₁ tip)
        (sideSign tip))
    (hρ : 0 < ε^8)
    (hSmall : 2*G.Q.c₁ ≤ G.Q.C₁)
    (hAxis : ∀ (tip : Bool) t,
      t ∈ Icc 0 G.Q.S →
        (G.E tip).chart.Z (-(t:ℂ)) ∈
          curvedCut b χ)
    (HK : PhysicalCutGeometry
      a δ Kmax (curvedCut b χ))
    (HS : SzegoLocalTubeData
      a b Xr L η B K χ (deriv χ)
      (firstModeLog d) U V W)
    (hMid :
      ∀ y ∈ Icc
        (d8ActualStoppedLensSeam G.E G.Q false)
        (d8ActualStoppedLensSeam G.E G.Q true),
        y ∈ Icc (-b) b ∧
        ∀ bank : Bool,
          |d8ActualStoppedLensMiddleAbscissa
            G.E G.Q (ε^8) χ bank y-χ y| ≤
              (max (G.Q.c₁/G.Q.m) 1)*ε^8)
    (hNormalized :
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ᶠ z : ℂ in cocompact ℂ,
          z ∉ range (physicalMomentPoint a b χ) →
          ‖(firstModeNormalizedRow
            q p a b u h R lam d ε χ c ell z).1‖
              ≤ C₀/‖z‖ ∧
          ‖(firstModeNormalizedRow
            q p a b u h R lam d ε χ c ell z).2‖
              ≤ C₀/‖z‖) :
    ∃ C₀ ≥ 0,
      ∀ᶠ z : ℂ in cocompact ℂ,
        z ∉ range (physicalMomentPoint a b χ) →
        ∀ j : Fin 2,
          ‖(firstModeStoppedH
            G q p a b u h R lam d ε (ε^8)
            χ c ell z).ofLp j‖ ≤ C₀/‖z‖ := by

  classical

  obtain ⟨C₀,hC₀,hU⟩ := hNormalized

  let Λ := max 1
    (max (G.Q.V*(2*G.Q.C₁)) (G.Q.c₁/G.Q.m))

  let tag := d8ActualStoppedOuterLensLabel
    G.E G.Q (ε^8) G.F χ

  let N := firstModeOuterModelInv a b d χ

  let H := firstModeStoppedH
    G q p a b u h R lam d ε (ε^8) χ c ell

  -- Geometry only: active outer labels stay
  -- within a bounded tube of the actual cut.

  have hAct :=
    actual_stopped_outer_activeLabel_infDist_le
      G.E G.Q G.F F₁ F₂ Z₁ C
      hρ hSmall hAxis hMid

  have hD (tip : Bool) :
      ∀ᶠ z : ℂ in cocompact ℂ,
        (G.E tip).ρ ≤ ‖z-(G.E tip).chart.tip‖ := by

    filter_upwards [
      firstMode_cocompact_eventually_norm_ge
        ((G.E tip).ρ+‖(G.E tip).chart.tip‖)]
      with z hz

    have hv :=
      norm_add_le
        (z-(G.E tip).chart.tip)
        (G.E tip).chart.tip

    rw [sub_add_cancel] at hv
    linarith only [hv,hz]

  have hNone :
      H =ᶠ[cocompact ℂ]
        firstModeLipRawRow
          q p a b u h R lam d ε χ c ell none := by

    filter_upwards [
      hD false,hD true,
      firstMode_cocompact_eventually_norm_ge
        (Kmax+Λ*ε^8+1)]
      with z hzL hzU hzK

    have hDist :
        Λ*ε^8+1 ≤ infDist z (curvedCut b χ) := by
      apply (Metric.le_infDist HK.nonempty).2
      intro k hk

      have hkB := (HK.pointwise k hk).2.2
      have hv := norm_add_le (z-k) k
      rw [sub_add_cancel] at hv
      rw [dist_eq_norm]
      linarith only [hzK,hkB,hv]

    have ht : tag z=none := by
      by_contra hn
      have hh : infDist z (curvedCut b χ) ≤
          Λ*ε^8 :=
        hAct z hn
      linarith only [hh,hDist]

    have hOut (tip : Bool) :
        (G.E tip).ρ ≤ ‖z-(G.E tip).chart.tip‖ := by
      cases tip
      · exact hzL
      · exact hzU

    have hRaw :=
      firstModeStoppedH_outer G
        q p a b u h R lam d ε (ε^8)
        χ c ell hOut

    change H z =
      firstModeLipRawRow
        q p a b u h R lam d ε χ c ell
        (tag z) z at hRaw

    rw [hRaw,ht]

  -- The actual signed Szego inverse tends to I.

  have hN :
      Tendsto N (cocompact ℂ) (𝓝 1) :=
    (localOuterModel_and_inverse_tendsto_one HS).2

  have hEntry (i j : Fin 2) :
      ∀ᶠ z : ℂ in cocompact ℂ,
        ‖N z i j‖ ≤ 2 := by

    let e : ℂ :=
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j

    have he :
        Tendsto (fun z => N z i j)
          (cocompact ℂ) (𝓝 e) :=
      tendsto_pi_nhds.mp
        (tendsto_pi_nhds.mp hN i) j

    have he₁ : ‖e‖ ≤ 1 := by
      fin_cases i <;> fin_cases j <;>
        simp [e,Matrix.one_apply]

    have hNear :
        ∀ᶠ z : ℂ in cocompact ℂ,
          ‖N z i j-e‖ < 1 := by
      simpa only [mem_ball,dist_eq_norm] using
        he.eventually
          (ball_mem_nhds e
            (by norm_num : (0:ℝ)<1))

    filter_upwards [hNear] with z hz

    calc
      ‖N z i j‖ ≤ ‖N z i j-e‖+‖e‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (N z i j-e) e
      _ ≤ 2 := by linarith only [hz,he₁]

  refine ⟨4*C₀,by positivity,?_⟩

  filter_upwards [
    hU,hNone,
    hEntry 0 0,hEntry 0 1,
    hEntry 1 0,hEntry 1 1]
    with z hzU hzN h00 h01 h10 h11

  intro hzOff j

  obtain ⟨h₁,h₂⟩ := hzU hzOff

  let Urow :=
    firstModeNormalizedRow
      q p a b u h R lam d ε χ c ell z

  have hProd (x y : ℂ)
      (hx : ‖x‖≤2) (hy : ‖y‖≤2) :
      ‖Urow.1*x+Urow.2*y‖≤4*C₀/‖z‖ := by

    calc
      _ ≤ ‖Urow.1‖*‖x‖+
          ‖Urow.2‖*‖y‖ := by
        simpa only [norm_mul] using
          norm_add_le (Urow.1*x) (Urow.2*y)

      _ ≤ (C₀/‖z‖)*2+(C₀/‖z‖)*2 :=
        add_le_add
          (mul_le_mul h₁ hx (norm_nonneg _)
            (div_nonneg hC₀ (norm_nonneg _)))
          (mul_le_mul h₂ hy (norm_nonneg _)
            (div_nonneg hC₀ (norm_nonneg _)))

      _ = _ := by ring

  have hCoord :=
    firstModeLipRawRow_none_coordinates
      q p a b u h R lam d ε χ c ell z

  have h0 :
      (firstModeLipRawRow
        q p a b u h R lam d ε
        χ c ell none z).ofLp 0 =
      Urow.1*N z 0 0+Urow.2*N z 1 0 :=
    congrArg Prod.fst hCoord

  have h1 :
      (firstModeLipRawRow
        q p a b u h R lam d ε
        χ c ell none z).ofLp 1 =
      Urow.1*N z 0 1+Urow.2*N z 1 1 :=
    congrArg Prod.snd hCoord

  change ‖(H z).ofLp j‖ ≤ 4*C₀/‖z‖
  rw [hzN]

  fin_cases j
  · change ‖(firstModeLipRawRow q p a b u h R lam d ε χ c ell none z).ofLp 0‖ ≤ _
    rw [h0]
    exact hProd _ _ h00 h10
  · change ‖(firstModeLipRawRow q p a b u h R lam d ε χ c ell none z).ofLp 1‖ ≤ _
    rw [h1]
    exact hProd _ _ h01 h11

set_option maxHeartbeats 1800000 in
/-- Each face's length compensates for the Cauchy denominator.
Uniform off-source smallness of the numerator suffices; no rate
in the exterior radius is needed. The null horizontal intersection
with the moment contour is not presumed empty. -/
theorem firstMode_outer_square_edge_bounds
    {a b δ Kmax : ℝ} {χ : ℝ → ℝ} (H : ℂ → ℂ) (pole : ℂ) (B : ℝ)
    (HK : PhysicalCutGeometry a δ Kmax (curvedCut b χ))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hFar : ∀ᶠ z : ℂ in cocompact ℂ,
      z ∉ range (physicalMomentPoint a b χ) → ‖H z‖ ≤ B) :
    let k := fun z : ℂ => H z/(z-pole)
    ∀ᶠ T : ℝ in atTop,
      (∀ᵐ x ∂volume, x∈Ι (-T) T → ‖k (cartPoint x (-T))‖≤2*B/T) ∧
      (∀ᵐ y ∂volume, y∈Ι (-T) T → ‖k (cartPoint T y)*I‖≤2*B/T) ∧
      (∀ᵐ x ∂volume, x∈Ι (-T) T → ‖k (cartPoint x T)‖≤2*B/T) ∧
      (∀ᵐ y ∂volume, y∈Ι (-T) T → ‖k (cartPoint (-T) y)*I‖≤2*B/T) := by
  intro k
  rw [←Metric.cobounded_eq_cocompact] at hFar

  obtain ⟨r₀,_,hFar⟩ :=
    (Metric.hasBasis_cobounded_compl_ball
      (0:ℂ)).eventually_iff.mp hFar

  filter_upwards [
    eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop r₀,
    eventually_ge_atTop (Kmax+1),
    eventually_ge_atTop (|a|+1),
    eventually_ge_atTop (2*‖pole‖)]
    with T hT hr hCut hRay hPole

  have hTp : 0<T := zero_lt_one.trans_le hT

  have hWeight (z : ℂ)
      (hz : T≤‖z‖)
      (hOff :
        z ∉ range (physicalMomentPoint a b χ)) :
      ‖k z‖≤2*B/T := by

    have hzLarge : z ∈ (ball (0:ℂ) r₀)ᶜ := by
      rw [mem_compl_iff,mem_ball,
        dist_zero_right,not_lt]
      exact hr.trans hz

    have hH := hFar hzLarge hOff

    have hDen : T/2≤‖z-pole‖ := by
      have hh := norm_add_le (z-pole) pole
      rw [sub_add_cancel] at hh
      linarith only [hh,hz,hPole]

    have hT₂ : 0<T/2 :=
      div_pos hTp (by norm_num)

    change ‖H z/(z-pole)‖ ≤ 2*B/T
    rw [norm_div]
    calc
      _ ≤ ‖H z‖/(T/2) := div_le_div_of_nonneg_left (norm_nonneg _) hT₂ hDen
      _ ≤ B/(T/2) := div_le_div_of_nonneg_right hH hT₂.le
      _ = _ := by field_simp [hTp.ne'] <;> ring

  -- Horizontal sides: the source fibre
  -- is a proved null set, not a pointwise guard.

  have hHori (t : ℝ) (ht : |t|=T) :
      ∀ᵐ x ∂volume, x∈Ι (-T) T → ‖k (cartPoint x t)‖≤2*B/T := by

    have hh :
        ∀ᵐ x : ℝ ∂volume,
          x ∈ Ι (-T) T →
            ‖k (cartPoint x t)‖≤2*B/T := by

      filter_upwards [
        physical_horizontal_ae_off_original_source
          a b t χ] with x hx

      intro _

      have hn :=
        Complex.abs_im_le_norm (cartPoint x t)

      rw [cartPoint_im,ht] at hn

      exact hWeight _ hn
        (by simpa only [
          cartPoint,mul_comm (t:ℂ) I] using hx)

    exact hh

  -- Vertical sides clear the bounded cut
  -- and the two original vertical rays.

  have hVert (x : ℝ) (hx : |x|=T) :
      ∀ᵐ y ∂volume, y∈Ι (-T) T → ‖k (cartPoint x y)*I‖≤2*B/T := by

    have hh (y : ℝ) (_ : y∈Ι (-T) T) :
        ‖k (cartPoint x y)*I‖≤2*B/T := by

      have hn :=
        Complex.abs_re_le_norm (cartPoint x y)

      rw [cartPoint_re,hx] at hn

      have ho :
          cartPoint x y ∉
            range (physicalMomentPoint a b χ) := by

        rw [physicalMomentPoint_range_eq hEnds]

        rintro (hKc|hRa)

        · have hs := (HK.pointwise _ hKc).2.2
          linarith only [hCut,hn,hs]

        · have hre : x=a := by
            simpa only [cartPoint_re] using hRa.1
          rw [hre] at hx
          linarith only [hx,hRay]

      simpa only [norm_mul,Complex.norm_I,mul_one]
        using hWeight _ hn ho

    exact Eventually.of_forall hh

  have hTpos : |T|=T :=
    abs_of_nonneg hTp.le

  have hTneg : |-T|=T :=
    (abs_neg T).trans hTpos

  exact ⟨hHori _ hTneg,hVert _ hTpos,hHori _ hTpos,hVert _ hTneg⟩

/-- Bound the sum of the same four weighted sides. -/
theorem firstMode_outer_square_flux_bound
    {a b δ Kmax : ℝ} {χ : ℝ → ℝ} (H : ℂ → ℂ) (pole : ℂ) (B : ℝ)
    (HK : PhysicalCutGeometry a δ Kmax (curvedCut b χ))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hFar : ∀ᶠ z : ℂ in cocompact ℂ,
      z ∉ range (physicalMomentPoint a b χ) → ‖H z‖ ≤ B) :
    let k := fun z : ℂ => H z/(z-pole)
    let outer := fun T : ℝ =>
      ((∫ x in (-T)..T, k (cartPoint x (-T)))+
       (∫ y in (-T)..T, k (cartPoint T y)*I))-
      ((∫ x in (-T)..T, k (cartPoint x T))+
       (∫ y in (-T)..T, k (cartPoint (-T) y)*I))
    ∀ᶠ T : ℝ in atTop, ‖outer T‖ ≤ 16*B := by
  intro k outer
  filter_upwards [firstMode_outer_square_edge_bounds H pole B HK hEnds hFar,
    eventually_ge_atTop (1:ℝ)] with T hb ht
  have hp : 0 < T := zero_lt_one.trans_le ht
  have h (g : ℝ → ℂ) (hg : ∀ᵐ t ∂volume, t∈Ι (-T) T → ‖g t‖≤2*B/T) :
      ‖∫ t in (-T)..T, g t‖ ≤ 4*B := by
    calc
      _ ≤ (2*B/T)*|T-(-T)| := intervalIntegral.norm_integral_le_of_norm_le_const_ae hg
      _ = _ := by
        rw [abs_of_nonneg (by linarith only [hp] : 0≤T-(-T))]
        field_simp [hp.ne'] <;> ring
  let Bottom := ∫ x in (-T)..T, k (cartPoint x (-T))
  let R₁ := ∫ y in (-T)..T, k (cartPoint T y)*I
  let U₁ := ∫ x in (-T)..T, k (cartPoint x T)
  let L₁ := ∫ y in (-T)..T, k (cartPoint (-T) y)*I

  have h1 : ‖Bottom‖≤4*B := h _ hb.1
  have h2 : ‖R₁‖≤4*B := h _ hb.2.1
  have h3 : ‖U₁‖≤4*B := h _ hb.2.2.1
  have h4 : ‖L₁‖≤4*B := h _ hb.2.2.2

  change ‖(Bottom+R₁)-(U₁+L₁)‖≤16*B

  calc
    _ ≤ ‖Bottom‖+‖R₁‖+(‖U₁‖+‖L₁‖) :=
      (norm_sub_le (Bottom+R₁) (U₁+L₁)).trans
        (add_le_add
          (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (4*B)+(4*B)+((4*B)+(4*B)) :=
      add_le_add
        (add_le_add h1 h2) (add_le_add h3 h4)
    _ = _ := by ring


/-- Exterior convergence of a normalized scalar row to zero suffices
for its outer square to vanish. -/
theorem firstMode_outer_square_flux_tendsto_zero_of_small
    {a b δ Kmax : ℝ} {χ : ℝ → ℝ} (H : ℂ → ℂ) (pole : ℂ)
    (HK : PhysicalCutGeometry a δ Kmax (curvedCut b χ))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hSmall : ∀ B > 0, ∀ᶠ z : ℂ in cocompact ℂ,
      z ∉ range (physicalMomentPoint a b χ) → ‖H z‖ ≤ B) :
    let k := fun z : ℂ => H z/(z-pole)
    let outer := fun T : ℝ =>
      ((∫ x in (-T)..T, k (cartPoint x (-T)))+
       (∫ y in (-T)..T, k (cartPoint T y)*I))-
      ((∫ x in (-T)..T, k (cartPoint x T))+
       (∫ y in (-T)..T, k (cartPoint (-T) y)*I))
    Tendsto outer atTop (𝓝 (0:ℂ)) := by
  intro k outer
  apply Metric.tendsto_nhds.mpr
  intro e he
  have he' : 0 < e/32 := by positivity
  have h := firstMode_outer_square_flux_bound H pole (e/32) HK hEnds (hSmall _ he')
  filter_upwards [h] with T ht
  rw [dist_zero_right]
  exact ht.trans_lt (by linarith only [he])

set_option maxHeartbeats 1800000 in
/-- The actual outer square contributes zero.

    The integrand is the literal firstModeStoppedH,
    with its original coefficient and level.

    No representation and no moment determinant
    nonsingularity are assumed. -/
theorem firstModeStoppedH_outer_square_flux_tendsto_zero
    (G : D10ActualStoppedContour)
    {q p : ℕ}
    {a b u h R lam d ε δ Kmax : ℝ}
    {χ : ℝ → ℝ}
    (c : Fin p → ℂ) (ell pole : ℂ)
    (j : Fin 2)
    (HK : PhysicalCutGeometry
      a δ Kmax (curvedCut b χ))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hDecay :
      ∃ K ≥ 0,
        ∀ᶠ z : ℂ in cocompact ℂ,
          z ∉ range (physicalMomentPoint a b χ) →
          ∀ i : Fin 2,
            ‖(firstModeStoppedH
              G q p a b u h R lam d ε (ε^8)
              χ c ell z).ofLp i‖≤K/‖z‖) :
    let H := firstModeStoppedH
      G q p a b u h R lam d ε (ε^8) χ c ell
    let k := fun z : ℂ => (H z).ofLp j/(z-pole)
    let outer := fun T : ℝ =>
      ((∫ x in (-T)..T, k (cartPoint x (-T)))+
       (∫ y in (-T)..T, k (cartPoint T y)*I))-
      ((∫ x in (-T)..T, k (cartPoint x T))+
       (∫ y in (-T)..T, k (cartPoint (-T) y)*I))
    Tendsto outer atTop (𝓝 (0:ℂ)) := by

  intro H k outer
  apply firstMode_outer_square_flux_tendsto_zero_of_small
    (fun z => (H z).ofLp j) pole HK hEnds
  intro B hB
  obtain ⟨K,hK,hFar⟩ := hDecay
  filter_upwards [hFar,firstMode_cocompact_eventually_norm_ge (K/B+1)] with z hz hLarge
  intro hOff
  have hK0 : 0 ≤ K/B := div_nonneg hK hB.le
  have hzPos : 0 < ‖z‖ := by linarith only [hLarge,hK0]
  have hle : K/B ≤ ‖z‖ := by linarith only [hLarge]
  have hm := (div_le_iff₀ hB).mp hle
  exact (hz hOff j).trans ((div_le_iff₀ hzPos).mpr (by simpa only [mul_comm] using hm))

end
end Nuttall.DeficitII
