import Nuttall.DeficitILensCommonCollar

/-! Exact jet bounds on a genuine common chart level graph. The local
graph derivatives, level identity and forward-disk guard remain
explicit; the cap uses the chart data at the actual source point. -/

noncomputable section

open Complex Metric Set Filter
open scoped Topology
open Nuttall.DeficitI.LensCommonCollar Nuttall.DeficitI.LensHorizontalOverlap

namespace Nuttall.DeficitI

private theorem d8ChartGraph_hasDerivAt {x : ℝ → ℝ} {m y : ℝ}
    (hx : HasDerivAt x m y) :
    HasDerivAt (graphPoint x) ((m : ℂ)+Complex.I) y := by
  have hI : HasDerivAt (fun t : ℝ => (t : ℂ)*Complex.I) Complex.I y := by
    have hId : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := by
      simpa only [Complex.ofReal_one] using (hasDerivAt_id' y).ofReal_comp
    simpa only [one_mul] using hId.mul_const Complex.I
  change HasDerivAt ((fun t : ℝ => (x t : ℂ))+(fun t : ℝ => (t : ℂ)*Complex.I)) _ y
  exact hx.ofReal_comp.add hI

private theorem d8ChartGraph_levelFirst_eq_zero {x : ℝ → ℝ} {F : ℂ → ℂ}
    {P : ℂ} {m y ℓ : ℝ} (hx : HasDerivAt x m y) (hF : HasDerivAt F P (graphPoint x y))
    (hLevel : (fun t => (F (graphPoint x t)).im) =ᶠ[𝓝 y] fun _ => ℓ) :
    (P*((m : ℂ)+Complex.I)).im = 0 := by
  have hW := hF.comp y (d8ChartGraph_hasDerivAt hx)
  have hW' := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hW
  have h0 : HasDerivAt (fun t => (F (graphPoint x t)).im) 0 y :=
    (hasDerivAt_const y ℓ).congr_of_eventuallyEq hLevel
  exact hW'.unique h0

/-- For the true physical point in the common horizontal strip, the
chart transversality sign, real velocity, and explicit first and second
derivative caps follow from the local level identity. To use this
throughout a guard the displayed local hypotheses must hold at every
height of that guard, not just at the anchor. -/
theorem d8ChartHeightGraph_levelJet_bounds
    {q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ → ℂ} {σ : ℝ}
    (D : Chart q A F F₁ F₂ Z Z₁ σ) {x xD : ℝ → ℝ} {r d xDD ℓ : ℝ}
    (hr : r ∈ Icc q.t₀ q.t₁) (hd : d ∈ Icc (-q.η) q.η) :
    let y := (Z (-(r : ℂ))).im
    let w := graphPoint x y
    w = Z (-(r : ℂ)) + (d : ℂ) →
    (∀ᶠ t in 𝓝 y, HasDerivAt x (xD t) t ∧ graphPoint x t ∈ closedBall A q.R) →
    HasDerivAt xD xDD y →
    ((fun t => (F (graphPoint x t)).im) =ᶠ[𝓝 y] fun _ => ℓ) →
    let v : ℂ := (xD y : ℂ)+Complex.I
    HasDerivAt (graphPoint x) v y ∧ v.im = 1 ∧
      q.m ≤ (-σ)*(F₁ w).im ∧
      |xD y| ≤ q.U/q.m ∧ |xDD| ≤ q.K*(1+(q.U/q.m)^2)/q.m := by
  intro y w hw hLocal hDD hLevel v
  have hW : w ∈ closedBall A q.R := hw.symm ▸ D.strip_mem hr hd
  obtain ⟨_, h₁, hF₂, h₂⟩ := D.forward w hW
  have hSign : q.m ≤ (-σ)*(F₁ w).im := hw.symm ▸ (D.strip_transverse hr hd).1
  have hqim : q.m ≤ |(F₁ w).im| := by
    have H := hSign
    rcases D.sign with Hσ | Hσ
    · simp only [Hσ,neg_one_mul] at H
      exact H.trans (neg_le_abs _)
    · simp only [Hσ,neg_neg,one_mul] at H
      exact H.trans (le_abs_self _)
  have hxD : HasDerivAt x (xD y) y := (hLocal.self_of_nhds).1
  have hWvel : HasDerivAt (graphPoint x) v y := d8ChartGraph_hasDerivAt hxD
  have hLevelSlope :
      (fun t => (F₁ (graphPoint x t)*((xD t : ℂ)+Complex.I)).im) =ᶠ[𝓝 y] (fun _ => 0) := by
    have hNear : ∀ᶠ t in 𝓝 y, (fun z => (F (graphPoint x z)).im) =ᶠ[𝓝 t] (fun _ => ℓ) :=
      eventually_eventually_nhds.2 hLevel
    filter_upwards [hLocal,hNear] with t ht hE
    exact d8ChartGraph_levelFirst_eq_zero ht.1 (D.forward _ ht.2).1 hE
  have he₁ : (F₁ w).re = -(xD y*(F₁ w).im) := by
    have H : (F₁ w*v).im = 0 := hLevelSlope.self_of_nhds
    simp [v,Complex.mul_im] at H
    linarith only [H]
  have hSlope : |xD y| ≤ q.U/q.m := by
    apply (le_div_iff₀ q.m_pos).2
    calc
      |xD y| * q.m ≤ |xD y| * |(F₁ w).im| := mul_le_mul_of_nonneg_left hqim (abs_nonneg _)
      _ = |(F₁ w).re| := by rw [← abs_mul,he₁,abs_neg]
      _ ≤ ‖F₁ w‖ := Complex.abs_re_le_norm _
      _ ≤ q.U := h₁
  let Q := (F₂ w*v)*v
  have hVelD : HasDerivAt (fun t : ℝ => (xD t : ℂ)+Complex.I) (xDD : ℂ) y :=
    hDD.ofReal_comp.add_const _
  have hSecond : HasDerivAt
      (fun t => (F₁ (graphPoint x t)*((xD t : ℂ)+Complex.I)).im)
      (Q+F₁ w*(xDD : ℂ)).im y := by
    have H := (hF₂.comp y hWvel).mul hVelD
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt y H
  have he₂ : Q.im = -(xDD*(F₁ w).im) := by
    have h0 : HasDerivAt (fun t => (F₁ (graphPoint x t)*((xD t : ℂ)+Complex.I)).im) 0 y :=
      (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hLevelSlope
    have H := hSecond.unique h0
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      mul_zero,zero_add] at H
    nlinarith only [H]
  have hVelSq : ‖v‖ * ‖v‖ = 1+(xD y)^2 := by
    rw [← pow_two,Complex.sq_norm,Complex.normSq_apply]
    simp [v] <;> ring
  have hSq : (xD y)^2 ≤ (q.U/q.m)^2 := by
    have H := (sq_le_sq₀ (abs_nonneg _) (div_nonneg q.U_pos.le q.m_pos.le)).2 hSlope
    rwa [sq_abs] at H
  have hCurv : |xDD| ≤ q.K*(1+(q.U/q.m)^2)/q.m := by
    apply (le_div_iff₀ q.m_pos).2
    calc
      |xDD| * q.m ≤ |xDD| * |(F₁ w).im| := mul_le_mul_of_nonneg_left hqim (abs_nonneg _)
      _ = |Q.im| := by rw [← abs_mul,he₂,abs_neg]
      _ ≤ ‖Q‖ := Complex.abs_im_le_norm Q
      _ = ‖F₂ w‖ * (1+(xD y)^2) := by
        dsimp only [Q]
        rw [norm_mul,norm_mul,mul_assoc,hVelSq]
      _ ≤ q.K*(1+(q.U/q.m)^2) :=
        mul_le_mul h₂ (add_le_add le_rfl hSq) (by positivity) q.K_nonneg
  exact ⟨hWvel,by simp [v],hSign,hSlope,hCurv⟩

end Nuttall.DeficitI
