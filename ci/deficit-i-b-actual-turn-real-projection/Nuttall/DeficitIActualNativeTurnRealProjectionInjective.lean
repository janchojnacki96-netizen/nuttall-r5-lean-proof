import Nuttall.DeficitICauchyLensPhysicalTurn
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Nuttall.DeficitI
open Complex Set Metric Filter LensEndpointAngles
open scoped Topology
noncomputable section

/-- At a stationary height of a certified regular physical curve,
its real-coordinate derivative is nonzero. A smaller closed native
parameter interval has one strict real monotonicity orientation. -/
theorem CauchyRegularCurveData.real_projection_monotone_near_stationary_height
    {P v w : ℝ→ℂ} {lo a b hi m M V t₀ : ℝ}
    (E : CauchyRegularCurveData P v w lo a b hi m M V)
    (ht : t₀∈Ioo lo hi) (hStat : deriv (fun t : ℝ => (P t).im) t₀=0) :
    ∃ δ>0, Icc (t₀-δ) (t₀+δ)⊆Ioo lo hi ∧
      (StrictMonoOn (fun t : ℝ => (P t).re) (Icc (t₀-δ) (t₀+δ)) ∨
        StrictAntiOn (fun t : ℝ => (P t).re) (Icc (t₀-δ) (t₀+δ))) ∧
      InjOn (fun t : ℝ => (P t).re) (Icc (t₀-δ) (t₀+δ)) := by
  let g := fun t : ℝ => (P t).re
  let k := (v t₀).re
  have hImJet : HasDerivAt (fun t : ℝ => (P t).im) (v t₀).im t₀ := by
    simpa only [Function.comp_def,Complex.imCLM_apply] using
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ (E.curve_deriv t₀ ht)
  have hVim : (v t₀).im=0 := hImJet.deriv.symm.trans hStat
  have hk : k≠0 := by
    intro h
    apply E.regular t₀ ht
    exact Complex.ext (by simpa only [Complex.zero_re,k] using h) (by simpa only [Complex.zero_im] using hVim)
  have hVel : ContinuousAt (fun t : ℝ => (v t).re) t₀ :=
    Complex.continuous_re.continuousAt.comp (E.velocity_deriv t₀ ht).continuousAt
  have hProd : ContinuousAt (fun t : ℝ => (v t).re*k) t₀ := hVel.mul continuousAt_const
  have hPos : 0 < (v t₀).re*k := by
    change 0<k*k
    simpa only [pow_two] using sq_pos_of_ne_zero hk
  have hE : ∀ᶠ t in 𝓝 t₀, t∈Ioo lo hi ∧ 0<(v t).re*k := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2,hProd.tendsto.eventually (Ioi_mem_nhds hPos)] with t ht hsign
    exact ⟨ht,hsign⟩
  obtain ⟨e,he,hBall⟩ := Metric.mem_nhds_iff.mp hE
  let δ := e/2
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hSmall (x : ℝ) (hx : x∈Icc (t₀-δ) (t₀+δ)) :
      x∈Ioo lo hi ∧ 0<(v x).re*k := by
    apply hBall
    rw [Metric.mem_ball,Real.dist_eq]
    have hAbs : |x-t₀|≤δ := abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    exact hAbs.trans_lt (by dsimp only [δ]; linarith only [he])
  have hSub : Icc (t₀-δ) (t₀+δ)⊆Ioo lo hi := fun x hx => (hSmall x hx).1
  have hJet (x : ℝ) (hx : x∈Icc (t₀-δ) (t₀+δ)) : HasDerivAt g (v x).re x := by
    simpa only [g,Function.comp_def,Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (E.curve_deriv x (hSub hx))
  have hCont : ContinuousOn g (Icc (t₀-δ) (t₀+δ)) :=
    fun x hx => (hJet x hx).continuousAt.continuousWithinAt
  have hm : StrictMonoOn g (Icc (t₀-δ) (t₀+δ)) ∨ StrictAntiOn g (Icc (t₀-δ) (t₀+δ)) := by
    rcases lt_or_gt_of_ne hk with hNeg|hPos'
    · right
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hCont
      intro x hix
      have hx := interior_subset hix
      rw [(hJet x hx).deriv]
      by_contra! hn
      exact (not_le_of_gt (hSmall x hx).2) (mul_nonpos_of_nonneg_of_nonpos hn hNeg.le)
    · left
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hCont
      intro x hix
      have hx := interior_subset hix
      rw [(hJet x hx).deriv]
      by_contra! hn
      exact (not_le_of_gt (hSmall x hx).2) (mul_nonpos_of_nonpos_of_nonneg hn hPos'.le)
  refine ⟨δ,hδ,hSub,hm,?_⟩
  intro x hx y hy hxy
  rcases lt_trichotomy x y with hlt|heq|hgt
  · rcases hm with hm|hm
    · exact False.elim ((hm hx hy hlt).ne hxy)
    · exact False.elim ((hm hx hy hlt).ne hxy.symm)
  · exact heq
  · rcases hm with hm|hm
    · exact False.elim ((hm hy hx hgt).ne hxy.symm)
    · exact False.elim ((hm hy hx hgt).ne hxy)

/-- Literal native radial turn specialization. Stationarity is an
input for the event already chosen; neither the existence of a
stationary point nor the outside-segment height comparison is assumed
to follow from the regularity certificate alone. -/
theorem PhysicalEndpointInverseCertificate.actual_lensTurn_real_projection_injective_near_stationary_height
    {A : ℂ} {F : ℂ→ℂ} {R S dlo dhi K ρ c₁ C₁ t₀ : ℝ}
    (D : PhysicalEndpointInverseCertificate A F R S dlo dhi K) (side : Bool)
    (hρ : 0<ρ) (hc : 0<c₁) (hC : 0<C₁) (hsmall : 2*c₁≤C₁)
    (hdlo : 0<dlo) (hdhi : 0<dhi) (hCap : 2*(C₁*ρ)<S)
    (ht : t₀∈Ioo (C₁*ρ) (2*(C₁*ρ))) :
    let P := fun t : ℝ => D.Z (lensTransition ρ c₁ C₁ side t)
    deriv (fun t : ℝ => (P t).im) t₀=0 →
    ∃ δ>0, Icc (t₀-δ) (t₀+δ)⊆Ioo (C₁*ρ) (2*(C₁*ρ)) ∧
      InjOn (fun t : ℝ => (P t).re) (Icc (t₀-δ) (t₀+δ)) := by
  intro P hStat
  have E := D.regular_lensTurn side hρ hc hC hsmall hdlo hdhi hCap
  have hAmbient : t₀∈Ioo ((C₁*ρ)/2) S := E.compact_subset (Ioo_subset_Icc_self ht)
  obtain ⟨r,hr,_,_,hInj⟩ := E.real_projection_monotone_near_stationary_height hAmbient hStat
  let δ := min r (min ((t₀-C₁*ρ)/2) ((2*(C₁*ρ)-t₀)/2))
  have hδ : 0<δ := lt_min hr (lt_min (by linarith only [ht.1]) (by linarith only [ht.2]))
  have hd₀ : δ≤r := min_le_left _ _
  have hd₁ : δ≤(t₀-C₁*ρ)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂ : δ≤(2*(C₁*ρ)-t₀)/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hδ,?_,?_⟩
  · intro t ht'
    exact ⟨by linarith only [ht.1,ht'.1,hd₁],by linarith only [ht.2,ht'.2,hd₂]⟩
  · apply hInj.mono
    intro t ht'
    exact ⟨by linarith only [ht'.1,hd₀],by linarith only [ht'.2,hd₀]⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.CauchyRegularCurveData.real_projection_monotone_near_stationary_height
#print axioms Nuttall.DeficitI.PhysicalEndpointInverseCertificate.actual_lensTurn_real_projection_injective_near_stationary_height
