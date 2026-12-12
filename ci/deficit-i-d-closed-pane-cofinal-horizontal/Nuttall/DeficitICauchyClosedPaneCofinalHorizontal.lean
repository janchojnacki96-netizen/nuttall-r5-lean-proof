import Nuttall.DeficitIMellinActualRegularEventComplementFlux

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation
open scoped Topology Interval

/-- A horizontal integral only sees the strict interior of a pane, even
when the two endpoint values of the total evaluator are arbitrary. Use
the closed *individual* pane to take the moving slice limit; do not
extend continuity to its neighboring physical banks. -/
theorem graphHorizontal_closedPane_slice_convergence
    (L R : ℝ→ℝ) {A B y₀ : ℝ} (hy₀ : y₀∈Ioo A B)
    (hL : ContinuousOn L (Icc A B)) (hR : ContinuousOn R (Icc A B))
    (hWidth : ∀ y∈Icc A B, L y < R y) (f H : ℂ→ℂ) (w : ℂ)
    (hF : ContinuousOn f {z : ℂ | z.im∈Icc A B ∧ z.re∈Icc (L z.im) (R z.im)})
    (hPole : w ∉ {z : ℂ | z.im∈Icc A B ∧ z.re∈Icc (L z.im) (R z.im)})
    (hEq : ∀ y∈Ioo A B, ∀ x∈Ioo (L y) (R y),
      f ((x:ℂ)+(y:ℂ)*I) = H ((x:ℂ)+(y:ℂ)*I)) :
    (∀ y∈Ioo A B, IntervalIntegrable
      (fun x : ℝ => H ((x:ℂ)+(y:ℂ)*I) / (((x:ℂ)+(y:ℂ)*I)-w)) volume (L y) (R y)) ∧
    Tendsto (fun y => graphHorizontal (fun z => H z/(z-w)) y (L y) (R y)) (𝓝 y₀)
      (𝓝 (graphHorizontal (fun z => H z/(z-w)) y₀ (L y₀) (R y₀))) := by
  let C : Set ℂ := {z : ℂ | z.im∈Icc A B ∧ z.re∈Icc (L z.im) (R z.im)}
  let g (z : ℂ) := f z/(z-w)
  let k (z : ℂ) := H z/(z-w)
  have hg : ContinuousOn g C :=
    hF.div (continuous_id.continuousOn.sub continuousOn_const) (fun z hz => sub_ne_zero.mpr
      (fun he => hPole (he ▸ hz)))
  have hIncl (x y : ℝ) (hy : y∈Icc A B) (hx : x∈Icc (L y) (R y)) :
      (x:ℂ)+(y:ℂ)*I ∈ C := by
    simpa [C,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] using And.intro hy hx
  have hCong (y : ℝ) (hy : y∈Ioo A B) :
      EqOn (fun x : ℝ => g ((x:ℂ)+(y:ℂ)*I)) (fun x : ℝ => k ((x:ℂ)+(y:ℂ)*I))
        (Ioo (L y) (R y)) := by
    intro x hx
    exact congrArg (fun v : ℂ => v / (((x:ℂ)+(y:ℂ)*I)-w)) (hEq y hy x hx)
  have hInt (y : ℝ) (hy : y∈Ioo A B) :
      IntervalIntegrable (fun x : ℝ => k ((x:ℂ)+(y:ℂ)*I)) volume (L y) (R y) := by
    have ho := (hWidth y (Ioo_subset_Icc_self hy)).le
    have hc : Continuous (fun x : ℝ => (x:ℂ)+(y:ℂ)*I) :=
      Complex.continuous_ofReal.add continuous_const
    have hp := hg.comp hc.continuousOn (fun x hx => hIncl x y (Ioo_subset_Icc_self hy) hx)
    exact (intervalIntegrable_congr_uIoo (uIoo_of_le ho ▸ hCong y hy)).mp
      (hp.intervalIntegrable_of_Icc ho)
  refine ⟨hInt,?_⟩
  have hSliceEq (y : ℝ) (hy : y∈Ioo A B) :
      graphHorizontal g y (L y) (R y) = graphHorizontal k y (L y) (R y) :=
    intervalIntegral.integral_congr_Ioo_of_le (hWidth y (Ioo_subset_Icc_self hy)).le (hCong y hy)
  let S : Set (ℝ×ℝ) := Icc A B ×ˢ Icc (0:ℝ) 1
  let X (v : ℝ×ℝ) : ℂ :=
    (L v.1:ℂ)+(v.2:ℂ)*((R v.1:ℂ)-(L v.1:ℂ))+(v.1:ℂ)*I
  let Q : Set ℂ := X '' S
  have hL' : ContinuousOn (fun v : ℝ×ℝ => (L v.1:ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn
      (hL.comp continuous_fst.continuousOn (fun _ hv => hv.1))
  have hR' : ContinuousOn (fun v : ℝ×ℝ => (R v.1:ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn
      (hR.comp continuous_fst.continuousOn (fun _ hv => hv.1))
  have hc₁ : Continuous (fun v : ℝ×ℝ => (v.1:ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hc₂ : Continuous (fun v : ℝ×ℝ => (v.2:ℂ)) :=
    Complex.continuous_ofReal.comp continuous_snd
  have hX : ContinuousOn X S :=
    (hL'.add (hc₂.continuousOn.mul (hR'.sub hL'))).add
      (hc₁.continuousOn.mul continuousOn_const)
  have hQ : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hX
  have hQC : Q⊆C := by
    rintro z ⟨v,hv,rfl⟩
    have hRe : (X v).re = L v.1 + v.2*(R v.1-L v.1) := by
      simp [X,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.sub_im]
    have hIm : (X v).im = v.1 := by
      simp [X,Complex.add_im,Complex.sub_im,Complex.mul_im]
    have hd : 0 ≤ R v.1-L v.1 := sub_nonneg.mpr (hWidth _ hv.1).le
    have h0 := mul_nonneg hv.2.1 hd
    have h1 := mul_le_mul_of_nonneg_right hv.2.2 hd
    change (X v).im ∈ Icc A B ∧ (X v).re ∈ Icc (L (X v).im) (R (X v).im)
    rw [one_mul] at h1
    rw [hIm,hRe]
    exact ⟨hv.1,by linarith only [h0],by linarith only [h1]⟩
  have hN : ∀ᶠ y : ℝ in 𝓝 y₀, y∈Ioo A B := Ioo_mem_nhds hy₀.1 hy₀.2
  have hP : ∀ᶠ y : ℝ in 𝓝 y₀, ∀ t∈Icc (0:ℝ) 1,
      (L y:ℂ)+(t:ℂ)*((R y:ℂ)-(L y:ℂ))+(y:ℂ)*I∈Q :=
    hN.mono (fun y hy t ht => ⟨(y,t),⟨Ioo_subset_Icc_self hy,ht⟩,rfl⟩)
  have hP₀ : ∀ t∈Icc (0:ℝ) 1,
      (L y₀:ℂ)+(t:ℂ)*((R y₀:ℂ)-(L y₀:ℂ))+(y₀:ℂ)*I∈Q :=
    fun t ht => ⟨(y₀,t),⟨Ioo_subset_Icc_self hy₀,ht⟩,rfl⟩
  have hCont := graphHorizontal_tendsto_of_compact_regular_box hQ g (hg.mono hQC)
    (hL.continuousAt (Icc_mem_nhds hy₀.1 hy₀.2)).tendsto
    (hR.continuousAt (Icc_mem_nhds hy₀.1 hy₀.2)).tendsto tendsto_id hP hP₀
  rw [hSliceEq y₀ hy₀] at hCont
  exact hCont.congr' (hN.mono (fun y hy => hSliceEq y hy))

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.graphHorizontal_closedPane_slice_convergence
