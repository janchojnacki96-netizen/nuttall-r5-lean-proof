import Nuttall.DeficitIPhysicalVerticalY2LocalEnvelope

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation HomogeneousRow
open scoped Topology ComplexConjugate
noncomputable section

/-- Both ordinary half-plane limits of the same literal Y₂ on a
regular outgoing source ray. The lower ray is transported through
conjugation of the coefficients and back; the output uses the
original c. West stays west and east stays east. -/
theorem physicalY2_regular_vertical_both_ordinary_banks
    {n q : ℕ} (hq : 0<q) (c : Fin n→ℂ) (τ : ℝ)
    (hX : 0<Real.pi*Real.exp (4*τ)) {a b y : ℝ} {χ : ℝ→ℝ}
    (hb : 0<b) (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a)
    (hEven : ∀ t∈Ioo (-b) b, χ (-t)=χ t)
    (hDeriv : ∀ t∈Ioo (-b) b, HasDerivAt χ (deriv χ t) t)
    (hy : b<y ∨ y< -b) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let Y := fun z => physicalHomogeneousY c a b χ q τ d z 1
    128<d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∃ vWest vEast : ℂ,
      Tendsto Y (𝓝[{z : ℂ | z.re<a}] (cartPoint a y)) (𝓝 vWest) ∧
      Tendsto Y (𝓝[{z : ℂ | a<z.re}] (cartPoint a y)) (𝓝 vEast) := by
  intro ε d Y hClear hg
  rcases hy with hUp|hLo
  · let η := (y-b)/2
    have hη : 0<η := by dsimp only [η]; linarith only [hUp]
    have hAbove : b<y-η := by dsimp only [η]; linarith only [hUp]
    obtain ⟨vW,vE,hW,hE,_⟩ := physicalY2_regular_upper_vertical_traces c hq τ hX hb hχ hEnds hη
      (by norm_num : (0:ℝ)<1) hAbove hClear hg
    exact ⟨vW,vE,hW,hE⟩
  · let c' := fun k => conj (c k)
    have hg' := physical_density_integrable_conjugate_coefficients c
      (q:=q) (τ:=τ) (d:=d) hEven hDeriv hg
    let η := (-y-b)/2
    have hη : 0<η := by dsimp only [η]; linarith only [hLo]
    have hAbove : b< -y-η := by dsimp only [η]; linarith only [hLo]
    obtain ⟨vW,vE,hW,hE,_⟩ := physicalY2_regular_upper_vertical_traces c' hq τ hX hb hχ hEnds hη
      (by norm_num : (0:ℝ)<1) hAbove hClear hg'
    have hZ : conj (cartPoint a y)=cartPoint a (-y) := by
      apply Complex.ext
      · simp only [Complex.conj_re,cartPoint_re]
      · simp only [Complex.conj_im,cartPoint_im]
    have hT : Tendsto (conj : ℂ→ℂ) (𝓝 (cartPoint a y)) (𝓝 (cartPoint a (-y))) := by
      rw [←hZ]
      exact Complex.continuous_conj.continuousAt
    have transport (side : Set ℂ) (hside : MapsTo (conj : ℂ→ℂ) side side)
        (v : ℂ) (hv : Tendsto (fun z => physicalHomogeneousY c' a b χ q τ d z 1)
          (𝓝[side] (cartPoint a (-y))) (𝓝 v)) :
        Tendsto Y (𝓝[side] (cartPoint a y)) (𝓝 (conj v)) := by
      have hWithin : Tendsto (conj : ℂ→ℂ) (𝓝[side] (cartPoint a y))
          (𝓝[side] (cartPoint a (-y))) := by
        change Tendsto (conj : ℂ→ℂ) (𝓝[side] (cartPoint a y)) (𝓝 (cartPoint a (-y)) ⊓ Filter.principal side)
        have hSideE : ∀ᶠ z : ℂ in 𝓝[side] (cartPoint a y), z ∈ side := self_mem_nhdsWithin
        exact tendsto_inf.2 ⟨hT.mono_left nhdsWithin_le_nhds,
          tendsto_principal.2 (hSideE.mono fun z hz => hside hz)⟩
      have hC : Tendsto (conj : ℂ→ℂ) (𝓝 v) (𝓝 (conj v)) := Complex.continuous_conj.continuousAt
      refine (hC.comp (hv.comp hWithin)).congr' (Eventually.of_forall (fun z => ?_))
      have hRefl := physicalHomogeneousY_height_reflection (a := a) hEven
        (fun t ht => (hDeriv t ht).differentiableAt) c q τ d z 1
      change conj (physicalHomogeneousY c' a b χ q τ d (conj z) 1)=Y z
      rw [show physicalHomogeneousY c' a b χ q τ d (conj z) 1=conj (Y z) from hRefl,
        Complex.conj_conj]
    exact ⟨conj vW,conj vE,
      transport _ (fun z hz => by simpa only [Set.mem_setOf_eq,Complex.conj_re] using hz) _ hW,
      transport _ (fun z hz => by simpa only [Set.mem_setOf_eq,Complex.conj_re] using hz) _ hE⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physicalY2_regular_vertical_both_ordinary_banks
