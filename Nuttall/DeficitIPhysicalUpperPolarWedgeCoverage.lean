import Nuttall.DeficitIPhysicalUpperPolarRadialAnchor

/-! A whole lower-right model neighborhood admits the genuine radial
vertical reference. The actual wedge is defined here by that reference
and the auxiliary positive axis, not by a free region tag. -/
namespace Nuttall.DeficitI
open Complex Filter Metric Set
open scoped Topology
noncomputable section

theorem physical_upper_polar_wedge_eq_west_near
    {A : ℂ} {L : ℂ → ℂ} {r s dlo dhi K : ℝ}
    (D : PhysicalEndpointInverseCertificate A L r s dlo dhi K)
    {a t₀ : ℝ} {g : ℝ → ℂ}
    (hl : g t₀ ∈ ball (0:ℂ) s) (hRe : 0 < (g t₀).re) (hIm : (g t₀).im < 0)
    (hG : 0 < (D.Z₁ (g t₀)*g t₀).im)
    (hActual : ∀ᶠ t in 𝓝 t₀, ContinuousAt g t ∧ (D.Z (g t)).re=a ∧
      ∃ c > 0, HasDerivAt (fun v => Complex.normSq (g v)) c t) :
    ∃ tL tR : ℝ, t₀ ∈ Ioo tL tR ∧
      ∀ᶠ z in 𝓝 (g t₀),
        (∃! t, t ∈ Ioo tL tR ∧ Complex.normSq (g t)=Complex.normSq z) ∧
        ∀ t ∈ Ioo tL tR, Complex.normSq (g t)=Complex.normSq z →
          (((g t).arg < z.arg ∧ z.arg < 0) ↔ (D.Z z).re < a) := by
  obtain ⟨B,hB,δ,hδ,hAngle⟩ := physical_upper_local_wedge_iff_west D hl hG
  have hcg : ContinuousAt g t₀ :=
    (show t₀ ∈ {t : ℝ | ContinuousAt g t ∧ (D.Z (g t)).re=a ∧
      ∃ c > 0, HasDerivAt (fun v => Complex.normSq (g v)) c t} from mem_of_mem_nhds hActual).1
  have hArg : ContinuousAt Complex.arg (g t₀) :=
    Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl hRe))
  have hA : Tendsto Complex.arg (𝓝 (g t₀)) (𝓝 (g t₀).arg) := hArg
  have hAnear : ∀ᶠ z in 𝓝 (g t₀), (g t₀).arg-δ/2 < z.arg ∧ z.arg < (g t₀).arg+δ/2 :=
    hA.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hNear : ∀ᶠ t in 𝓝 t₀, g t ∈ B ∧
      ((g t₀).arg-δ/2 < (g t).arg ∧ (g t).arg < (g t₀).arg+δ/2) ∧
      ContinuousAt g t ∧ (D.Z (g t)).re=a ∧
      ∃ c > 0, HasDerivAt (fun v => Complex.normSq (g v)) c t := by
    have hT : Tendsto g (𝓝 t₀) (𝓝 (g t₀)) := hcg
    exact (hT.eventually hB).and ((hT.eventually hAnear).and hActual)
  obtain ⟨ρ,hρ,hρN⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  let tL := t₀-ρ/2
  let tR := t₀+ρ/2
  have ht₀ : t₀ ∈ Ioo tL tR := by
    change t₀-ρ/2<t₀ ∧ t₀<t₀+ρ/2
    constructor <;> linarith
  have hInside (t : ℝ) (ht : t ∈ Icc tL tR) : g t ∈ B ∧
      ((g t₀).arg-δ/2 < (g t).arg ∧ (g t).arg < (g t₀).arg+δ/2) ∧
      ContinuousAt g t ∧ (D.Z (g t)).re=a ∧
      ∃ c > 0, HasDerivAt (fun v => Complex.normSq (g v)) c t := by
    apply hρN t
    rw [mem_ball,Real.dist_eq]
    apply abs_lt.mpr
    change t₀-ρ/2 ≤ t ∧ t ≤ t₀+ρ/2 at ht
    constructor <;> linarith [ht.1,ht.2]
  have hC : ContinuousOn g (Icc tL tR) :=
    fun t ht => (hInside t ht).2.2.1.continuousWithinAt
  have hD (t : ℝ) (ht : t ∈ Ioo tL tR) :
      ∃ c > 0, HasDerivAt (fun v => Complex.normSq (g v)) c t :=
    (hInside t (Ioo_subset_Icc_self ht)).2.2.2.2
  have hRad := upper_vertical_radial_unique_anchor ht₀ hC hD
  have hZneg : ∀ᶠ z in 𝓝 (g t₀), z.im < 0 := by
    have hI : Tendsto Complex.im (𝓝 (g t₀)) (𝓝 (g t₀).im) :=
      Complex.continuous_im.continuousAt
    exact hI.eventually (Iio_mem_nhds hIm)
  refine ⟨tL,tR,ht₀,?_⟩
  filter_upwards [hRad,hAnear,hZneg] with z hz hzA hzI
  refine ⟨hz,?_⟩
  intro t ht hR
  obtain ⟨hgB,hgA,hCg,hVert,hDer⟩ := hInside t (Ioo_subset_Icc_self ht)
  have hθ : z.arg-(g t).arg ∈ Ioo (-δ) δ := by
    constructor <;> linarith [hgA.1,hgA.2,hzA.1,hzA.2]
  have hRule := hAngle (g t) hgB a hVert _ hθ
  rw [upper_polar_rotate_at_equal_radius hR,sub_pos] at hRule
  simpa only [Complex.arg_neg_iff.mpr hzI,and_true] using hRule

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_upper_polar_wedge_eq_west_near
