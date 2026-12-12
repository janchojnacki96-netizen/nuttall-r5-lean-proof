import Nuttall.DeficitIActualStoppedHExteriorAmbientUniformLabels
import Mathlib.Topology.MetricSpace.Thickening

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot
open HomogeneousRow LensCommonCollar LensPhysicalOrientation PhysicalCutClearance SzegoLocalTubeBound OuterLog
open scoped Topology
noncomputable section

set_option maxHeartbeats 2600000 in
/-- Uniform ambient bound on the actual compact exterior part of a
nonreal horizontal slice. Remove a fixed positive margin at each
literal disk and at the one exact original Mellin source abscissa;
the compact set and its open covering are constructed here. No
a-priori rectangle bound or choice of analytic lens label is used. -/
theorem actual_stopped_H_uniform_on_trimmed_exterior_horizontal_section
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M L η B G : ℝ} {χ : ℝ→ℝ}
    {U V W : Set ℂ}
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (E t).chart.Z
      (Z₁ t) (LensHorizontalOverlap.sideSign t))
    (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁) (hb : 0<b) (hu : 0<u)
    (hM : max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m)) < M)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr L η B G χ (deriv χ) (weightLog dTube) U V W)
    (hχ : ContinuousOn χ (Icc (-b) b)) (hEnds : χ (-b)=a ∧ χ b=a)
    (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (ell : ℂ) (j : Fin 2) (l r y s : ℝ) (hy : y≠0) (hs : 0<s) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let yL := d8ActualStoppedLensSeam E Q false
    let yU := d8ActualStoppedLensSeam E Q true
    let g := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    let K := {x : ℝ | x∈Icc l r ∧
      (E false).ρ+s≤‖cartPoint x y-(E false).chart.tip‖ ∧
      (E true).ρ+s≤‖cartPoint x y-(E true).chart.tip‖ ∧
      s≤|x-(physicalMomentPoint a b χ y).re|}
    (∀ y ∈ Icc yL yU, y∈Icc (-b) b ∧
      ∀ bank : Bool, |g bank y-χ y|≤(max (Q.c₁/Q.m) 1)*ρ) →
    dTube=d → 128≤d*a →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∃ D>0, ∃ e>0, ∀ x∈K, ∀ t : ℝ, |t-y|<e →
      ‖(H (cartPoint x t)).ofLp j‖≤D := by
  intro ε d H yL yU g K hMid hdEq ha hg
  let γ := fun x : ℝ => cartPoint x y
  have hγ : Continuous γ := by
    change Continuous (fun x : ℝ => (x:ℂ)+I*(y:ℂ))
    exact Complex.continuous_ofReal.add continuous_const
  let S := γ '' K
  have hK : IsCompact K := by
    have h0 : IsClosed {x : ℝ | (E false).ρ+s ≤ ‖γ x-(E false).chart.tip‖} :=
      isClosed_le continuous_const (hγ.sub continuous_const).norm
    have h1 : IsClosed {x : ℝ | (E true).ρ+s ≤ ‖γ x-(E true).chart.tip‖} :=
      isClosed_le continuous_const (hγ.sub continuous_const).norm
    have h2 : IsClosed {x : ℝ | s≤|x-(physicalMomentPoint a b χ y).re|} :=
      isClosed_le continuous_const (continuous_id.sub continuous_const).abs
    exact isCompact_Icc.inter_right (h0.inter (h1.inter h2))
  have hS : IsCompact S := hK.image hγ
  let O (D : ℝ) := interior {z : ℂ | ‖(H z).ofLp j‖≤D}
  have hCover : S ⊆ ⋃ D : ℝ, O D := by
    rintro z ⟨x,hx,rfl⟩
    have hD (i : Bool) : (E i).ρ<‖γ x-(E i).chart.tip‖ := by
      cases i
      · exact (lt_add_of_pos_right _ hs).trans_le hx.2.1
      · exact (lt_add_of_pos_right _ hs).trans_le hx.2.2.1
    have hi : (γ x).im≠0 := by simpa only [γ,cartPoint_im] using hy
    have hOff : γ x∉range (physicalMomentPoint a b χ) := by
      rintro ⟨v,hv⟩
      have hY (t : ℝ) : (physicalMomentPoint a b χ t).im=t := by
        unfold physicalMomentPoint
        split <;> exact cartPoint_im _ _
      have he := congrArg Complex.im hv
      rw [hY,show (γ x).im=y from cartPoint_im _ _] at he
      subst v
      have hRe := congrArg Complex.re hv
      rw [show (γ x).re=x from cartPoint_re _ _] at hRe
      have hx' := hx.2.2.2
      rw [←hRe,sub_self,abs_zero] at hx'
      exact (not_le_of_gt hs) hx'
    obtain ⟨D,_,hB⟩ := actual_stopped_H_exterior_ambient_nonreal_off_source E Q F F₁ F₂ Z₁
      hq τ hX c C hρ hSmall hb hu hM hAxis hD HT HS hχ hEnds hRight hOff hi ell j hMid hdEq ha hg
    exact mem_iUnion.mpr ⟨D,mem_interior_iff_mem_nhds.mpr hB⟩
  have hDir : Directed (fun x y : Set ℂ => x⊆y) O := by
    intro x y
    refine ⟨max x y, interior_mono ?_,interior_mono ?_⟩
    · intro z hz
      change ‖(H z).ofLp j‖ ≤ x at hz
      change ‖(H z).ofLp j‖ ≤ max x y
      exact hz.trans (le_max_left _ _)
    · intro z hz
      change ‖(H z).ofLp j‖ ≤ y at hz
      change ‖(H z).ofLp j‖ ≤ max x y
      exact hz.trans (le_max_right _ _)
  obtain ⟨D,hDO⟩ := hS.elim_directed_cover O (fun _ => isOpen_interior) hCover hDir
  obtain ⟨e,he,hE⟩ := hS.exists_thickening_subset_open (show IsOpen (O D) from isOpen_interior) hDO
  refine ⟨max 1 D,lt_of_lt_of_le zero_lt_one (le_max_left _ _),e,he,?_⟩
  intro x hx t ht
  have hDist : dist (cartPoint x t) (γ x)=|t-y| := by
    rw [dist_eq_norm]
    have hEq : cartPoint x t-γ x = I*((t-y:ℝ):ℂ) := by
      dsimp only [cartPoint,γ]
      push_cast
      ring
    rw [hEq,Complex.norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have htS : cartPoint x t ∈ thickening e S :=
    Metric.mem_thickening_iff.mpr ⟨γ x,⟨x,hx,rfl⟩,by rwa [hDist]⟩
  have hMem : cartPoint x t ∈ {z : ℂ | ‖(H z).ofLp j‖ ≤ D} :=
    interior_subset (hE htS)
  have hH : ‖(H (cartPoint x t)).ofLp j‖ ≤ D := hMem
  exact hH.trans (le_max_right _ _)

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_uniform_on_trimmed_exterior_horizontal_section
