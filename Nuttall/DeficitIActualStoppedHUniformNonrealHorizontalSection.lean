import Nuttall.DeficitIActualStoppedHNonrealNontipAmbient
import Mathlib.Topology.MetricSpace.Thickening

namespace Nuttall.DeficitI
open Complex Set Filter Metric MeasureTheory TruncatedDeformation CurvedRoot
open HomogeneousRow LensCommonCollar LensPhysicalOrientation PhysicalCutClearance SzegoLocalTubeBound SzegoPhysicalTube SzegoInfinity OuterLog
open scoped Topology
noncomputable section

set_option maxHeartbeats 3200000 in
/-- True compact interior/exterior horizontal covering away from the two tips. The pointwise neighbourhoods on K, both original rays, both disks and the exterior are those of the same fixed literal H. -/
theorem actual_stopped_H_uniform_on_nonreal_horizontal_section_off_tips_of_local_continuity
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M Lcap : ℝ} {χ χ'' : ℝ→ℝ} {w : ℂ}
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (E t).chart.Z
      (Z₁ t) (LensHorizontalOverlap.sideSign t))
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hRadius : ∀ t : Bool, (E t).ρ=ρ)
    (hOut : ∀ t : Bool, (E t).o = if t then I else -I)
    (hρ : ρ∈Ioc 0 Q.ρmax) (hρb : ρ<b) (hSmall : 2*Q.c₁≤Q.C₁) (hu : 0<u)
    (hρR : ρ≤Q.R) (hρS : Q.U*ρ≤Q.S)
    (hM : max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m)) < M)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q)
    (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a) (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (hDeriv : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog dTube)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain dTube) (physicalSzegoGuard a))
    (hL : 0≤Lcap)
    (ell : ℂ) (j : Fin 2) (l r y s : ℝ) (hy : y≠0) (hs : 0<s) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let yL := d8ActualStoppedLensSeam E Q false
    let yU := d8ActualStoppedLensSeam E Q true
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    let K := {x : ℝ | x∈Icc l r ∧
      s≤‖cartPoint x y-(E false).chart.tip‖ ∧
      s≤‖cartPoint x y-(E true).chart.tip‖}
    (∀ y∈Icc yL yU, y∈Icc (-b) b ∧ ∀ bank : Bool, |G bank y-χ y|≤(max (Q.c₁/Q.m) 1)*ρ) →
    dTube=d →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∃ D>0, ∃ e>0, ∀ x∈K, ∀ t : ℝ, |t-y|<e →
      cartPoint x t∉range (physicalMomentPoint a b χ) →
      ‖(H (cartPoint x t)).ofLp j‖≤D := by
  intro ε d H yL yU G K hMid hdEq hg
  let γ := fun x : ℝ => cartPoint x y
  have hγ : Continuous γ := by
    change Continuous (fun x : ℝ => (x:ℂ)+I*(y:ℂ))
    exact Complex.continuous_ofReal.add continuous_const
  let S := γ '' K
  have hK : IsCompact K := by
    have h0 : IsClosed {x : ℝ | s ≤ ‖γ x-(E false).chart.tip‖} :=
      isClosed_le continuous_const (hγ.sub continuous_const).norm
    have h1 : IsClosed {x : ℝ | s ≤ ‖γ x-(E true).chart.tip‖} :=
      isClosed_le continuous_const (hγ.sub continuous_const).norm
    exact isCompact_Icc.inter_right (h0.inter h1)
  have hS : IsCompact S := hK.image hγ
  let O (D : ℝ) := interior {z : ℂ | z∈range (physicalMomentPoint a b χ) ∨ ‖(H z).ofLp j‖≤D}
  have hCover : S ⊆ ⋃ D : ℝ, O D := by
    rintro z ⟨x,hx,rfl⟩
    have hm (tip : Bool) : γ x≠(E tip).chart.tip := by
      have hh : s≤‖γ x-(E tip).chart.tip‖ := by
        cases tip
        · exact hx.2.1
        · exact hx.2.2
      exact sub_ne_zero.mp (norm_pos_iff.mp (hs.trans_le hh))
    have hi : (γ x).im≠0 := by simpa only [γ,cartPoint_im] using hy
    obtain ⟨D,_,hB⟩ := actual_stopped_H_ambient_at_nonreal_nontip_of_local_continuity E Q F F₁ F₂ Z₁
      (u:=u) (h:=h) (R:=R) (lam:=lam) hq τ hX c C hTip hRadius hOut hρ hρb hSmall hu hρR hρS
      hM hPad hWidth hOrder hAxis  hχ hEnds hRight hEven hDeriv hDerivCont hSecond HT HS hL
      hi hm ell j hMid hdEq hg
    refine mem_iUnion.mpr ⟨D,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact hB.mono (fun z hz => by
      by_cases h : z∈range (physicalMomentPoint a b χ)
      · exact Or.inl h
      · exact Or.inr (hz h))
  have hDir : Directed (fun x y : Set ℂ => x⊆y) O := by
    intro x y
    refine ⟨max x y, interior_mono ?_,interior_mono ?_⟩
    · intro z hz
      change z∈range (physicalMomentPoint a b χ) ∨ ‖(H z).ofLp j‖≤x at hz
      change z∈range (physicalMomentPoint a b χ) ∨ ‖(H z).ofLp j‖ ≤ max x y
      exact hz.imp id (fun h => h.trans (le_max_left _ _))
    · intro z hz
      change z∈range (physicalMomentPoint a b χ) ∨ ‖(H z).ofLp j‖≤y at hz
      change z∈range (physicalMomentPoint a b χ) ∨ ‖(H z).ofLp j‖ ≤ max x y
      exact hz.imp id (fun h => h.trans (le_max_right _ _))
  obtain ⟨D,hDO⟩ := hS.elim_directed_cover O (fun _ => isOpen_interior) hCover hDir
  obtain ⟨e,he,hE⟩ := hS.exists_thickening_subset_open (show IsOpen (O D) from isOpen_interior) hDO
  refine ⟨max 1 D,lt_of_lt_of_le zero_lt_one (le_max_left _ _),e,he,?_⟩
  intro x hx t ht hOff
  have hDist : dist (cartPoint x t) (γ x)=|t-y| := by
    rw [dist_eq_norm]
    have hEq : cartPoint x t-γ x = I*((t-y:ℝ):ℂ) := by
      dsimp only [cartPoint,γ]
      push_cast
      ring
    rw [hEq,Complex.norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have htS : cartPoint x t ∈ thickening e S :=
    Metric.mem_thickening_iff.mpr ⟨γ x,⟨x,hx,rfl⟩,by rwa [hDist]⟩
  have hH : cartPoint x t∈{z : ℂ | z∈range (physicalMomentPoint a b χ) ∨ ‖(H z).ofLp j‖≤D} :=
    interior_subset (hE htS)
  change cartPoint x t∈range (physicalMomentPoint a b χ) ∨ ‖(H (cartPoint x t)).ofLp j‖≤D at hH
  exact (hH.resolve_left hOff).trans (le_max_right _ _)

/-- Compatibility: the result only needs the literal cut continuity. -/
theorem actual_stopped_H_uniform_on_nonreal_horizontal_section_off_tips
    (E : Bool→CauchyLensEndpointAssemblyData) (Q : Scales) (F F₁ F₂ Z₁ : Bool→ℂ→ℂ)
    {q p : ℕ} (hq : 0<q) (τ : ℝ) (hX : 0<Real.pi*Real.exp (4*τ)) (c : Fin p→ℂ)
    {a b u h R lam dTube Xr δ Kmax ρ M Lcap : ℝ} {χ χ'' : ℝ→ℝ} {w : ℂ}
    (C : ∀ t : Bool, Chart Q (E t).chart.tip (F t) (F₁ t) (F₂ t) (E t).chart.Z
      (Z₁ t) (LensHorizontalOverlap.sideSign t))
    (hTip : ∀ t : Bool, (E t).chart.tip=cartPoint a (if t then b else -b))
    (hRadius : ∀ t : Bool, (E t).ρ=ρ)
    (hOut : ∀ t : Bool, (E t).o = if t then I else -I)
    (hρ : ρ∈Ioc 0 Q.ρmax) (hρb : ρ<b) (hSmall : 2*Q.c₁≤Q.C₁) (hu : 0<u)
    (hρR : ρ≤Q.R) (hρS : Q.U*ρ≤Q.S)
    (hM : max 1 (max (Q.V*(2*Q.C₁)) (Q.c₁/Q.m)) < M)
    (hPad : Q.V*(Q.c₁*ρ)≤d8AxisFixedWidth Q)
    (hWidth : Q.c₁*ρ≤(Q.t₁-Q.t₀)/2)
    (hOrder : d8ActualStoppedLensSeam E Q false≤d8ActualStoppedLensSeam E Q true)
    (hAxis : ∀ (tip : Bool) t, t∈Icc 0 Q.S → (E tip).chart.Z (-(t:ℂ))∈curvedCut b χ)
    (hχm : Measurable χ) (hχ : ContinuousOn χ (Icc (-b) b))
    (hEnds : χ (-b)=a ∧ χ b=a) (hRight : ∀ y∈Ioo (-b) b, a<χ y)
    (hEven : ∀ y∈Ioo (-b) b, χ (-y)=χ y)
    (hDeriv : ∀ y∈Ioo (-b) b, HasDerivAt χ (deriv χ y) y)
    (hDerivCont : ContinuousOn (deriv χ) (Ioo (-b) b))
    (hSecond : ∀ y∈Ioo (-b) b, HasDerivAt (deriv χ) (χ'' y) y)
    (HT : PhysicalCutTubeClearance a δ Kmax dTube ρ M 128 (curvedCut b χ))
    (HS : SzegoLocalTubeData a b Xr Lcap (δ/2) (physicalSzegoDerivativeCap δ)
      (physicalSzegoValueCap δ Kmax) χ (deriv χ) (weightLog dTube)
      (physicalCutTube (curvedCut b χ) (M*ρ)) (physicalWeightLogDomain dTube) (physicalSzegoGuard a))
    (hL : 0≤Lcap)
    (ell : ℂ) (j : Fin 2) (l r y s : ℝ) (hy : y≠0) (hs : 0<s) :
    let ε := (mellinW q (Real.pi*Real.exp (4*τ)) hq hX)⁻¹
    let d := 4*(q:ℝ)*ε
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let yL := d8ActualStoppedLensSeam E Q false
    let yU := d8ActualStoppedLensSeam E Q true
    let G := d8ActualStoppedLensMiddleAbscissa E Q ρ χ
    let K := {x : ℝ | x∈Icc l r ∧
      s≤‖cartPoint x y-(E false).chart.tip‖ ∧
      s≤‖cartPoint x y-(E true).chart.tip‖}
    (∀ y∈Icc yL yU, y∈Icc (-b) b ∧ ∀ bank : Bool, |G bank y-χ y|≤(max (Q.c₁/Q.m) 1)*ρ) →
    dTube=d →
    Integrable (physicalMomentDensity a b χ (deriv χ) (kernelPolynomial c)
      (scaledMellinWeight q τ d)) →
    ∃ D>0, ∃ e>0, ∀ x∈K, ∀ t : ℝ, |t-y|<e →
      cartPoint x t∉range (physicalMomentPoint a b χ) →
      ‖(H (cartPoint x t)).ofLp j‖≤D := by
  exact @actual_stopped_H_uniform_on_nonreal_horizontal_section_off_tips_of_local_continuity
    E Q F F₁ F₂ Z₁ q p hq τ hX c
    a b u h R lam dTube Xr δ Kmax ρ M
    Lcap χ χ'' w C hTip hRadius hOut hρ hρb hSmall hu
    hρR hρS hM hPad hWidth hOrder hAxis hχ hEnds hRight hEven hDeriv
    hDerivCont hSecond HT HS hL ell j l r y s hy
    hs

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_uniform_on_nonreal_horizontal_section_off_tips

#print axioms Nuttall.DeficitI.actual_stopped_H_uniform_on_nonreal_horizontal_section_off_tips_of_local_continuity
