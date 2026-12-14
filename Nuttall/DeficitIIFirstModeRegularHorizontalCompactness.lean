import Nuttall.DeficitIActualStoppedHUniformNonrealHorizontalSection

namespace Nuttall.DeficitII
open Nuttall.DeficitI TruncatedDeformation
open Complex Set Filter Metric MeasureTheory
open scoped Topology
noncomputable section

/-- Weight-independent compactness on a fixed nonreal horizontal
slice. The only possible exclusions from the local bound are the same
source points; no new bank or circle label is introduced. -/
theorem firstMode_uniform_nonreal_horizontal_bound_of_nontip_ambient
    (H : ℂ→ℂ) (Bad : Set ℂ) (tipPoint : Bool→ℂ)
    (l r y s : ℝ) (hy : y≠0) (hs : 0<s)
    (hLoc : ∀ z : ℂ, z.im≠0 → (∀ tip : Bool, z≠tipPoint tip) →
      ∃ D : ℝ, ∀ᶠ w in 𝓝 z, w∉Bad → ‖H w‖≤D) :
    let K := {x : ℝ | x∈Icc l r ∧ s≤‖cartPoint x y-tipPoint false‖ ∧
      s≤‖cartPoint x y-tipPoint true‖}
    ∃ D>0, ∃ e>0, ∀ x∈K, ∀ t : ℝ, |t-y|<e →
      cartPoint x t∉Bad → ‖H (cartPoint x t)‖≤D := by
  intro K
  let γ := fun x : ℝ => cartPoint x y
  have hγ : Continuous γ := by
    change Continuous (fun x : ℝ => (x:ℂ)+I*(y:ℂ))
    exact Complex.continuous_ofReal.add continuous_const
  let S := γ '' K
  have hK : IsCompact K := by
    have h0 : IsClosed {x : ℝ | s ≤ ‖γ x-tipPoint false‖} :=
      isClosed_le continuous_const (hγ.sub continuous_const).norm
    have h1 : IsClosed {x : ℝ | s ≤ ‖γ x-tipPoint true‖} :=
      isClosed_le continuous_const (hγ.sub continuous_const).norm
    exact isCompact_Icc.inter_right (h0.inter h1)
  have hS : IsCompact S := hK.image hγ
  let O (D : ℝ) := interior {z : ℂ | z∈Bad ∨ ‖H z‖≤D}
  have hCover : S ⊆ ⋃ D : ℝ, O D := by
    rintro z ⟨x,hx,rfl⟩
    have hm (tip : Bool) : γ x≠tipPoint tip := by
      have hh : s≤‖γ x-tipPoint tip‖ := by
        cases tip
        · exact hx.2.1
        · exact hx.2.2
      exact sub_ne_zero.mp (norm_pos_iff.mp (hs.trans_le hh))
    have hi : (γ x).im≠0 := by simpa only [γ,cartPoint_im] using hy
    obtain ⟨D,hB⟩ := hLoc (γ x) hi hm
    refine mem_iUnion.mpr ⟨D,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact hB.mono (fun z hz => by
      by_cases h : z∈Bad
      · exact Or.inl h
      · exact Or.inr (hz h))
  have hDir : Directed (fun x y : Set ℂ => x⊆y) O := by
    intro x y
    refine ⟨max x y, interior_mono ?_,interior_mono ?_⟩
    · intro z hz
      change z∈Bad ∨ ‖H z‖≤x at hz
      change z∈Bad ∨ ‖H z‖ ≤ max x y
      exact hz.imp id (fun h => h.trans (le_max_left _ _))
    · intro z hz
      change z∈Bad ∨ ‖H z‖≤y at hz
      change z∈Bad ∨ ‖H z‖ ≤ max x y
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
  have hH : cartPoint x t∈{z : ℂ | z∈Bad ∨ ‖H z‖≤D} :=
    interior_subset (hE htS)
  change cartPoint x t∈Bad ∨ ‖H (cartPoint x t)‖≤D at hH
  exact (hH.resolve_left hOff).trans (le_max_right _ _)

end
end Nuttall.DeficitII
