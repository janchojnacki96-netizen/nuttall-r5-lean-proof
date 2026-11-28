import Nuttall.FiniteSignVariationCounting
import Mathlib.Data.List.OfFn

namespace Nuttall

/-- Joining ordered disjoint samples retains the sign changes counted
inside each sample. All selected times remain positive and nonzero. -/
theorem exists_ordered_sample_of_bands {f : ℝ → ℝ} {bands : List (List ℝ)}
    (hbands : bands.Pairwise (fun xs ys => ∀ x ∈ xs, ∀ y ∈ ys, x < y))
    (hmono : ∀ xs ∈ bands, xs.Pairwise (· < ·))
    (hpos : ∀ xs ∈ bands, ∀ x ∈ xs, 0 < x)
    (hnz : ∀ xs ∈ bands, ∀ x ∈ xs, f x ≠ 0) :
    ∃ (n : ℕ) (ts : Fin n → ℝ),
      StrictMono ts ∧ (∀ i, 0 < ts i) ∧ (∀ i, f (ts i) ≠ 0) ∧
      (bands.map (fun xs => (xs.map f).signVariations)).sum ≤
        (List.ofFn (fun i => f (ts i))).signVariations := by
  let ts := bands.flatten
  have hp (x : ℝ) (hx : x ∈ ts) : 0 < x := by
    obtain ⟨xs,hxs,hx'⟩ := List.mem_flatten.mp hx
    exact hpos xs hxs x hx'
  have hz (x : ℝ) (hx : x ∈ ts) : f x ≠ 0 := by
    obtain ⟨xs,hxs,hx'⟩ := List.mem_flatten.mp hx
    exact hnz xs hxs x hx'
  have hts : ts.Pairwise (· < ·) := List.pairwise_flatten.mpr ⟨hmono,hbands⟩
  have hvis :
      (bands.map (fun xs => (xs.map f).signVariations)).sum ≤ (ts.map f).signVariations := by
    unfold ts
    clear hp hz hts hbands hmono hpos ts
    induction bands with
    | nil => simp
    | cons xs ys ih =>
      have hnz₁ : ∀ x ∈ xs.map f, x ≠ 0 := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
        exact hnz xs (by simp) x hx
      have hnz₂ : ∀ x ∈ ys.flatten.map f, x ≠ 0 := by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
        obtain ⟨zs,hzs,hxz⟩ := List.mem_flatten.mp hx
        exact hnz zs (List.mem_cons_of_mem _ hzs) x hxz
      simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.map_append]
      exact (Nat.add_le_add_left (ih fun zs hzs => hnz zs (List.mem_cons_of_mem _ hzs)) _).trans
        (signVariations_add_le_append _ _ hnz₁ hnz₂)
  refine ⟨ts.length,ts.get,?_,fun i => hp _ (List.get_mem _ _),
    fun i => hz _ (List.get_mem _ _),?_⟩
  · change ∀ ⦃i j : Fin ts.length⦄, i < j → ts.get i < ts.get j
    rw [← List.pairwise_ofFn, List.ofFn_get]
    exact hts
  · change _ ≤ (List.ofFn (f ∘ ts.get)).signVariations
    rwa [← List.map_ofFn, List.ofFn_get]

#print axioms exists_ordered_sample_of_bands

end Nuttall
