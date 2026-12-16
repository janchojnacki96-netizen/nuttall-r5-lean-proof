import Nuttall.DeficitIIFirstModeD9OrdinaryBankCompactBound

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- A compact physical boundary gives a single cap for eventual sample
values from local ambient envelopes. The sample index may still depend
on the boundary point and on the chosen approach. The guard can exclude
the original physical source, including contacts on the boundary. -/
theorem firstMode_compact_ambient_envelopes_uniform_on_probes
    {α β V : Type*} [TopologicalSpace β] [NormedAddCommGroup V]
    {l : Filter α} {K good : Set β} {H : β → V}
    (hK : IsCompact K)
    (hLocal : ∀ w∈K, ∃ M : ℝ, ∀ᶠ z in 𝓝 w, z∈good → ‖H z‖≤M) :
    ∃ B ≥ 0, ∀ w∈K, ∀ (P : α → β), Tendsto P l (𝓝 w) →
      (∀ᶠ n in l, P n ∈ good) → ∀ᶠ n in l, ‖H (P n)‖≤B := by
  classical
  have hh (w : β) (hw : w∈K) :
      ∃ (M : ℝ) (U : Set β), IsOpen U ∧ w∈U ∧
        ∀ z∈U, z∈good → ‖H z‖≤M := by
    obtain ⟨M,hM⟩ := hLocal w hw
    obtain ⟨U,hSub,hO,hU⟩ := mem_nhds_iff.mp hM
    exact ⟨M,U,hO,hU,fun z hz => hSub hz⟩
  choose M U hU using hh
  have hN (w : β) (hw : w∈K) : U w hw ∈ 𝓝 w :=
    (hU w hw).1.mem_nhds (hU w hw).2.1
  obtain ⟨I,hCover⟩ := hK.elim_nhds_subcover' U hN
  let cap (x : K) := |M x x.property|
  refine ⟨∑ x ∈ I, cap x,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro w hw P hP hGood
  obtain ⟨x,hx,hxw⟩ := Set.mem_iUnion₂.mp (hCover hw)
  have he : ∀ᶠ n in l, P n∈U x x.property :=
    hP.eventually ((hU x x.property).1.mem_nhds hxw)
  have hcap : cap x≤∑ y ∈ I, cap y :=
    Finset.single_le_sum (fun y (_ : y∈I) => abs_nonneg (M y y.property)) hx
  filter_upwards [he,hGood] with n hn hng
  exact ((hU x x.property).2.2 _ hn hng).trans ((le_abs_self _).trans hcap)

end
end Nuttall.DeficitII
