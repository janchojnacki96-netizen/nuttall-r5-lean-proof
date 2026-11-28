import Nuttall.ForwardDifferenceLimit
import Mathlib.Data.List.SignVariations
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.OrderClosed

namespace Nuttall

open Filter SignType Set
open scoped Topology ContDiff

/-- Strict signs survive pointwise convergence on a fixed finite list. The
sample is assumed to consist of nonzero limiting values. -/
theorem eventually_signVariations_eq_of_tendsto {α : Type*} {l : Filter α}
    {f : α → ℝ → ℝ} {g : ℝ → ℝ} (ts : List ℝ)
    (ht : ∀ t ∈ ts, Tendsto (fun a => f a t) l (𝓝 (g t)))
    (hnz : ∀ t ∈ ts, g t ≠ 0) :
    ∀ᶠ a in l, (ts.map (f a)).signVariations = (ts.map g).signVariations := by
  have hs : ∀ᶠ a in l, ts.map (fun t => sign (f a t)) = ts.map (fun t => sign (g t)) := by
    induction ts with
    | nil => exact Eventually.of_forall (fun _ => rfl)
    | cons t ts ih =>
      have hh := ht t (by simp)
      have hne := hnz t (by simp)
      have hsign : ∀ᶠ a in l, sign (f a t) = sign (g t) := by
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · filter_upwards [hh.eventually (eventually_lt_nhds hneg)] with a ha
          rw [sign_eq_neg_one_iff.2 ha, sign_eq_neg_one_iff.2 hneg]
        · filter_upwards [hh.eventually (eventually_gt_nhds hpos)] with a ha
          rw [sign_eq_one_iff.2 ha, sign_eq_one_iff.2 hpos]
      have htail := ih (fun t ht' => ht t (List.mem_cons_of_mem _ ht'))
        (fun t ht' => hnz t (List.mem_cons_of_mem _ ht'))
      filter_upwards [hsign, htail] with a ha ht'
      simp only [List.map_cons, ha, ht']
  filter_upwards [hs] with a ha
  apply List.signVariations_congr
  rw [List.map_map, List.map_map]
  exact ha

/-- A uniform finite variation bound passes to a limit on any finite sample
of strict limiting signs. -/
theorem signVariations_le_of_tendsto {α : Type*} {l : Filter α} [NeBot l]
    {f : α → ℝ → ℝ} {g : ℝ → ℝ} (ts : List ℝ) {p : ℕ}
    (ht : ∀ t ∈ ts, Tendsto (fun a => f a t) l (𝓝 (g t)))
    (hnz : ∀ t ∈ ts, g t ≠ 0)
    (hb : ∀ᶠ a in l, (ts.map (f a)).signVariations ≤ p) :
    (ts.map g).signVariations ≤ p := by
  obtain ⟨a, ha, hp⟩ := ((eventually_signVariations_eq_of_tendsto ts ht hnz).and hb).exists
  exact ha ▸ hp

/-- On points where the derivative is nonzero, a variation bound for
forward differences passes to the corresponding derivative. -/
theorem derivative_signVariations_le_of_forwardDifference {f : ℝ → ℝ} {n p : ℕ}
    (hf : ContDiff ℝ n f) (ts : List ℝ)
    (hnz : ∀ t ∈ ts, iteratedDeriv n f t ≠ 0)
    (hb : ∀ᶠ h : ℝ in 𝓝[>] 0,
      (ts.map ((fwdDiff h)^[n] f)).signVariations ≤ p) :
    (ts.map (iteratedDeriv n f)).signVariations ≤ p := by
  apply signVariations_le_of_tendsto ts (fun t _ => tendsto_normalized_fwdDiff hf t) hnz
  filter_upwards [self_mem_nhdsWithin, hb] with h hh hb'
  have h₀ : 0 < h := hh
  have hs : ∀ x : ℝ, sign (x/h^n) = sign x := by
    intro x
    rcases lt_trichotomy x 0 with hneg | heq | hpos
    · rw [sign_eq_neg_one_iff.2 (div_neg_of_neg_of_pos hneg (pow_pos h₀ _)),
        sign_eq_neg_one_iff.2 hneg]
    · simp [heq]
    · rw [sign_eq_one_iff.2 (div_pos hpos (pow_pos h₀ _)), sign_eq_one_iff.2 hpos]
  change (ts.map (fun t => (fwdDiff h)^[n] f t / h^n)).signVariations ≤ p
  rw [show ts.map (fun t => (fwdDiff h)^[n] f t / h^n) =
      (ts.map ((fwdDiff h)^[n] f)).map (fun x => x/h^n) by rw [List.map_map]; rfl,
    List.signVariations_map hs]
  exact hb'

#print axioms signVariations_le_of_tendsto
#print axioms derivative_signVariations_le_of_forwardDifference

end Nuttall
