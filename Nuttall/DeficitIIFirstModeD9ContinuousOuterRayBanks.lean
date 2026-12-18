import Nuttall.DeficitIIFirstModeD9CompactOuterRayBanks

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation
open CurvedRoot LensCommonCollar LowerEndpointGraph SzegoLocalTubeBound HomogeneousRow
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The actual outer Hilbert row has continuous banks on the entire
open native ray. No measurability of a global stopped branch is used. -/
theorem firstMode_vertical_outer_banks_continuous_on_native_ray
    {q p : ℕ} {a b u h R lam d ε ρ Xr L η B K : ℝ} {ell : ℂ}
    {χ : ℝ → ℝ} {U V W : Set ℂ} (c : Fin p → ℂ) (tip : Bool)
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d) U V W)
    (hu : 0<u) (hd : 0<d) (hρ : 0<ρ)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c)) :
    let z := fun s : ℝ => cartPoint a (if tip then b+(ρ+s) else -b-(ρ+s))
    let S := firstModeLipRawRow q p a b u h R lam d ε χ c ell none
    ∃ Bp Bm : ℝ → D8Row,
      ContinuousOn Bp (Ioi 0) ∧ ContinuousOn Bm (Ioi 0) ∧
      ∀ s∈Ioi 0,
        Tendsto S (𝓝[{w : ℂ | w.re<a}] (z s)) (𝓝 (Bp s)) ∧
        Tendsto S (𝓝[{w : ℂ | a<w.re}] (z s)) (𝓝 (Bm s)) := by
  classical
  intro z S
  let Ls : Set ℂ := {w | w.re<a}
  let Rs : Set ℂ := {w | a<w.re}
  have hExist : ∀ s∈Ioi (0:ℝ), ∃ Ap Am : D8Row,
      Tendsto S (𝓝[Ls] (z s)) (𝓝 Ap) ∧ Tendsto S (𝓝[Rs] (z s)) (𝓝 Am) := by
    intro s hs
    obtain ⟨Bp,Bm,M,_,hB⟩ :=
      firstMode_vertical_outer_banks_compact_of_actual_data
        (ell:=ell) (T:=s) c tip HS hu hd hρ hI
    have hu := hB s ⟨le_of_lt hs,le_rfl⟩
    exact ⟨Bp s,Bm s,hu.1,hu.2.1⟩
  choose Bp Bm hB using hExist
  let B₁ : ℝ → D8Row := fun s => if hs : s∈Ioi 0 then Bp s hs else 0
  let B₂ : ℝ → D8Row := fun s => if hs : s∈Ioi 0 then Bm s hs else 0
  have hZ : Continuous z := by
    dsimp [z]
    cases tip <;> simp only [Bool.false_eq_true,if_false,if_true] <;> unfold cartPoint <;> fun_prop
  have hL (s : ℝ) : (𝓝[Ls] (z s)).NeBot := by
    let y := if tip then b+(ρ+s) else -b-(ρ+s)
    let w := fun v : ℝ => cartPoint (a-v) y
    have hc : Continuous w := by unfold w cartPoint; fun_prop
    have ht : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 (z s)) := by
      simpa only [w,y,z,sub_zero] using (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
    have hm : ∀ᶠ v in 𝓝[>] (0:ℝ), w v∈Ls := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      have hp : 0<v := hv
      change (cartPoint (a-v) y).re<a
      rw [cartPoint_re]
      linarith
    have hW : Tendsto w (𝓝[>] (0:ℝ)) (𝓝[Ls] (z s)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht,hm⟩
    exact (show (Filter.map w (𝓝[>] (0:ℝ))).NeBot from inferInstance).mono hW
  have hR (s : ℝ) : (𝓝[Rs] (z s)).NeBot := by
    let y := if tip then b+(ρ+s) else -b-(ρ+s)
    let w := fun v : ℝ => cartPoint (a+v) y
    have hc : Continuous w := by unfold w cartPoint; fun_prop
    have ht : Tendsto w (𝓝[>] (0:ℝ)) (𝓝 (z s)) := by
      simpa only [w,y,z,add_zero] using (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)
    have hm : ∀ᶠ v in 𝓝[>] (0:ℝ), w v∈Rs := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      have hp : 0<v := hv
      change a<(cartPoint (a+v) y).re
      rw [cartPoint_re]
      linarith
    have hW : Tendsto w (𝓝[>] (0:ℝ)) (𝓝[Rs] (z s)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht,hm⟩
    exact (show (Filter.map w (𝓝[>] (0:ℝ))).NeBot from inferInstance).mono hW
  have h₁ (s) (hs : s∈Ioi 0) : Tendsto S (𝓝[Ls] (z s)) (𝓝 (B₁ s)) := by
    simpa only [B₁,dif_pos hs] using (hB s hs).1
  have h₂ (s) (hs : s∈Ioi 0) : Tendsto S (𝓝[Rs] (z s)) (𝓝 (B₂ s)) := by
    simpa only [B₂,dif_pos hs] using (hB s hs).2
  exact ⟨B₁,B₂,
    firstMode_ordinary_bank_continuousOn_of_whole_side_limits hZ.continuousOn (fun s _ => hL s) h₁,
    firstMode_ordinary_bank_continuousOn_of_whole_side_limits hZ.continuousOn (fun s _ => hR s) h₂,
    fun s hs => ⟨h₁ s hs,h₂ s hs⟩⟩

end
end Nuttall.DeficitII
