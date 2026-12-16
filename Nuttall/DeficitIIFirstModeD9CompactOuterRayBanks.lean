import Nuttall.DeficitIIFirstModeD9OuterRayBankLimits

namespace Nuttall.DeficitII
open Complex Set Filter MeasureTheory Nuttall.DeficitI TruncatedDeformation
open CurvedRoot LensCommonCollar LowerEndpointGraph SzegoLocalTubeBound HomogeneousRow
open scoped Topology Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Both exterior Hilbert-row banks along the actual compact initial
ray panel are bounded. The raw representation works at the attachment
and does not assert which stopped branch is selected at that point. -/
theorem firstMode_vertical_outer_banks_compact_of_actual_data
    {q p : ℕ} {a b u h R lam d ε ρ T Xr L η B K : ℝ} {ell : ℂ}
    {χ : ℝ → ℝ} {U V W : Set ℂ} (c : Fin p → ℂ) (tip : Bool)
    (HS : SzegoLocalTubeData a b Xr L η B K χ (deriv χ) (firstModeLog d) U V W)
    (hu : 0<u) (hd : 0<d) (hρ : 0<ρ)
    (hI : Integrable (firstModeSourceDensity q p a b d ε χ c)) :
    let z := fun s : ℝ => cartPoint a (if tip then b+(ρ+s) else -b-(ρ+s))
    let S := firstModeLipRawRow q p a b u h R lam d ε χ c ell none
    ∃ Bp Bm : ℝ → D8Row, ∃ M : ℝ, 0≤M ∧
      ∀ s∈Icc 0 T,
        Tendsto S (𝓝[{w : ℂ | w.re<a}] (z s)) (𝓝 (Bp s)) ∧
        Tendsto S (𝓝[{w : ℂ | a<w.re}] (z s)) (𝓝 (Bm s)) ∧
        ‖Bp s‖ ≤ M ∧ ‖Bm s‖ ≤ M := by
  classical
  intro z S
  let Ls : Set ℂ := {w | w.re<a}
  let Rs : Set ℂ := {w | a<w.re}
  obtain ⟨Bp,Bm,M,_,hRaw⟩ :=
    firstMode_vertical_raw_banks_compact_of_actual_data
      (ell:=ell) (T:=T) c tip HS hu hd hρ hI
  let B₁ : ℝ → D8Row :=
    fun s => WithLp.toLp 2 (Bp s ᵥ* firstModeOuterModelInv a b d χ (z s))
  let B₂ : ℝ → D8Row :=
    fun s => WithLp.toLp 2 (Bm s ᵥ* firstModeOuterModelInv a b d χ (z s))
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
  have hCut (s : ℝ) (hs : s∈Icc 0 T) : z s∉curvedCut b χ := by
    intro hz
    have hi := hz.1
    change (cartPoint a (if tip then b+(ρ+s) else -b-(ρ+s))).im∈Icc (-b) b at hi
    rw [cartPoint_im] at hi
    cases tip
    · simp only [Bool.false_eq_true,if_false] at hi
      linarith only [hi.1,hρ,hs.1]
    · simp only [if_true] at hi
      linarith only [hi.2,hρ,hs.1]
  have h₁ (s) (hs : s∈Icc 0 T) : Tendsto S (𝓝[Ls] (z s)) (𝓝 (B₁ s)) :=
    firstMode_lip_raw_row_tendsto_of_lens_row c HS (hCut s hs) nhdsWithin_le_nhds (hRaw s hs).1
  have h₂ (s) (hs : s∈Icc 0 T) : Tendsto S (𝓝[Rs] (z s)) (𝓝 (B₂ s)) :=
    firstMode_lip_raw_row_tendsto_of_lens_row c HS (hCut s hs) nhdsWithin_le_nhds (hRaw s hs).2.1
  obtain ⟨m,hm,hM⟩ := firstMode_ordinary_bank_norm_bound_of_whole_side_limits
    isCompact_Icc hZ.continuousOn (fun s _ => hL s) h₁
  obtain ⟨n,_,hN⟩ := firstMode_ordinary_bank_norm_bound_of_whole_side_limits
    isCompact_Icc hZ.continuousOn (fun s _ => hR s) h₂
  exact ⟨B₁,B₂,max m n,hm.trans (le_max_left _ _),fun s hs =>
    ⟨h₁ s hs,h₂ s hs,(hM s hs).trans (le_max_left _ _),(hN s hs).trans (le_max_right _ _)⟩⟩

end
end Nuttall.DeficitII
