import Nuttall.DeficitIActualStoppedNativeSortedNormalSideFilter

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory LensCommonCollar TruncatedDeformation
open scoped Topology Interval
noncomputable section

set_option maxHeartbeats 2900000 in
/-- The literal signed normal traces on an actual regular native
fragment are exactly the two completed stopped-H rows used by
the Cauchy flux. The statement allows C's ordinary normal path or
D's certified cofinal sequences and does not upgrade any trace. -/
theorem actual_stopped_H_native_trim_AE_banks_from_actual_probes
    {ν : Type*} {l : Filter ν} [l.NeBot]
    (probe : Bool → ν → ℝ) (hProbe : ∀ f : Bool, Tendsto (probe f) l (𝓝[>] (0:ℝ)))
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (M : Bool → D8StoppedLipParent → CauchyAnalyticSource) (Rarc : D8StoppedArcRefinement M)
    (j : D8StoppedArcIndex E M Rarc) (σ τ : ℝ) (hσ : σ≠0) (hτ : τ=1 ∨ τ= -1)
    (Hplus Hminus : ℝ → D8Row)
    {n : ℕ} (X X₁ : Fin (n+2) → ℝ → ℝ) (i : Fin n)
    {α β : ℝ} (hαβ : α<β) (s₀ s₁ : ℝ)
    (hX : ∀ e, ContinuousOn (X e) (Icc α β))
    (hO : ∀ t∈Icc α β, StrictMono (fun e => X e t)) :
    let A := CauchyPhysicalNativeCells.physicalSource (d8StoppedArcParents E M Rarc) j
    let mid := i.castSucc.succ
    let H := d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell
    let W := fun z => WithLp.toLp 2 (fun k : Fin 2 =>
      extendFrom (physicalHorizontalStripFace X α β i.castSucc) (fun v => (H v).ofLp k) z)
    let B := fun z => WithLp.toLp 2 (fun k : Fin 2 =>
      extendFrom (physicalHorizontalStripFace X α β i.succ) (fun v => (H v).ofLp k) z)
    (∀ s∈uIcc s₀ s₁, let P := A.point s; let v := A.tangent s
      P.im∈Icc α β ∧ P.re=X mid P.im ∧ v.re=X₁ mid P.im*v.im ∧ 0<τ*v.im) →
    (∀ y∈Icc α β, HasDerivAt (X mid) (X₁ mid y) y) →
    (∀ y∈Icc α β, ∀ k : Fin 2, ∃ w e : ℂ,
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | z.re<X mid z.im}] (cartPoint (X mid y) y)) (𝓝 w) ∧
      Tendsto (fun z => (H z).ofLp k) (𝓝[{z : ℂ | X mid z.im<z.re}] (cartPoint (X mid y) y)) (𝓝 e)) →
    (∀ᵐ s ∂(volume : Measure ℝ), s∈uIoc s₀ s₁ → ∀ k : Fin 2,
      Tendsto (fun t => (H (openedLipPhysicalNormal (A.point s) (A.tangent s) σ (probe true t))).ofLp k)
        l (𝓝 ((Hplus s).ofLp k)) ∧
      Tendsto (fun t => (H (openedLipPhysicalNormal (A.point s) (A.tangent s) (-σ) (probe false t))).ofLp k)
        l (𝓝 ((Hminus s).ofLp k))) →
    ∀ᵐ s ∂(volume : Measure ℝ), s∈uIoc s₀ s₁ →
      Hplus s=(if 0<σ*τ then W (A.point s) else B (A.point s)) ∧
      Hminus s=(if 0<σ*τ then B (A.point s) else W (A.point s)) := by
  intro A mid H W B hGeom hJet hBanks hNormal
  have hτN : τ≠0 := by rcases hτ with he|he <;> rw [he] <;> norm_num
  have hNZ : σ*τ≠0 := mul_ne_zero hσ hτN
  filter_upwards [hNormal] with s hN
  intro hs
  obtain ⟨hy,hx,hSlope,hSign⟩ := hGeom s (uIoc_subset_uIcc hs)
  let P := A.point s
  have hP : cartPoint (X mid P.im) P.im=P :=
    Complex.ext ((cartPoint_re _ _).trans hx.symm) (cartPoint_im _ _)
  have hCoord (k : Fin 2) :
      ((Hplus s).ofLp k = if 0<σ*τ then (W P).ofLp k else (B P).ofLp k) ∧
      ((Hminus s).ofLp k = if 0<(-σ)*τ then (W P).ofLp k else (B P).ofLp k) := by
    obtain ⟨w,e,hW,hE⟩ := hBanks P.im hy k
    rw [hP] at hW hE
    obtain ⟨hp,hm⟩ := hN hs k
    exact ⟨actual_stopped_H_sorted_native_probe_value_eq_completed_face
      (probe true) (hProbe true) E Q F q p a b u h R lam d ε ρ χ c ell M Rarc j s σ τ
      hτ hσ k X X₁ i hαβ hX hO w e ((Hplus s).ofLp k)
      hy hx (hJet P.im hy) hSlope hSign hW hE hp,
      actual_stopped_H_sorted_native_probe_value_eq_completed_face
      (probe false) (hProbe false) E Q F q p a b u h R lam d ε ρ χ c ell M Rarc j s (-σ) τ
      hτ (neg_ne_zero.mpr hσ) k X X₁ i hαβ hX hO w e ((Hminus s).ofLp k)
      hy hx (hJet P.im hy) hSlope hSign hW hE hm⟩
  by_cases hpos : 0<σ*τ
  · have hn : ¬ 0<(-σ)*τ := by rw [neg_mul]; exact not_lt_of_ge (neg_nonpos.mpr hpos.le)
    simp only [if_pos hpos]
    exact ⟨(WithLp.ofLp_injective 2) (funext fun k => by simpa only [if_pos hpos] using (hCoord k).1),
      (WithLp.ofLp_injective 2) (funext fun k => by simpa only [if_neg hn] using (hCoord k).2)⟩
  · have hn : 0<(-σ)*τ := by
      rw [neg_mul,neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt hpos) hNZ
    simp only [if_neg hpos]
    exact ⟨(WithLp.ofLp_injective 2) (funext fun k => by simpa only [if_neg hpos] using (hCoord k).1),
      (WithLp.ofLp_injective 2) (funext fun k => by simpa only [if_pos hn] using (hCoord k).2)⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_stopped_H_native_trim_AE_banks_from_actual_probes
