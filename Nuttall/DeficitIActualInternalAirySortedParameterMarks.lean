import Nuttall.DeficitIActualInternalAiryCriticalEndpointHeights
import Nuttall.DeficitIActualInternalAiryInterfacesHorizontalFinite
import Mathlib.Data.Finset.Sort

namespace Nuttall.DeficitI
open Complex Set Metric TruncatedDeformation LensCommonCollar
noncomputable section

set_option maxHeartbeats 2400000 in
/-- Pull the shared finite schedule back to one literal clipped
internal Airy arc. All preimages of one height are included, even
when several are on the same oblique. Adjacent parameter gaps meet
no event height or horizontal tangency. -/
theorem actual_internalAiry_sorted_parameter_marks
    (E : CauchyLensEndpointAssemblyData) (Q : Scales)
    {L F F₁ F₂ : ℂ→ℂ} {σ dlo dhi : ℝ}
    (D : PhysicalEndpointInverseCertificate E.chart.tip L Q.R Q.S dlo dhi Q.K)
    (C : Chart Q E.chart.tip F F₁ F₂ D.Z D.Z₁ σ)
    (hZ : E.chart.Z=D.Z) (hRadius : E.chart.R=Q.S)
    (hCut : Q.C₁*E.ρ<Q.S)
    (hSeed : ∀ k : Bool, ∃ t : ℝ, t∈Ioo (-E.chart.R) E.chart.R ∧ (E.chart.velocity k t).im≠0)
    (j : Bool⊕Bool) {e : ℝ} (he : e∈Ioo 0 (Q.C₁*E.ρ))
    {levels : Set ℝ} (hLevels : levels.Finite) :
    let v := actualInternalAiryDirection j
    let γ : ℝ→ℂ := fun t => D.Z (v*(t:ℂ))
    let h : ℝ→ℝ := fun t => (γ t).im
    d8InternalAiryUnitAxis D v Q.C₁ E.ρ=γ '' Icc 0 e →
    h 0∈levels → h e∈levels →
    (∀ t∈Icc 0 e, deriv h t=0→h t∈levels) →
    ∃ n : ℕ, ∃ t : Fin (n+1)→ℝ,
      StrictMono t ∧ range t=Icc 0 e ∩ h ⁻¹' levels ∧
      t 0=0 ∧ t (Fin.last n)=e ∧
      (∀ i : Fin n, Icc (t i.castSucc) (t i.succ)⊆Icc 0 e ∧
        (∀ x∈Ioo (t i.castSucc) (t i.succ), h x∉levels ∧ deriv h x≠0)) := by
  intro v γ h hAxis hFirst hLast hStat
  classical
  let J := Icc (0:ℝ) e
  have hv : ‖v‖=1 := by
    cases j with
    | inl k => cases k <;> simp [v,actualInternalAiryDirection]
    | inr k => exact cauchyAiryLensDirection_unit k
  have hModel {t : ℝ} (ht : t∈J) : v*(t:ℂ)∈closedBall (0:ℂ) Q.S := by
    rw [mem_closedBall,dist_zero_right,Complex.norm_mul,hv,one_mul,Complex.norm_of_nonneg ht.1]
    exact ht.2.trans ((he.2.trans hCut).le)
  have hInject : InjOn γ J := by
    intro s hs t ht hEq
    have hψ : v*(s:ℂ)=v*(t:ℂ) := by
      have hh := congrArg (fun z : ℂ => L (z-E.chart.tip)) hEq
      change L (D.Z (v*(s:ℂ))-E.chart.tip)=L (D.Z (v*(t:ℂ))-E.chart.tip) at hh
      rw [(D.right _ (hModel hs)).2,(D.right _ (hModel ht)).2] at hh
      exact hh
    have hN := congrArg norm hψ
    simpa only [Complex.norm_mul,hv,one_mul,Complex.norm_of_nonneg hs.1,
      Complex.norm_of_nonneg ht.1] using hN
  have hAxisAll : d8InternalAiryUnitAxis D v Q.C₁ E.ρ⊆d8InternalAirySectorInterfaces D Q.C₁ E.ρ := by
    intro z hz
    cases j with
    | inl k =>
      cases k with
      | false => exact Or.inl (Or.inr hz)
      | true => exact Or.inl (Or.inl hz)
    | inr k =>
      have hz' : z∈d8InternalAiryOblique D k Q.C₁ E.ρ := by
        rw [d8InternalAiryOblique_eq_unitAxis]
        exact hz
      cases k with
      | false => exact Or.inr (Or.inl hz')
      | true => exact Or.inr (Or.inr hz')
  have hOne (y : ℝ) : (J ∩ h ⁻¹' ({y}:Set ℝ)).Finite := by
    have hX := actual_internalAirySectorInterfaces_horizontal_finite (ρ:=E.ρ) (y:=y)
      E Q D C hZ hRadius hCut hSeed
    apply hX.of_injOn (f:=fun t : ℝ => (γ t).re)
    · intro t ht
      have hf : (γ t).im=y := ht.2
      have hp : cartPoint (γ t).re y=γ t := by
        apply Complex.ext
        · exact cartPoint_re _ _
        · rw [cartPoint_im,hf]
      change cartPoint (γ t).re y∈d8InternalAirySectorInterfaces D Q.C₁ E.ρ
      rw [hp]
      apply hAxisAll
      rw [hAxis]
      exact ⟨t,ht.1,rfl⟩
    · intro s hs t ht hh
      apply hInject hs.1 ht.1
      apply Complex.ext
      · exact hh
      · exact (show (γ s).im=y from hs.2).trans (show (γ t).im=y from ht.2).symm
  let marks := J ∩ h ⁻¹' levels
  have hMarks : marks.Finite := by
    apply (hLevels.biUnion (t:=fun y => J ∩ h ⁻¹' ({y}:Set ℝ)) (fun y _ => hOne y)).subset
    intro t ht
    exact mem_iUnion_of_mem (h t) (mem_iUnion_of_mem ht.2 ⟨ht.1,rfl⟩)
  have hZmem : (0:ℝ)∈marks := ⟨⟨le_rfl,he.1.le⟩,hFirst⟩
  let m := hMarks.toFinset
  let n := m.card-1
  have hNonempty : m.Nonempty := ⟨0,hMarks.mem_toFinset.mpr hZmem⟩
  have hp : 0<m.card := Finset.card_pos.mpr hNonempty
  have hn : m.card=n+1 := by dsimp only [n]; omega
  let t : Fin (n+1)→ℝ := m.orderEmbOfFin hn
  have hRange : range t=marks := by
    change range (m.orderEmbOfFin hn)=marks
    rw [m.range_orderEmbOfFin hn]
    exact hMarks.coe_toFinset
  have ht (i : Fin (n+1)) : t i∈J := by
    have hh : t i∈range t := ⟨i,rfl⟩
    rw [hRange] at hh
    exact hh.1
  have hMono : StrictMono t := (m.orderEmbOfFin hn).strictMono
  have hStart : t 0=0 := by
    have hh : (0:ℝ)∈range t := by rw [hRange]; exact hZmem
    obtain ⟨k,hk⟩ := hh
    refine le_antisymm ?_ (ht 0).1
    rw [←hk]
    exact hMono.monotone (by exact Fin.zero_le k)
  have hStop : t (Fin.last n)=e := by
    have hh : e∈range t := by rw [hRange]; exact ⟨⟨he.1.le,le_rfl⟩,hLast⟩
    obtain ⟨k,hk⟩ := hh
    refine le_antisymm (ht (Fin.last n)).2 ?_
    rw [←hk]
    exact hMono.monotone (Fin.le_last k)
  refine ⟨n,t,hMono,hRange,hStart,hStop,?_⟩
  intro i
  have hSub : Icc (t i.castSucc) (t i.succ)⊆J := Icc_subset_Icc (ht _).1 (ht _).2
  refine ⟨hSub,?_⟩
  intro x hx
  have hXJ := hSub (Ioo_subset_Icc_self hx)
  have hNo : h x∉levels := by
    intro hm
    have hh : x∈range t := by rw [hRange]; exact ⟨hXJ,hm⟩
    obtain ⟨k,hk⟩ := hh
    by_cases hk' : k ≤ i.castSucc
    · apply (not_le_of_gt hx.1)
      rw [←hk]
      exact hMono.monotone hk'
    · have hk'' : i.succ ≤ k := by
        change i.val+1 ≤ k.val
        change ¬ (k.val ≤ i.val) at hk'
        omega
      apply (not_le_of_gt hx.2)
      rw [←hk]
      exact hMono.monotone hk''
  exact ⟨hNo,fun hd => hNo (hStat x hXJ hd)⟩

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_internalAiry_sorted_parameter_marks
