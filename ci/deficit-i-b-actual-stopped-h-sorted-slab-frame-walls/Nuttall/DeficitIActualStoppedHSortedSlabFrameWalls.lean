import Nuttall.DeficitIActualStoppedHSortedTrimmedSlabCauchy

namespace Nuttall.DeficitI
open Complex Set Filter MeasureTheory TruncatedDeformation LensCommonCollar
open scoped Interval Topology
noncomputable section

/-- On a square-frame wall, the completed adjacent face agrees with
literal H by its ambient ordinary continuity. The sorted frame
graphs are genuinely the constants ±T on the full regular band,
so their derivatives vanish and their flux is the same upward
vertical integral used by the verified large-square decay. -/
theorem actual_stopped_H_sorted_slab_frame_walls_eq_literal
    (E : Bool → CauchyLensEndpointAssemblyData) (Q : Scales) (F : Bool → ℂ → ℂ)
    (q p : ℕ) (a b u h R lam d ε ρ : ℝ) (χ : ℝ → ℝ) (c : Fin p → ℂ) (ell : ℂ)
    (k : Fin 2) (pole : ℂ) (T : ℝ) {n : ℕ}
    (X X₁ : Fin (n+2) → ℝ → ℝ) {lo hi α β : ℝ}
    (hα : lo<α) (hαβ : α<β) (hβ : β<hi)
    (hFirst : ∀ y∈Ioo lo hi, X 0 y = -T)
    (hLast : ∀ y∈Ioo lo hi, X (Fin.last (n+1)) y = T)
    (hJet : ∀ e y, y∈Ioo lo hi → HasDerivAt (X e) (X₁ e y) y)
    (hO : ∀ t∈Ioo lo hi, StrictMono (fun e => X e t)) :
    let H := fun z => (d8ActualStoppedH E Q F q p a b u h R lam d ε ρ χ c ell z).ofLp k
    let W := fun z => H z/(z-pole)
    let G := fun i : Fin (n+1) => extendFrom (physicalHorizontalStripFace X α β i) H
    (∀ y∈Icc α β, ContinuousAt H (cartPoint (-T) y) ∧ ContinuousAt H (cartPoint T y)) →
    graphUpward (fun z => G (Fin.last n) z/(z-pole)) α β
        (X (Fin.last n).succ) (X₁ (Fin.last n).succ) =
      (∫ y in α..β, W (cartPoint T y)*I) ∧
    graphUpward (fun z => G 0 z/(z-pole)) α β (X (0 : Fin (n+1)).castSucc)
        (X₁ (0 : Fin (n+1)).castSucc) =
      (∫ y in α..β, W (cartPoint (-T) y)*I) := by
  intro H W G hC
  have hY (y : ℝ) (hy : y∈Icc α β) : y∈Ioo lo hi :=
    ⟨hα.trans_le hy.1,hy.2.trans_lt hβ⟩
  have hXL : (0 : Fin (n+1)).castSucc = (0 : Fin (n+2)) := Fin.ext rfl
  have hXR : (Fin.last n).succ = Fin.last (n+1) := Fin.ext rfl
  have hZero (e : Fin (n+2)) (u : ℝ) (he : ∀ y∈Ioo lo hi, X e y=u)
      (y : ℝ) (hy : y∈Icc α β) : X₁ e y=0 := by
    have hNear : X e =ᶠ[𝓝 y] (fun _ : ℝ => u) := by
      filter_upwards [Ioo_mem_nhds (hY y hy).1 (hY y hy).2] with t ht
      exact he t ht
    have hZ : HasDerivAt (X e) 0 y :=
      (hasDerivAt_const y u).congr_of_eventuallyEq hNear
    exact (hJet e y (hY y hy)).unique hZ
  have hX (e : Fin (n+2)) : ContinuousOn (X e) (Icc α β) :=
    fun y hy => (hJet e y (hY y hy)).continuousAt.continuousWithinAt
  have hWidth (i : Fin (n+1)) (y : ℝ) (hy : y∈Icc α β) :
      X i.castSucc y<X i.succ y :=
    hO y (hY y hy) (show i.castSucc < i.succ from by change i.val < i.val+1; omega)
  have hG_R (y : ℝ) (hy : y∈Icc α β) : G (Fin.last n) (cartPoint T y)=H (cartPoint T y) := by
    let P := cartPoint T y
    have hz : P∈physicalClosedHorizontalStripFace X α β (Fin.last n) := by
      have hx : X (Fin.last n).succ y=T := by rw [hXR]; exact hLast y (hY y hy)
      have hLE := (hWidth (Fin.last n) y hy).le
      rw [hx] at hLE
      change P.im∈Icc α β ∧ P.re∈Icc (X (Fin.last n).castSucc P.im) (X (Fin.last n).succ P.im)
      simpa only [P,cartPoint_re,cartPoint_im,hx] using And.intro hy
        (show T∈Icc (X (Fin.last n).castSucc y) T from ⟨hLE,le_rfl⟩)
    exact extendFrom_eq (physical_closed_band_face_subset_closure X hαβ _
      (hX _) (hX _) (hWidth _) hz) ((hC y hy).2.continuousWithinAt)
  have hG_L (y : ℝ) (hy : y∈Icc α β) : G 0 (cartPoint (-T) y)=H (cartPoint (-T) y) := by
    let P := cartPoint (-T) y
    have hz : P∈physicalClosedHorizontalStripFace X α β (0 : Fin (n+1)) := by
      have hx : X (0 : Fin (n+1)).castSucc y = -T := by rw [hXL]; exact hFirst y (hY y hy)
      have hLE := (hWidth (0 : Fin (n+1)) y hy).le
      rw [hx] at hLE
      change P.im∈Icc α β ∧ P.re∈Icc (X (0 : Fin (n+1)).castSucc P.im) (X (0 : Fin (n+1)).succ P.im)
      simpa only [P,cartPoint_re,cartPoint_im,hx] using And.intro hy
        (show -T∈Icc (-T) (X (0 : Fin (n+1)).succ y) from ⟨le_rfl,hLE⟩)
    exact extendFrom_eq (physical_closed_band_face_subset_closure X hαβ _
      (hX _) (hX _) (hWidth _) hz) ((hC y hy).1.continuousWithinAt)
  have hCart (x y : ℝ) : cartPoint x y=(x:ℂ)+(y:ℂ)*I := by unfold cartPoint; ring
  constructor
  · unfold graphUpward
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : y∈Icc α β := by simpa only [uIcc_of_le hαβ.le] using hy
    simp only [hXR,hLast y (hY y hy'),hZero _ T hLast y hy',Complex.ofReal_zero,zero_add]
    rw [← hCart T y]
    change I*(G (Fin.last n) (cartPoint T y)/(cartPoint T y-pole))=_
    rw [hG_R y hy']
    exact mul_comm _ _
  · unfold graphUpward
    apply intervalIntegral.integral_congr
    intro y hy
    have hy' : y∈Icc α β := by simpa only [uIcc_of_le hαβ.le] using hy
    simp only [hXL,hFirst y (hY y hy'),hZero _ (-T) hFirst y hy',Complex.ofReal_zero,zero_add]
    rw [← hCart (-T) y]
    change I*(G 0 (cartPoint (-T) y)/(cartPoint (-T) y-pole))=_
    rw [hG_L y hy']
    exact mul_comm _ _

end
end Nuttall.DeficitI
