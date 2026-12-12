import Nuttall.DeficitIActualTurnFiniteParameterEventMarks
import Nuttall.DeficitILensTransitionArgAnchor

namespace Nuttall.DeficitI
open Complex Set Metric LensCommonCollar LensEndpointAngles
open scoped Topology
noncomputable section

/-- On an actual horizontal event slice inside the true turn annulus,
the two angle threshold equalities occur at finitely many actual
native turn points. Neither a choice of one nearest root nor an
assumption of simple crossings is used. -/
theorem actual_turn_horizontal_angular_exception_finite
    {Q : Scales} {A : ℂ} {F F₁ F₂ Z Z₁ : ℂ→ℂ} {σ : ℝ}
    (D : Chart Q A F F₁ F₂ Z Z₁ σ)
    {ρ : ℝ} (hρ : 0<ρ) (hSmall : 2*Q.c₁≤Q.C₁) (hScale : 2*(Q.C₁*ρ)<Q.S)
    (y₀ : ℝ) :
    let d := Q.C₁*ρ
    let θ := lensTurnAngleAtSq ρ Q.c₁ Q.C₁
    let P := fun x : ℝ => (x:ℂ)+(y₀:ℂ)*I
    let S := {x : ℝ | P x∈closedBall A Q.R ∧ ‖F (P x)‖∈Icc d (2*d) ∧
      ((F (P x)).arg=θ (‖F (P x)‖^2) ∨ (F (P x)).arg= -θ (‖F (P x)‖^2))}
    S.Finite := by
  intro d θ P S
  let Rw := fun (side : Bool) (r : ℝ) => Z (lensTransition ρ Q.c₁ Q.C₁ side r)
  let C := fun side => {r∈Icc d (2*d) | (Rw side r).im=y₀}
  have hC (side : Bool) : (C side).Finite := by
    have hM := actual_physical_turn_finite_parameter_event_marks D side hρ hSmall hScale
      (finite_singleton y₀)
    refine hM.subset ?_
    intro r hr
    exact Or.inr ⟨hr.1,Or.inr hr.2⟩
  let T := fun side => (fun r => (Rw side r).re) '' C side
  have hT (side : Bool) : (T side).Finite := (hC side).image _
  refine ((hT true).union (hT false)).subset ?_
  intro x hx
  rcases hx with ⟨hp,hNorm,hArg⟩
  let z := F (P x)
  let r := ‖z‖
  have hr : r∈Icc d (2*d) := hNorm
  have hr0 : 0<r := (mul_pos (Q.c₁_pos.trans_le (by linarith [Q.c₁_pos])) hρ).trans_le hr.1
  have hB : LensTransitionRange ρ Q.c₁ Q.C₁ r :=
    ⟨hρ,Q.c₁_pos,Q.c₁_pos.trans_le (by linarith [Q.c₁_pos]),hSmall,hr.1,hr.2⟩
  let α := lensAlpha ρ Q.c₁ Q.C₁ r
  have hCut := (lensCutoff_bounds ρ Q.C₁ r (mul_pos hB.hC hρ)).1
  have hBlend := lensBlend_bounds ρ Q.c₁ Q.C₁ r (lensCutoff ρ Q.C₁ r)
    hρ Q.c₁_pos hB.hC hSmall hB.hlo hCut.1 hCut.2
  have hα : 0<α := hBlend.1.trans_le hBlend.2.1
  have hα' : α≤Real.pi/3 := hBlend.2.2
  have hθ : θ (r^2)=Real.pi-α := by
    simp only [θ,lensTurnAngleAtSq,Real.sqrt_sq hr0.le,α]
  have hLeft : Z z=P x := by
    apply D.left (P x) hp
    rw [mem_closedBall,dist_zero_right]
    exact hr.2.trans hScale.le
  have hMatch (side : Bool) (he : z.arg=lensAngle side α) : x∈T side := by
    have heq : z=lensTransition ρ Q.c₁ Q.C₁ side r := by
      apply Complex.ext_norm_arg
      · exact (lensPoint_norm r side α hr0.le).symm
      · exact he.trans (lensPoint_arg r side α hr0 hα hα').symm
    have hi : Rw side r=P x := by
      change Z (lensTransition ρ Q.c₁ Q.C₁ side r)=P x
      rwa [← heq]
    refine ⟨r,⟨hr,?_⟩,?_⟩
    · rw [hi]
      simp [P,Complex.mul_im,Complex.add_im]
    · change (Rw side r).re = x
      rw [hi]
      simp [P,Complex.mul_re,Complex.add_re]
  rcases hArg with hx'|hx'
  · apply Or.inl
    apply hMatch true
    change z.arg=θ (r^2) at hx'
    rw [hθ] at hx'
    simpa [lensAngle] using hx'
  · apply Or.inr
    apply hMatch false
    change z.arg= -θ (r^2) at hx'
    rw [hθ] at hx'
    simpa [lensAngle] using hx'

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.actual_turn_horizontal_angular_exception_finite
