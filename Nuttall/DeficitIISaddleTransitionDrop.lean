import Nuttall.DeficitIISaddleTransitionHessian

namespace Nuttall.DeficitII

open Set

noncomputable section

/-- Integrate a uniform negative second derivative
on both sides of the actual stationary point. -/
theorem c17_strict_profile_drop
    (f f1 f2 : ℝ → ℝ)
    (V vstar c : ℝ)
    (hc : 0 < c)
    (hstar : vstar ∈ Icc (0 : ℝ) V)
    (hstat : f1 vstar = 0)
    (hd1 : ∀ v ∈ Icc (0 : ℝ) V,
      HasDerivAt f (f1 v) v)
    (hd2 : ∀ v ∈ Icc (0 : ℝ) V,
      HasDerivAt f1 (f2 v) v)
    (hcurv : ∀ v ∈ Icc (0 : ℝ) V,
      f2 v ≤ -c) :
    ∀ v ∈ Icc (0 : ℝ) V,
      f v ≤ f vstar-c/2*(v-vstar)^2 := by

  let g : ℝ → ℝ :=
    fun v => f1 v+c*(v-vstar)

  have hg (v : ℝ)
      (hv : v ∈ Icc (0 : ℝ) V) :
      HasDerivAt g (f2 v+c) v := by

    have H :=
      (((hasDerivAt_id' v).sub_const
        vstar).const_mul c)

    simpa [g] using (hd2 v hv).add H

  have hgc :
      ContinuousOn g (Icc (0 : ℝ) V) :=
    fun v hv =>
      (hg v hv).continuousAt.continuousWithinAt

  have hanti :
      AntitoneOn g (Icc (0 : ℝ) V) := by

    apply antitoneOn_of_deriv_nonpos
      (convex_Icc _ _) hgc
      (fun v hv =>
        (hg v (interior_subset hv)).
          differentiableAt.differentiableWithinAt)

    intro v hv

    rw [(hg v (interior_subset hv)).deriv]

    linarith only [
      hcurv v (interior_subset hv)]

  have hgstar : g vstar = 0 := by
    simp [g, hstat]

  let Q : ℝ → ℝ :=
    fun v => f v+c/2*(v-vstar)^2

  have hQ (v : ℝ)
      (hv : v ∈ Icc (0 : ℝ) V) :
      HasDerivAt Q (g v) v := by

    convert
      (hd1 v hv).add
        ((((hasDerivAt_id' v).sub_const
          vstar).pow 2).const_mul (c/2))
      using 1 <;> simp [Q,g] <;> ring

  have hQstar : Q vstar = f vstar := by
    simp [Q]

  intro v hv

  have H : Q v ≤ Q vstar := by

    by_cases hside : vstar ≤ v

    · have hsub :
          Icc vstar V ⊆ Icc (0 : ℝ) V :=
        fun u hu => ⟨hstar.1.trans hu.1, hu.2⟩

      have hQc : ContinuousOn Q (Icc vstar V) :=
        fun u hu =>
          (hQ u (hsub hu)).
            continuousAt.continuousWithinAt

      have hm : AntitoneOn Q (Icc vstar V) := by

        apply antitoneOn_of_deriv_nonpos
          (convex_Icc _ _) hQc
          (fun u hu =>
            (hQ u (hsub (interior_subset hu))).
              differentiableAt.differentiableWithinAt)

        intro u hu

        have hu' := interior_subset hu

        rw [(hQ u (hsub hu')).deriv]

        have H :=
          hanti hstar (hsub hu') hu'.1

        simpa [hgstar] using H

      exact hm ⟨le_rfl,hstar.2⟩
        ⟨hside,hv.2⟩ hside

    · have hside' : v ≤ vstar :=
        le_of_not_ge hside

      have hsub :
          Icc (0 : ℝ) vstar ⊆
            Icc (0 : ℝ) V :=
        fun u hu => ⟨hu.1,hu.2.trans hstar.2⟩

      have hQc :
          ContinuousOn Q (Icc (0 : ℝ) vstar) :=
        fun u hu =>
          (hQ u (hsub hu)).
            continuousAt.continuousWithinAt

      have hm :
          MonotoneOn Q (Icc (0 : ℝ) vstar) := by

        apply monotoneOn_of_deriv_nonneg
          (convex_Icc _ _) hQc
          (fun u hu =>
            (hQ u (hsub (interior_subset hu))).
              differentiableAt.differentiableWithinAt)

        intro u hu

        have hu' := interior_subset hu

        rw [(hQ u (hsub hu')).deriv]

        have H :=
          hanti (hsub hu') hstar hu'.2

        simpa [hgstar] using H

      exact hm ⟨hv.1,hside'⟩
        ⟨hstar.1,le_rfl⟩ hside'

  rw [hQstar] at H

  dsimp [Q] at H

  linarith only [H]

/-- The actual correction vertical, extended
to a complex scaled coordinate. -/
def c17Point
    (e x b : ℝ) (v : ℂ) : ℂ :=
  I*((e : ℂ)^2*v+(b : ℂ))+(x : ℂ)

def c17RealProfile
    (S : ℂ → ℂ)
    (e x b v : ℝ) : ℝ :=
  (S (c17Point e x b (v : ℂ))).re/e^4

def c17ProfileRate
    (S1 : ℂ → ℂ)
    (e x b v : ℝ) : ℝ :=
  (S1 (c17Point e x b (v : ℂ)) *
    (I*(e : ℂ)^2)).re/e^4

/-- Exact scaled jets. The factor epsilon^4
cancels from the second derivative. -/
theorem c17_scaled_jets
    (S S1 : ℂ → ℂ)
    (κ : ℂ)
    (e x b v : ℝ)
    (he : 0 < e)
    (hS :
      HasDerivAt S
        (S1 (c17Point e x b (v : ℂ)))
        (c17Point e x b (v : ℂ)))
    (hS1 :
      HasDerivAt S1 κ
        (c17Point e x b (v : ℂ))) :

    HasDerivAt
      (c17RealProfile S e x b)
      (c17ProfileRate S1 e x b v) v ∧

    HasDerivAt
      (c17ProfileRate S1 e x b)
      (-κ.re) v := by

  let D : ℂ := I*(e : ℂ)^2

  have hw :
      HasDerivAt
        (c17Point e x b) D (v : ℂ) := by

    simpa [c17Point,D] using
      ((((hasDerivAt_id' (v : ℂ)).const_mul
        ((e : ℂ)^2)).const_add
        (b : ℂ)).const_mul I).const_add
        (x : ℂ)

  constructor

  · exact
      ((hS.comp (v : ℂ) hw).real_of_complex).
        div_const (e^4)

  · have H :=
      (((hS1.comp (v : ℂ) hw).mul_const D).
        real_of_complex).div_const (e^4)

    convert H using 1

    dsimp [D]

    simp [Complex.mul_re,Complex.mul_im]

    field_simp [he.ne'] <;> ring

end
end Nuttall.DeficitII
