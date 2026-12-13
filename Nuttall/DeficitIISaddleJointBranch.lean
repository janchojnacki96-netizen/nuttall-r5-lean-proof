import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Filter Metric
open scoped Topology

noncomputable section

abbrev TempoParam := ℝ × ℝ
abbrev TempoParamSpace := TempoParam × ℂ

/-- Joint analytic small branch, not merely
analyticity in z at frozen physical parameters. -/
theorem tempoSaddle_joint_branch_unique
    (H : TempoParamSpace → ℂ)
    (w : TempoParam → ℂ)
    (p0 : TempoParam)
    (hH : AnalyticAt ℝ H (p0, 0))
    (hH0 : H (p0, 0) = 1)
    (hw : AnalyticAt ℝ w p0)
    (hw0 : w p0 = 0) :
    ∃ z : TempoParam → ℂ,
      AnalyticAt ℝ z p0 ∧
      z p0 = 0 ∧
      ∃ r > 0,
        ∀ᶠ p in 𝓝 p0,
          z p * H (p,z p^2) = w p ∧
          ∀ v ∈ Metric.ball (0:ℂ) r,
            v * H (p,v^2) = w p → v = z p := by

  let x0 : TempoParamSpace := (p0, 0)

  let F : TempoParamSpace → TempoParamSpace :=
    fun x => (x.1, x.2 * H (x.1, x.2 ^ 2))

  have hsq : AnalyticAt ℝ
      (fun x : TempoParamSpace => (x.1, x.2 ^ 2))
      x0 :=
    analyticAt_fst.prod (analyticAt_snd.pow 2)

  have hQ : AnalyticAt ℝ
      (fun x : TempoParamSpace =>
        H (x.1, x.2 ^ 2)) x0 := by
    apply AnalyticAt.comp _ hsq
    simpa [x0] using hH

  have hFa : AnalyticAt ℝ F x0 :=
    analyticAt_fst.prod (analyticAt_snd.mul hQ)

  have hF0 : F x0 = x0 := by
    simp [F, x0]

  have hsecond :
      HasStrictFDerivAt
        (fun x : TempoParamSpace =>
          x.2 * H (x.1, x.2 ^ 2))
        (ContinuousLinearMap.snd ℝ TempoParam ℂ) x0 := by

    have hh :=
      (hasStrictFDerivAt_snd
        (𝕜 := ℝ) (p := x0)).mul
          hQ.hasStrictFDerivAt

    have hz : (0 : ℂ) • fderiv ℝ (fun x : TempoParamSpace => H (x.1, x.2 ^ 2)) (p0, 0) +
        ContinuousLinearMap.snd ℝ TempoParam ℂ =
          ContinuousLinearMap.snd ℝ TempoParam ℂ := by
      apply ContinuousLinearMap.ext
      intro z
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, zero_mul, zero_add]
    simpa [x0, hH0, Pi.mul_def, hz] using hh

  let i := ContinuousLinearEquiv.refl ℝ TempoParamSpace

  have hd :
      HasStrictFDerivAt F
        (i : TempoParamSpace →L[ℝ] TempoParamSpace)
        x0 := by

    have hh :=
      (hasStrictFDerivAt_fst
        (𝕜 := ℝ) (p := x0)).prodMk hsecond

    have heq :
        (ContinuousLinearMap.fst ℝ TempoParam ℂ).prod
          (ContinuousLinearMap.snd ℝ TempoParam ℂ) =
        (i : TempoParamSpace →L[ℝ] TempoParamSpace) := by
      ext x <;> rfl

    rw [heq] at hh
    exact hh

  let U := hd.toOpenPartialHomeomorph F

  have hsrc : x0 ∈ U.source :=
    hd.mem_toOpenPartialHomeomorph_source

  have hInv : AnalyticAt ℝ
      (U.symm : TempoParamSpace → TempoParamSpace)
      x0 := by

    have hh :=
      U.analyticAt_symm' (i := i) hsrc
        (show AnalyticAt ℝ
          (U : TempoParamSpace → TempoParamSpace) x0
          from hFa)
        (show fderiv ℝ
          (U : TempoParamSpace → TempoParamSpace) x0 =
            (i : TempoParamSpace →L[ℝ] TempoParamSpace)
          from hd.hasFDerivAt.fderiv)

    change AnalyticAt ℝ
      (U.symm : TempoParamSpace → TempoParamSpace)
      (F x0) at hh

    simpa only [hF0] using hh

  have hInv0 : U.symm x0 = x0 := by
    have hh := hd.localInverse_apply_image
    change U.symm (F x0) = x0 at hh
    simpa only [hF0] using hh

  have hright :
      ∀ᶠ y in 𝓝 x0, F (U.symm y) = y := by
    have hh := hd.eventually_right_inverse
    change ∀ᶠ y in 𝓝 (F x0),
      F (U.symm y) = y at hh
    simpa only [hF0] using hh

  let T : TempoParam → TempoParamSpace :=
    fun p => (p, w p)

  have hT : AnalyticAt ℝ T p0 :=
    analyticAt_id.prod hw

  have hT0 : T p0 = x0 := by
    simp [T, x0, hw0]

  let G : TempoParam → TempoParamSpace :=
    fun p => U.symm (T p)

  have hG : AnalyticAt ℝ G p0 := by
    have hInvT : AnalyticAt ℝ (fun x : TempoParamSpace => U.symm x) (T p0) := by
      rw [hT0]
      exact hInv
    exact hInvT.comp hT

  let z : TempoParam → ℂ := fun p => (G p).2

  have hz : AnalyticAt ℝ z p0 :=
    analyticAt_snd.comp hG

  have hz0 : z p0 = 0 := by
    simp only [z, G, hT0, hInv0, x0]

  have hTlim : Tendsto T (𝓝 p0) (𝓝 x0) := by
    simpa only [hT0] using hT.continuousAt.tendsto

  obtain ⟨r,hr,hball⟩ :=
    Metric.isOpen_iff.mp U.open_source x0 hsrc

  refine ⟨z,hz,hz0,r,hr,?_⟩

  filter_upwards [
    hTlim.eventually hright,
    Metric.ball_mem_nhds p0 hr]
    with p hp hpNear

  change F (G p) = (p,w p) at hp

  have hp1 : (G p).1 = p :=
    congrArg Prod.fst hp

  have hp2 := congrArg Prod.snd hp

  change
    (G p).2 * H ((G p).1,(G p).2^2) =
      w p at hp2

  rw [hp1] at hp2

  refine ⟨hp2,?_⟩

  intro v hv hstation

  have hmem : (p,v) ∈ U.source := by

    apply hball

    change (p,v) ∈ Metric.ball (p0,(0:ℂ)) r

    rw [Metric.mem_ball,Prod.dist_eq]

    exact max_lt
      (Metric.mem_ball.mp hpNear)
      (Metric.mem_ball.mp hv)

  have hF : F (p,v) = T p := by
    simp [F,T,hstation]

  have hLeft := U.left_inv hmem

  change U.symm (F (p,v)) = (p,v) at hLeft

  rw [hF] at hLeft

  have J := congrArg Prod.snd hLeft

  change z p = v at J

  exact J.symm

theorem tempoSaddle_joint_branch
    (H : TempoParamSpace → ℂ)
    (w : TempoParam → ℂ)
    (p0 : TempoParam)
    (hH : AnalyticAt ℝ H (p0,0))
    (hH0 : H (p0,0) = 1)
    (hw : AnalyticAt ℝ w p0)
    (hw0 : w p0 = 0) :
    ∃ z : TempoParam → ℂ,
      AnalyticAt ℝ z p0 ∧
      z p0 = 0 ∧
      ∀ᶠ p in 𝓝 p0,
        z p * H (p,z p^2) = w p := by

  obtain ⟨z,hz,hz0,r,hr,h⟩ :=
    tempoSaddle_joint_branch_unique
      H w p0 hH hH0 hw hw0

  exact ⟨z,hz,hz0,h.mono
    (fun _ hp => hp.1)⟩

end
end Nuttall.DeficitII
