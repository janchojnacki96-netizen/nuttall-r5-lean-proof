import Nuttall.DeficitIIFiveRankGeometry
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Set Metric Filter
open Nuttall.DeficitI.MellinScalarSaddle
open scoped Topology

noncomputable section

private abbrev D19Param := ℝ × ℝ
private abbrev D19Space := D19Param × ℝ

/-- Construct the joint analytic physical reciprocal
radius k = 2/R, using an identity derivative at
the limiting point. -/
private theorem d19_reciprocal_germ :
    ∃ k : D19Param → ℝ,
      AnalyticAt ℝ k (0,1) ∧
      k (0,1) = 1 ∧
      ∀ᶠ p in 𝓝 ((0,1) : D19Param),
        k p = 1+p.1*
          (Real.log (2/k p-p.2/(k p+p.1))+
            1-tempoSaddleC) := by

  let p0 : D19Param := (0,1)
  let x0 : D19Space := (p0,1)

  let E (x : D19Space) := x.1.1
  let Lam (x : D19Space) := x.1.2

  let U (x : D19Space) :=
    2/x.2-Lam x/(x.2+E x)

  let F (x : D19Space) : D19Space :=
    (x.1,x.2-E x*Real.log (U x))

  have hE : AnalyticAt ℝ E x0 :=
    analyticAt_fst.comp analyticAt_fst

  have hLam : AnalyticAt ℝ Lam x0 :=
    analyticAt_snd.comp analyticAt_fst

  have hK :
      AnalyticAt ℝ
        (fun x : D19Space => x.2) x0 :=
    analyticAt_snd

  have hU : AnalyticAt ℝ U x0 := by
    unfold U
    exact
      (analyticAt_const.div hK
        (by norm_num [x0])).sub
        (hLam.div (hK.add hE)
          (by norm_num [x0,p0,E]))

  have hU0 : U x0 = 1 := by
    norm_num [U,x0,p0,E,Lam]

  have hlog :
      AnalyticAt ℝ
        (fun x => Real.log (U x)) x0 := by
    have huPos : 0 < U x0 := by
      rw [hU0]
      norm_num
    have hLogU : AnalyticAt ℝ Real.log (U x0) :=
      analyticAt_log huPos
    exact hLogU.comp hU

  have hFa : AnalyticAt ℝ F x0 :=
    analyticAt_fst.prod
      (hK.sub (hE.mul hlog))

  have hF0 : F x0 = x0 := by
    simp [F,E,x0,p0]

  -- Both factors of epsilon * log u vanish
  -- at the limiting point.
  have hpen :
      HasStrictFDerivAt
        (fun x : D19Space => E x*Real.log (U x))
        (0 : D19Space →L[ℝ] ℝ) x0 := by

    have H :=
      hE.hasStrictFDerivAt.mul
        hlog.hasStrictFDerivAt

    have he0 : E x0 = 0 := rfl
    have hl0 : Real.log (U x0) = 0 := by
      rw [hU0,Real.log_one]

    simpa only [Pi.mul_def,he0,hl0,
      zero_smul,zero_add] using H


  have hsecond :
      HasStrictFDerivAt
        (fun x : D19Space =>
          x.2-E x*Real.log (U x))
        (ContinuousLinearMap.snd ℝ D19Param ℝ)
        x0 := by

    simpa only [sub_zero,Pi.sub_def] using
      (hasStrictFDerivAt_snd
        (𝕜 := ℝ) (p := x0)).sub hpen

  let i := ContinuousLinearEquiv.refl ℝ D19Space

  have hd :
      HasStrictFDerivAt F
        (i : D19Space →L[ℝ] D19Space) x0 := by

    have H :=
      (hasStrictFDerivAt_fst
        (𝕜 := ℝ) (p := x0)).prodMk hsecond

    have heq :
        (ContinuousLinearMap.fst ℝ D19Param ℝ).prod
          (ContinuousLinearMap.snd ℝ D19Param ℝ) =
        (i : D19Space →L[ℝ] D19Space) := by
      ext x <;> rfl

    rw [heq] at H
    exact H

  let V := hd.toOpenPartialHomeomorph F

  have hsrc : x0 ∈ V.source :=
    hd.mem_toOpenPartialHomeomorph_source

  have hInv :
      AnalyticAt ℝ
        (V.symm : D19Space → D19Space) x0 := by

    have H :=
      V.analyticAt_symm' (i := i) hsrc
        (show AnalyticAt ℝ
          (V : D19Space → D19Space) x0 from hFa)
        (show fderiv ℝ
          (V : D19Space → D19Space) x0 =
            (i : D19Space →L[ℝ] D19Space)
          from hd.hasFDerivAt.fderiv)

    change AnalyticAt ℝ
      (V.symm : D19Space → D19Space)
      (F x0) at H

    simpa only [hF0] using H

  have hInv0 : V.symm x0 = x0 := by
    have H := hd.localInverse_apply_image
    change V.symm (F x0) = x0 at H
    simpa only [hF0] using H

  have hright :
      ∀ᶠ y in 𝓝 x0, F (V.symm y) = y := by
    have H := hd.eventually_right_inverse
    change ∀ᶠ y in 𝓝 (F x0),
      F (V.symm y) = y at H
    simpa only [hF0] using H

  let T (p : D19Param) : D19Space :=
    (p,1+p.1*(1-tempoSaddleC))

  have hT : AnalyticAt ℝ T p0 :=
    analyticAt_id.prod
      (analyticAt_const.add
        (analyticAt_fst.mul analyticAt_const))

  have hT0 : T p0 = x0 := by
    simp [T,p0,x0]

  let G (p : D19Param) := V.symm (T p)

  have hInvT :
      AnalyticAt ℝ
        (V.symm : D19Space → D19Space)
        (T p0) := by
    rw [hT0]
    exact hInv

  have hG : AnalyticAt ℝ G p0 :=
    hInvT.comp hT

  let k (p : D19Param) := (G p).2

  have hk : AnalyticAt ℝ k p0 :=
    analyticAt_snd.comp hG

  have hk0 : k p0 = 1 := by
    simp [k,G,hT0,hInv0,x0]

  have hTlim : Tendsto T (𝓝 p0) (𝓝 x0) := by
    simpa only [hT0] using hT.continuousAt.tendsto

  refine ⟨k,hk,hk0,?_⟩

  filter_upwards [hTlim.eventually hright] with p hp

  change F (G p) = T p at hp

  have hp1 : (G p).1 = p :=
    congrArg Prod.fst hp

  have hp2 := congrArg Prod.snd hp

  change (G p).2-E (G p)*Real.log (U (G p)) =
    1+p.1*(1-tempoSaddleC) at hp2

  simp only [E,U,Lam,hp1] at hp2

  change k p-p.1*
    Real.log (2/k p-p.2/(k p+p.1)) =
      1+p.1*(1-tempoSaddleC) at hp2

  linear_combination hp2

/-- The actual signed horizontal endpoint admits
one analytic germ, with partial epsilon derivative
at least 3/2 on a common parameter neighborhood.

The final clause identifies this germ with every
literal A16 saddle in the physical scalar box. -/
theorem d19_physical_a_derivative :
    ∃ a : (ℝ × ℝ) → ℝ,
      AnalyticAt ℝ a (0,1) ∧
      a (0,1) = 0 ∧
      fderiv ℝ a (0,1) (1,0) = 2 ∧
      ∃ r > 0,
        ∀ p ∈ ball ((0,1) : ℝ × ℝ) r,
          HasDerivAt (fun e => a (e,p.2))
            (fderiv ℝ a p (1,0)) p.1 ∧
          (3/2 : ℝ) ≤ fderiv ℝ a p (1,0) ∧
          (0 ≤ p.1 → 0 < p.2 → p.2 ≤ 4/3 →
            ∀ S : TempoA16Saddle p.1 p.2,
              S.a = a p) := by

  let p0 : D19Param := (0,1)

  obtain ⟨k,hk,hk0,hkEq⟩ :=
    d19_reciprocal_germ

  change AnalyticAt ℝ k p0 at hk
  change k p0 = 1 at hk0

  let N (p : D19Param) :=
    p.1+(1-p.2)*k p

  let D (p : D19Param) :=
    k p*(k p+p.1)

  let V (p : D19Param) := 2/D p

  let A (p : D19Param) := N p*V p

  have hN0 : N p0 = 0 := by
    simp [N,p0]

  have hD0 : D p0 = 1 := by
    have he0 : p0.1 = 0 := rfl
    simp only [D,hk0,he0,add_zero,one_mul]

  have hV0 : V p0 = 2 := by
    simp [V,hD0]

  have hNa : AnalyticAt ℝ N p0 :=
    analyticAt_fst.add
      ((analyticAt_const.sub analyticAt_snd).mul hk)

  have hDa : AnalyticAt ℝ D p0 :=
    hk.mul (hk.add analyticAt_fst)

  have hVa : AnalyticAt ℝ V p0 :=
    analyticAt_const.div hDa
      (by rw [hD0]; norm_num)

  have hA : AnalyticAt ℝ A p0 :=
    hNa.mul hVa

  have hA0 : A p0 = 0 := by
    simp [A,hN0]

  -- No derivative of k has to be evaluated.
  have hOne :
      HasFDerivAt
        (fun p : D19Param => 1-p.2)
        (-(ContinuousLinearMap.snd ℝ ℝ ℝ)) p0 :=
    (hasFDerivAt_snd
      (𝕜 := ℝ) (p := p0)).const_sub 1

  have hNk :
      HasFDerivAt
        (fun p : D19Param => (1-p.2)*k p)
        (-(ContinuousLinearMap.snd ℝ ℝ ℝ)) p0 := by

    have H := hOne.mul
      hk.differentiableAt.hasFDerivAt

    have hzero : (1-p0.2 : ℝ) = 0 := by
      norm_num [p0]

    simpa only [Pi.mul_def,hzero,hk0,
      zero_smul,one_smul,zero_add] using H

  have hNd :
      HasFDerivAt N
        (ContinuousLinearMap.fst ℝ ℝ ℝ -
          ContinuousLinearMap.snd ℝ ℝ ℝ) p0 := by

    simpa only [N,Pi.add_def,sub_eq_add_neg] using
      (hasFDerivAt_fst
        (𝕜 := ℝ) (p := p0)).add hNk

  have hAd :
      HasFDerivAt A
        ((2 : ℝ) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ -
            ContinuousLinearMap.snd ℝ ℝ ℝ)) p0 := by

    have H :=
      hNd.mul hVa.differentiableAt.hasFDerivAt

    simpa only [A,Pi.mul_def,hN0,hV0,
      zero_smul,zero_add] using H

  have hbase :
      fderiv ℝ A p0 (1,0) = 2 := by

    rw [hAd.fderiv]

    norm_num [ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply,smul_eq_mul]

  have hEval :
      ContinuousAt
        (fun p : D19Param =>
          fderiv ℝ A p (1,0)) p0 := by

    have hev :
        ContinuousAt
          (fun D : D19Param →L[ℝ] ℝ => D (1,0))
          (fderiv ℝ A p0) :=
      (ContinuousLinearMap.apply ℝ ℝ
        ((1,0) : D19Param)).continuous.continuousAt

    exact hev.comp hA.fderiv.continuousAt

  have hmargin :
      ∀ᶠ p in 𝓝 p0,
        (3/2 : ℝ) < fderiv ℝ A p (1,0) :=
    continuousAt_const.eventually_lt hEval
      (by rw [hbase]; norm_num)

  have hkp :
      ∀ᶠ p in 𝓝 p0, 0 < k p :=
    continuousAt_const.eventually_lt
      hk.continuousAt
      (by rw [hk0]; norm_num)

  have hplus :
      ∀ᶠ p in 𝓝 p0, 0 < k p+p.1 :=
    continuousAt_const.eventually_lt
      (hk.continuousAt.add
        continuous_fst.continuousAt)
      (by
        have he0 : p0.1 = 0 := rfl
        rw [hk0,he0]
        norm_num)

  have hlocal :
      ∀ᶠ p in 𝓝 p0,
        HasDerivAt (fun e => A (e,p.2))
          (fderiv ℝ A p (1,0)) p.1 ∧
        (3/2 : ℝ) ≤ fderiv ℝ A p (1,0) ∧
        (0 ≤ p.1 → 0 < p.2 → p.2 ≤ 4/3 →
          ∀ S : TempoA16Saddle p.1 p.2,
            S.a = A p) := by

    filter_upwards [
      hA.eventually_analyticAt,
      hmargin,hkp,hplus,hkEq]
      with p ha hm hkp hplus hke

    have hpath :
        HasDerivAt
          (fun e : ℝ => (e,p.2))
          (1,0) p.1 :=
      (hasDerivAt_id' p.1).prodMk
        (hasDerivAt_const p.1 p.2)

    have hAdp :
        HasFDerivAt A (fderiv ℝ A p) p :=
      ha.differentiableAt.hasFDerivAt

    have hpEta : (p.1,p.2) = p := by
      cases p
      rfl

    have hAdpAt :
        HasFDerivAt A (fderiv ℝ A p)
          ((fun e : ℝ => (e,p.2)) p.1) := by
      change HasFDerivAt A
        (fderiv ℝ A p) (p.1,p.2)
      rw [hpEta]
      exact hAdp

    have hslice :
        HasDerivAt (fun e : ℝ => A (e,p.2))
          (fderiv ℝ A p (1,0)) p.1 := by
      change HasDerivAt
        (A ∘ (fun e : ℝ => (e,p.2)))
        (fderiv ℝ A p (1,0)) p.1
      exact hAdpAt.comp_hasDerivAt p.1 hpath


    refine ⟨hslice,hm.le,?_⟩

    intro he hlam hlamU S

    -- The radius 2/k solves the existing exact
    -- scalar equation.
    have hRpos : 0 < 2/k p := by positivity

    have hHscaled :
        scalarH p.2 p.1 (2/k p) =
          p.2/(k p+p.1) := by

      unfold scalarH

      rw [show
        2+p.1*(2/k p) =
          2*(k p+p.1)/k p by
            field_simp [hkp.ne'] <;> ring]

      field_simp [hkp.ne',hplus.ne'] <;> ring

    have hUeq :
        scalarU p.2 p.1 (2/k p) =
          2/k p-p.2/(k p+p.1) := by
      rw [scalarU_eq_sub,hHscaled]

    have hRec :
        2/(2/k p) = k p := by
      field_simp [hkp.ne']

    have hSolve :
        2/(2/k p) =
          1+p.1*
            (Real.log
              (scalarU p.2 p.1 (2/k p))+
                1-tempoSaddleC) := by
      rw [hRec,hUeq]
      exact hke

    -- Identify with every physical A16 radius,
    -- using the already proved uniqueness.
    obtain ⟨R0,hR0,huniq⟩ :=
      existsUnique_scalar_radius
        (C := tempoSaddleC) hlam hlamU he

    have hSpos : 0 < S.R := by
      linarith only [S.R_box.1]

    have hSU :
        S.u = scalarU p.2 p.1 S.R := by
      rw [scalarU_eq_sub,S.u_eq,S.h_eq,scalarH]

    have hSsolve :
        2/S.R =
          1+p.1*
            (Real.log
              (scalarU p.2 p.1 S.R)+
                1-tempoSaddleC) := by
      rw [← hSU]
      exact S.solve

    have hSR : S.R = 2/k p :=
      (huniq S.R ⟨hSpos,hSsolve⟩).trans
        (huniq (2/k p) ⟨hRpos,hSolve⟩).symm

    have hSH : S.h = p.2/(k p+p.1) := by
      calc
        S.h = scalarH p.2 p.1 S.R := S.h_eq
        _ = _ := by rw [hSR,hHscaled]

    calc
      S.a = S.R-2*S.h := by
        linarith only [S.a_eq,S.u_eq]
      _ = 2/k p-2*(p.2/(k p+p.1)) := by
        rw [hSR,hSH]
      _ = A p := by
        dsimp [A,N,V,D]
        field_simp [hkp.ne',hplus.ne'] <;> ring

  obtain ⟨r,hr,hball⟩ :=
    Metric.eventually_nhds_iff_ball.mp hlocal

  exact ⟨A,hA,hA0,hbase,r,hr,hball⟩

theorem d19_reciprocal_germ_public :
    ∃ k : (ℝ × ℝ) → ℝ,
      AnalyticAt ℝ k (0,1) ∧
      k (0,1) = 1 ∧
      ∀ᶠ p in 𝓝 ((0,1) : ℝ × ℝ),
        k p = 1+p.1*
          (Real.log (2/k p-p.2/(k p+p.1))+
            1-tempoSaddleC) :=
  d19_reciprocal_germ

end
end Nuttall.DeficitII
