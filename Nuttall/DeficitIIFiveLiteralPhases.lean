import Nuttall.DeficitIILiteralPairMotion
import Nuttall.DeficitIIFivePhaseDerivative
import Nuttall.DeficitIIPhysicalTunedPhase
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set

noncomputable section

/-- Glue four adjacent D53/D54 receipts.

The common endpoint zeros agree by strict
antitonicity of the SAME literal amplitude.
The logarithm L is shared by all four pairs. -/
theorem d55_five_literal_phases
    (E q e₀ l lstart τ : ℝ)
    (X : TempoParam → TempoJointSpace)
    (A P L : TempoParam → ℂ)
    (hq : 0 < q)
    (he₀ : 0 < e₀)
    (hhalf : e₀/2 ≤ l)
    (hτ : 0 ≤ τ) :

    let B : ℝ := 2*Real.log 2

    let lam (j : Fin 5) :=
      lstart+(j.val:ℝ)/q

    let H (e : ℝ) (j : Fin 5) :=
      tempoLogAmplitude q e
        (A (e,lam j))
        (Complex.log (P (e,lam j)))

    let Θ (j : Fin 5) (e : ℝ) :=
      tempoUnwrappedPhase q
        (d38Action B X (e,lam j))
        (L (e,lam j))

    let Θlit (j : Fin 5) (e : ℝ) :=
      tempoUnwrappedPhase q
        (A (e,lam j))
        (L (e,lam j))

    let Good (j : Fin 5) (e : ℝ) :=
      e ∈ Ioo l e₀ ∧
      D52LiteralZeroAt
        B E q e₀ (lam j) e X A P ∧
      Complex.exp (L (e,lam j)) =
        P (e,lam j)

    let Step (j : Fin 4) (u v : ℝ) :=
      u < v ∧

      |Θ j.succ v-Θ j.castSucc u+2*B| ≤ τ ∧

      Θlit j.succ v-Θlit j.castSucc u =
        Θ j.succ v-Θ j.castSucc u+
          2*Real.pi

    -- D51: actual signed derivatives.
    (∀ j : Fin 5, ∀ e ∈ Icc l e₀,

      HasDerivAt (fun t => H t j)
        (deriv (fun t => H t j) e) e ∧

      deriv (fun t => H t j) e ≤ -B*q*e) →

    -- Four actual D53/D54 pair receipts.
    (∀ j : Fin 4,

      ∃ u v : ℝ,

        Good j.castSucc u ∧
        Good j.succ v ∧
        Step j u v) →

    ∃ center : Fin 5 → ℝ,

      (∀ j : Fin 5, Good j (center j)) ∧

      (∀ j : Fin 4,
        Step j
          (center j.castSucc)
          (center j.succ)) ∧

      ∀ x ∈ Icc 0 (2*Real.pi),

        ∃ (j : Fin 5) (wrap : Bool),

          (wrap = false ∨ j = 0) ∧

          |x-fivePhaseLift
            (fun k =>
              Θ 0 (center 0)-
              Θ k (center k)-
              fivePhaseReduction k)
            j wrap| ≤ fivePhaseRadius+4*τ := by

  intro B lam H Θ Θlit Good Step hDer hPairs

  have hB : 0 < B := by
    dsimp [B]
    exact mul_pos (by norm_num)
      (Real.log_pos (by norm_num))

  have hlpos : 0 < l :=
    (by positivity : 0 < e₀/2).trans_le hhalf

  have hZero (j : Fin 5) (e : ℝ)
      (he : Good j e) :

      H e j = 0 := by

    obtain ⟨A₀,P₀,_,_,_,hz,_⟩ :=
      he.2.1

    exact hz

  -- Strict monotonicity on the SAME D29 interval.
  -- No new mean-value proof.
  have hAnti (j : Fin 5) :
      StrictAntiOn (fun e => H e j)
        (Icc l e₀) := by

    apply strictAntiOn_of_deriv_neg
      (convex_Icc l e₀)

    · intro e he

      exact ((hDer j e he).1.continuousAt).continuousWithinAt

    · intro e he

      have hm : e ∈ Icc l e₀ :=
        interior_subset he

      have hep : 0 < e :=
        hlpos.trans_le hm.1

      have hpos : 0 < B*q*e :=
        mul_pos (mul_pos hB hq) hep

      exact (hDer j e hm).2.trans_lt
        (by linarith only [hpos])

  have hUnique (j : Fin 5) (u v : ℝ)
      (hu : Good j u)
      (hv : Good j v) :

      u = v := by

    exact (hAnti j).injOn
      (Ioo_subset_Icc_self hu.1)
      (Ioo_subset_Icc_self hv.1)
      ((hZero j u hu).trans
        (hZero j v hv).symm)

  -- Retain the actual endpoint witnesses
  -- supplied by D53/D54.
  choose u v huv using hPairs

  have hEach (j : Fin 5) :
      ∃ e : ℝ, Good j e := by

    fin_cases j

    · exact ⟨u 0,(huv 0).1⟩
    · exact ⟨u 1,(huv 1).1⟩
    · exact ⟨u 2,(huv 2).1⟩
    · exact ⟨u 3,(huv 3).1⟩
    · exact ⟨v 3,(huv 3).2.1⟩

  choose center hCenter using hEach

  -- Identify both endpoints of every pair
  -- with the shared five-point family.
  have hStep (j : Fin 4) :
      Step j
        (center j.castSucc)
        (center j.succ) := by

    have hu :=
      hUnique j.castSucc
        (center j.castSucc) (u j)
        (hCenter j.castSucc)
        (huv j).1

    have hv :=
      hUnique j.succ
        (center j.succ) (v j)
        (hCenter j.succ)
        (huv j).2.1

    rw [hu,hv]

    exact (huv j).2.2

  refine ⟨center,hCenter,hStep,?_⟩

  -- Only finite accumulation of four errors.
  -- No differentiation of a zero-selection map.
  let F (j : Fin 5) :=
    Θ j (center j)

  have h0 : |F 1-F 0+2*B| ≤ τ :=
    (hStep 0).2.1

  have h1 : |F 2-F 1+2*B| ≤ τ :=
    (hStep 1).2.1

  have h2 : |F 3-F 2+2*B| ≤ τ :=
    (hStep 2).2.1

  have h3 : |F 4-F 3+2*B| ≤ τ :=
    (hStep 3).2.1

  obtain ⟨h0L,h0R⟩ := abs_le.mp h0
  obtain ⟨h1L,h1R⟩ := abs_le.mp h1
  obtain ⟨h2L,h2R⟩ := abs_le.mp h2
  obtain ⟨h3L,h3R⟩ := abs_le.mp h3

  have hRaw (j : Fin 5) :

      |F 0-F j-2*B*(j.val:ℝ)| ≤ 4*τ := by

    fin_cases j

    · norm_num only [Fin.val_mk, Nat.cast_zero, mul_zero, sub_self, sub_zero, abs_zero]
      change |F 0-F 0| ≤ 4*τ
      simpa only [sub_self, abs_zero] using (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hτ)

    · norm_num only [Fin.val_mk, Nat.cast_one, mul_one]
      change |F 0-F 1-2*B| ≤ 4*τ
      exact abs_le.mpr
        ⟨by linarith only [h0R,hτ],
         by linarith only [h0L,hτ]⟩

    · change |F 0-F 2-2*B*2| ≤ 4*τ
      exact abs_le.mpr
        ⟨by linarith only [h0R,h1R,hτ],
         by linarith only [h0L,h1L,hτ]⟩

    · change |F 0-F 3-2*B*3| ≤ 4*τ
      exact abs_le.mpr
        ⟨by linarith only [h0R,h1R,h2R,hτ],
         by linarith only [h0L,h1L,h2L,hτ]⟩

    · change |F 0-F 4-2*B*4| ≤ 4*τ
      exact abs_le.mpr
        ⟨by linarith only [h0R,h1R,h2R,h3R],
         by linarith only [h0L,h1L,h2L,h3L]⟩

  let rep (j : Fin 5) :=
    F 0-F j-fivePhaseReduction j

  have hRep (j : Fin 5) :
      |rep j-fivePhaseRep j| ≤ 4*τ := by

    rw [fivePhaseRep_eq_raw_sub_reduction]

    change
      |F 0-F j-fivePhaseReduction j-
        (2*B*(j.val:ℝ)-fivePhaseReduction j)|
          ≤ 4*τ

    rw [show
      F 0-F j-fivePhaseReduction j-
        (2*B*(j.val:ℝ)-fivePhaseReduction j) =
      F 0-F j-2*B*(j.val:ℝ) by ring]

    exact hRaw j

  -- Existing stable five-phase cover.
  intro x hx

  obtain ⟨j,wrap,hw,_,hcover⟩ :=
    fivePhase_stable_cover
      rep x (4*τ) hx.1 hx.2 hRep

  exact ⟨j,wrap,hw,hcover⟩

end
end Nuttall.DeficitII
