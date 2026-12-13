import Nuttall.DeficitIIFiveRankIndexReceipt
import Nuttall.DeficitIILiteralPairMotion
import Nuttall.DeficitIIPhysicalTunedPhase
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set Metric Filter
open scoped Topology

noncomputable section

local notation "B" => (2*Real.log 2)

/-- Physical input for D55, at all four adjacent
pairs of the actual five integer ranks.

One germ, one literal amplitude family, one
logarithm and one uniform phase error budget. -/
theorem eventually_d56_five_physical_pairs
    (t₀ : ℝ)
    (W : ℕ → ℝ)
    (hW : ∀ᶠ q : ℕ in atTop,
      ∀ hq : 0 < q,
        W q = tempoPhysicalW q hq t₀)
    (α : ℂ)
    (hα : α^2 = I) :

    ∃ X : TempoParam → TempoJointSpace,

      AnalyticAt ℝ X (0,1) ∧
      X (0,1) = tempoJointBase ∧

      ∃ L : TempoParam → ℂ,
        AnalyticAt ℝ L (0,1) ∧

      ∃ E ≥ 0,
      ∃ K > 0, ∃ N > 0,
      ∃ C > 0, ∃ Nθ > 0,

      ∀ᶠ q : ℕ in atTop,
        ∀ hq : 0 < q,

        let e₀ := tempoPhysicalEps q hq t₀
        let l := d18Left B e₀

        let p₀ :=
          tempoCandidateRank W (tempoA16U W) q 0

        let lstart := (p₀:ℝ)/(q:ℝ)

        let lam (j : Fin 5) :=
          lstart+(j.val:ℝ)/(q:ℝ)

        let δ :=
          (2*K*(q:ℝ)*e₀^2+
            2*(N+2)/e₀+N+
            2*B*(q:ℝ)*(e₀-l))/
              (B*(q:ℝ)*e₀/2)

        let τ :=
          2*B*δ+
            ((q:ℝ)*C*3*e₀+Nθ)*
              ((2+δ)/(q:ℝ))

        ∀ χ : TempoParam → ℝ → ℝ,

        ∃ A P : TempoParam → ℂ,

          let H (e : ℝ) (j : Fin 5) :=
            tempoLogAmplitude (q:ℝ) e
              (A (e,lam j))
              (Complex.log (P (e,lam j)))

          let Θ (j : Fin 5) (e : ℝ) :=
            tempoUnwrappedPhase (q:ℝ)
              (d38Action B X (e,lam j))
              (L (e,lam j))

          let Θlit (j : Fin 5) (e : ℝ) :=
            tempoUnwrappedPhase (q:ℝ)
              (A (e,lam j))
              (L (e,lam j))

          let Good (j : Fin 5) (e : ℝ) :=
            e ∈ Ioo l e₀ ∧

            D52LiteralZeroAt
              B E (q:ℝ) e₀ (lam j) e X A P ∧

            Complex.exp (L (e,lam j)) =
              P (e,lam j)

          let Step (j : Fin 4) (u v : ℝ) :=
            u < v ∧

            |Θ j.succ v-
              Θ j.castSucc u+2*B| ≤ τ ∧

            Θlit j.succ v-Θlit j.castSucc u =
              Θ j.succ v-Θ j.castSucc u+
                2*Real.pi

          e₀/2 ≤ l ∧
          0 ≤ τ ∧

          -- Actual integer rank identification.
          (∀ j : Fin 5,

            2 ≤ tempoCandidateRank
              W (tempoA16U W) q j.val ∧

            lam j =
              ((tempoCandidateRank
                W (tempoA16U W) q j.val : ℕ):ℝ)/
                  (q:ℝ)) ∧

          -- The hDer input of D55.
          (∀ j : Fin 5, ∀ e ∈ Icc l e₀,

            HasDerivAt (fun t => H t j)
              (deriv (fun t => H t j) e) e ∧

            deriv (fun t => H t j) e
              ≤ -B*(q:ℝ)*e) ∧

          -- The hPairs input of D55.
          (∀ j : Fin 4,

            ∃ u v : ℝ,

              Good j.castSucc u ∧
              Good j.succ v ∧
              Step j u v) := by

  have hB : 0 < B :=
    mul_pos (by norm_num)
      (Real.log_pos (by norm_num))

  -- Select the actual D36 germ ONCE.
  obtain ⟨X,hX,hX0,s,hs,h35,E,hE,H36⟩ :=
    d36_uniform_physical_ivt_with_branch_receipt
      t₀ B hB α hα

  obtain ⟨K,hK,N,hN,H51⟩ :=
    d51_common_tuning_rectangle
      t₀ B hB X hX hX0 s hs α hα h35

  -- Select one exact logarithm of this X.
  obtain ⟨L,hL,C,hC,Nθ,hNθ,r,hr,H54⟩ :=
    d54_physical_tuned_phase
      t₀ B hB α hα X hX hX0

  refine ⟨X,hX,hX0,L,hL,E,hE,
    K,hK,N,hN,C,hC,Nθ,hNθ,?_⟩

  filter_upwards [
    H36,H51,H54,
    eventually_a56_five_rank_indices
      t₀ W hW]
    with q H36q H51q H54q H56q

  intro hq e₀ l p₀ lstart lam δ τ χ

  have hqR : 0 < (q:ℝ) := by
    exact_mod_cast hq

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  -- One A/P family, valid for the whole grid.
  obtain ⟨A,P,hhalf,hRect⟩ :=
    H51q hq χ

  obtain ⟨_,H54rank⟩ :=
    H54q hq

  refine ⟨A,P,?_⟩

  intro H Θ Θlit Good Step

  -- The grid is literally the A56 integer grid.
  have hRankEq (j : Fin 5) :

      lam j =
        ((tempoCandidateRank
          W (tempoA16U W) q j.val : ℕ):ℝ)/
            (q:ℝ) := by

    dsimp [lam,lstart,p₀,tempoCandidateRank]
    push_cast
    ring

  have hNear (j : Fin 5) :

      |lam j-(1+e₀*tempoA16CentralU e₀)|
        < 10/(q:ℝ) := by

    rw [hRankEq j]

    exact
      (H56q hq j).2.1.trans_lt
        (div_lt_div_of_pos_right
          (by norm_num) hqR)

  have hRank (j : Fin 5) :

      2 ≤ tempoCandidateRank
        W (tempoA16U W) q j.val ∧

      lam j =
        ((tempoCandidateRank
          W (tempoA16U W) q j.val : ℕ):ℝ)/
            (q:ℝ) :=
    ⟨(H56q hq j).1,hRankEq j⟩

  have hStepMesh (j : Fin 4) :

      lam j.succ-lam j.castSucc =
        1/(q:ℝ) := by

    change
      lstart+((j.val+1:ℕ):ℝ)/(q:ℝ)-
        (lstart+(j.val:ℝ)/(q:ℝ)) =
          1/(q:ℝ)

    push_cast
    ring

  have hOrdered (j : Fin 4) :
      lam j.castSucc < lam j.succ := by

    have J := hStepMesh j

    linarith only [
      J,one_div_pos.mpr hqR]

  have hMesh (j : Fin 4) :

      (q:ℝ)*(lam j.succ-lam j.castSucc) = 1 := by

    rw [hStepMesh]

    field_simp [hqR.ne']

  have hval0 : (((0 : Fin 5).val : ℕ) : ℝ) = 0 := by norm_num
  have hval4 : (((4 : Fin 5).val : ℕ) : ℝ) = 4 := by norm_num
  have h04 : lam 0 < lam 4 := by
    simp only [lam, hval0, hval4]

    have hd0 : (0:ℝ)/(q:ℝ) < (4:ℝ)/(q:ℝ) :=
      div_lt_div_of_pos_right (by norm_num) hqR
    linarith only [hd0]

  have hMember (j : Fin 5) :
      lam j ∈ Icc (lam 0) (lam 4) := by

    have hj : (j.val:ℝ) ≤ 4 := by
      exact_mod_cast
        (show j.val ≤ 4 by omega)

    simp only [mem_Icc, lam, hval0, hval4]

    have ha := div_le_div_of_nonneg_right (show (0:ℝ) ≤ (j.val:ℝ) by positivity) hqR.le
    have hb := div_le_div_of_nonneg_right hj hqR.le
    constructor <;> linarith only [ha,hb]

  -- D51 on the full five-rank rectangle.
  obtain ⟨_,hFullSlopes,_⟩ :=
    hRect (lam 0) (lam 4)
      h04 (hNear 0) (hNear 4)

  have hDer (j : Fin 5)
      (e : ℝ) (he : e ∈ Icc l e₀) :

      HasDerivAt (fun t => H t j)
        (deriv (fun t => H t j) e) e ∧

      deriv (fun t => H t j) e
        ≤ -B*(q:ℝ)*e := by

    have J :=
      (hFullSlopes e he
        (lam j) (hMember j)).1

    exact ⟨J.1,J.2.2⟩

  have hgap : 0 ≤ e₀-l := by

    change 0 ≤ e₀-(e₀-2*B^2*e₀^3)

    linarith only [
      show 0 ≤ 2*B^2*e₀^3 by positivity]

  have hδ : 0 ≤ δ := by
    dsimp only [δ]
    positivity

  have hτ : 0 ≤ τ := by
    dsimp only [τ]
    positivity

  refine ⟨hhalf,hτ,hRank,hDer,?_⟩

  intro j

  let lam₁ := lam j.castSucc
  let lam₂ := lam j.succ

  have hlam : lam₁ < lam₂ :=
    hOrdered j

  have hnear₁ :
      |lam₁-(1+e₀*tempoA16CentralU e₀)|
        < 10/(q:ℝ) :=
    hNear j.castSucc

  have hnear₂ :
      |lam₂-(1+e₀*tempoA16CentralU e₀)|
        < 10/(q:ℝ) :=
    hNear j.succ

  -- The very same A/P, restricted to this pair.
  obtain ⟨_,hSlopes,hTransfer⟩ :=
    hRect lam₁ lam₂
      hlam hnear₁ hnear₂

  -- D52: retain the original two literal zeros.
  have hPair :=
    d52_two_literal_zeros
      B E (q:ℝ) e₀ l X A P χ
      hlam hnear₁.le hnear₂.le
      (fun μ hμ χ₀ => H36q hq μ hμ (fun _ => χ₀)) hTransfer

  -- D53: their actual quantitative motion.
  obtain ⟨u,hu,v,hv,hLitU,hLitV,
    hmove,hδ',hMotion⟩ :=

    d53_motion_of_literal_pair
      B E (q:ℝ) e₀ l K N lam₁ lam₂
      X A P
      hB hqR he₀ hK.le hN.le hhalf
      hlam hPair hSlopes

  -- Export the original endpoint identities.
  have hEndpoint (e lam' : ℝ)
      (h :
        D52LiteralZeroAt
          B E (q:ℝ) e₀ lam' e X A P) :

      A (e,lam') =
        d38Action B X (e,lam')+
          c18Period lam' ∧

      P (e,lam') =
        d17P B (X (e,lam')) := by

    obtain ⟨A₀,P₀,_,_,_,_,_,
      hA,hP,_,_⟩ := h

    exact ⟨hA,hP⟩

  obtain ⟨hAU,hPU⟩ :=
    hEndpoint u lam₁ hLitU

  obtain ⟨hAV,hPV⟩ :=
    hEndpoint v lam₂ hLitV

  -- D54: one common logarithm and phase budget.
  obtain ⟨hPhase,hPeriod,hExpU,hExpV⟩ :=

    (H54rank lam₁ lam₂
      hlam hnear₁.le hnear₂.le hhalf).2

      u v δ hδ
      (Ioo_subset_Icc_self hu)
      (Ioo_subset_Icc_self hv)

      hmove (hMesh j) hMotion

      A P hAU hAV hPU hPV

  -- Exactly Good/Step from D55.
  exact ⟨u,v,
    ⟨hu,hLitU,hExpU⟩,
    ⟨hv,hLitV,hExpV⟩,
    ⟨hmove,hPhase,hPeriod⟩⟩

end
end Nuttall.DeficitII
