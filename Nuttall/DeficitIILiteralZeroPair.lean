import Nuttall.DeficitIICommonTuningRectangle

namespace Nuttall.DeficitII
open Complex Set Metric Filter
open scoped Topology
noncomputable section

/-- Preserve the actual D36 zero, its original
literal action and prefactor, and its physical
reference receipt on the common family A/P. -/
def D52LiteralZeroAt
    (B E q e₀ lam ec : ℝ)
    (X : TempoParam → TempoJointSpace)
    (A P : TempoParam → ℂ) : Prop :=

  ∃ A₀ P₀ : ℝ → ℂ,

    d18Amplitude q A₀ P₀ ec = 0 ∧

    A (ec,lam) = A₀ ec ∧
    P (ec,lam) = P₀ ec ∧

    tempoLogAmplitude q ec
      (A (ec,lam))
      (Complex.log (P (ec,lam))) = 0 ∧

    |ec-e₀| ≤ 2*B^2*e₀^3 ∧

    -- Exact endpoint identity required by D49.
    A (ec,lam) =
      (c18JointPhi (X (ec,lam))-
        ((B*ec:ℝ):ℂ)*
          c18JointW (X (ec,lam)))+
        c18Period lam ∧

    P (ec,lam) = d17P B (X (ec,lam)) ∧

    P (ec,lam) ≠ 0 ∧

    -- Original physical reference receipt.
    ∀ (S : TempoA16Saddle ec lam)
      (z : ℂ),

      (7/16:ℝ)*‖z‖ ≤
        ‖((B*ec:ℝ):ℂ)‖ →

      z*tempoSaddleH
        S.a S.b S.u S.h S.R
        ec (z^2) =
          ((B*ec:ℝ):ℂ) →

      D36ReferenceReceipt
        B E X (A (ec,lam)) S z

def D52LiteralZero
    (B E q e₀ l lam : ℝ)
    (X : TempoParam → TempoJointSpace)
    (A P : TempoParam → ℂ) : Prop :=

  ∃ ec ∈ Ioo l e₀,
    D52LiteralZeroAt
      B E q e₀ lam ec X A P

theorem d52_two_literal_zeros
    (B E q e₀ l : ℝ)
    (X : TempoParam → TempoJointSpace)
    (A P : TempoParam → ℂ)
    (χ : TempoParam → ℝ → ℝ)
    {lam₁ lam₂ : ℝ}

    (hlam : lam₁ < lam₂)

    (hnear₁ :
      |lam₁-(1+e₀*tempoA16CentralU e₀)| ≤
        10/q)

    (hnear₂ :
      |lam₂-(1+e₀*tempoA16CentralU e₀)| ≤
        10/q)

    -- The SAME D36 family, specialized at q.
    (h36 : ∀ lam : ℝ,

      |lam-(1+e₀*tempoA16CentralU e₀)| ≤
        10/q →

      ∀ χ₀ : ℝ → ℝ,

        D36LiteralSlice
          B E q e₀ l lam X)

    -- Exact zero transfer already proved in D51.
    (hTransfer :
      ∀ e ∈ Icc l e₀,
        ∀ lam ∈ Icc lam₁ lam₂,

        ∀ A₀ P₀ : ℝ → ℂ,

          A₀ e =
            c18JointPhi (X (e,lam))+
              c18Period lam-
              ((B*e:ℝ):ℂ)*
                c18JointW (X (e,lam)) →

          P₀ e = d17P B (X (e,lam)) →

          d18Amplitude q A₀ P₀ e = 0 →

          A (e,lam) = A₀ e ∧
          P (e,lam) = P₀ e ∧

          tempoLogAmplitude q e
            (A (e,lam))
            (Complex.log (P (e,lam))) = 0) :

    D52LiteralZero B E q e₀ l lam₁ X A P ∧
    D52LiteralZero B E q e₀ l lam₂ X A P := by

  have hOne (lam : ℝ)
      (hl : lam ∈ Icc lam₁ lam₂)
      (hnear :
        |lam-(1+e₀*tempoA16CentralU e₀)| ≤
          10/q) :

      D52LiteralZero
        B E q e₀ l lam X A P := by

    obtain ⟨A₀,P₀,_,_,hReg,
      ec,hec,hzero,hDist,hReceipt⟩ :=
      h36 lam hnear
        (χ (e₀,lam))

    have heMem : ec ∈ Icc l e₀ :=
      Ioo_subset_Icc_self hec

    obtain ⟨hA₀,hP₀,hPne,_⟩ :=
      hReg ec heMem

    obtain ⟨hA,hP,hH⟩ :=
      hTransfer ec heMem lam hl
        A₀ P₀ hA₀ hP₀ hzero

    have hAreg :
        A (ec,lam) =
          (c18JointPhi (X (ec,lam))-
            ((B*ec:ℝ):ℂ)*
              c18JointW (X (ec,lam)))+
            c18Period lam := by

      rw [hA,hA₀]
      ring

    have hPreg :
        P (ec,lam) = d17P B (X (ec,lam)) :=
      hP.trans hP₀

    have hPne' : P (ec,lam) ≠ 0 := by
      rw [hP]
      exact hPne

    refine ⟨ec,hec,?_⟩

    refine ⟨A₀,P₀,hzero,hA,hP,hH,hDist,
      hAreg,hPreg,hPne',?_⟩

    intro S z hsize hstat

    rw [hA]

    exact hReceipt S z hsize hstat

  exact ⟨
    hOne lam₁
      (left_mem_Icc.mpr hlam.le) hnear₁,

    hOne lam₂
      (right_mem_Icc.mpr hlam.le) hnear₂⟩

end
end Nuttall.DeficitII
