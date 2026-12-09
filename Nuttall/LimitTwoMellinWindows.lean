import Nuttall.LimitTwoMellinActualEnvelope
import Nuttall.LimitTwoMellinPhaseFactor

/-! Exact geometry of the disjoint windows in section 12, before
estimating the signs or counting the oscillations inside each one. -/
namespace Nuttall.LimitTwo

open Set Filter
open scoped Topology

noncomputable def mellinModeWindow (a n : ℕ) (xStar : ℝ → ℝ) : Set ℝ :=
  {t | |mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t-xStar t|≤1/(2*(n:ℝ))}

theorem mellinModePhaseCoordinate_sub_mode {a m n : ℕ} (ha : 0<a) (hm : 0<m) (hn : 0<n) (t : ℝ) :
    mellinModePhaseCoordinate a ((m:ℝ)^2*Real.pi) t -
      mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t = 2*Real.log ((m:ℝ)/(n:ℝ)) := by
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have ha' : 0<(a:ℝ) := by exact_mod_cast ha
  unfold mellinModePhaseCoordinate
  rw [Real.log_div (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos]),
    Real.log_div (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos]),
    Real.log_mul (by positivity [Real.pi_pos]) (Real.exp_pos _).ne',
    Real.log_mul (by positivity [Real.pi_pos]) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) Real.pi_ne_zero,Real.log_mul (by positivity) Real.pi_ne_zero,
    Real.log_pow,Real.log_pow,Real.log_div hm'.ne' hn'.ne']
  ring

/-- The exact logarithmic distance exceeds the sum of both half-widths
for every pair of distinct positive mode indices. No asymptotic
claim about log(1+1/n) is needed. -/
theorem mellinModeWindow_log_separation {m n : ℕ} (hn : 0<n) (hnm : n<m) :
    1/(2*(n:ℝ))+1/(2*(m:ℝ)) < 2*Real.log ((m:ℝ)/(n:ℝ)) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hm' : 0<(m:ℝ) := by exact_mod_cast hn.trans hnm
  have Hn : (1:ℝ)≤n := by exact_mod_cast (show 1≤n from hn)
  have Hm : (n:ℝ)+1≤m := by exact_mod_cast (show n+1≤m from hnm)
  have Hlt : (n:ℝ)<m := by exact_mod_cast hnm
  have hLog := Real.one_sub_inv_le_log_of_pos (div_pos hm' hn')
  rw [inv_div] at hLog
  have H0 : (n:ℝ)/(m:ℝ) ≤ (n:ℝ)/((n:ℝ)+1) :=
    div_le_div_of_nonneg_left hn'.le (by positivity) Hm
  have H1 : (1:ℝ)/(n:ℝ)≤2/((n:ℝ)+1) :=
    (div_le_div_iff₀ hn' (by positivity)).mpr (by linarith only [Hn])
  have H2 : 2/((n:ℝ)+1)≤2*(1-(n:ℝ)/(m:ℝ)) := by
    have E : 2/((n:ℝ)+1)=2*(1-(n:ℝ)/((n:ℝ)+1)) := by
      field_simp (disch := positivity)
      ring
    rw [E]
    linarith only [H0]
  have H3 := div_lt_div_of_pos_left (show (0:ℝ)<1 by norm_num)
    (show (0:ℝ)<2*(n:ℝ) by positivity) (show 2*(n:ℝ)<2*(m:ℝ) by linarith only [Hlt])
  have H4 : 1/(2*(n:ℝ))+1/(2*(m:ℝ)) < 1/(n:ℝ) := by
    have E : 1/(2*(n:ℝ))+1/(2*(n:ℝ))=1/(n:ℝ) := by ring
    linarith only [H3,E]
  exact H4.trans_le (H1.trans (H2.trans (by linarith only [hLog])))

theorem mellinModeWindow_disjoint {a m n : ℕ} (ha : 0<a) (hn : 0<n) (hnm : n<m)
    (xStar : ℝ → ℝ) :
    Disjoint (mellinModeWindow a n xStar) (mellinModeWindow a m xStar) := by
  classical
  apply Set.disjoint_left.mpr
  intro t ht hu
  have Hn : |mellinModePhaseCoordinate a ((n:ℝ)^2*Real.pi) t-xStar t|≤1/(2*(n:ℝ)) := ht
  have Hm : |mellinModePhaseCoordinate a ((m:ℝ)^2*Real.pi) t-xStar t|≤1/(2*(m:ℝ)) := hu
  have Hgap := mellinModePhaseCoordinate_sub_mode ha (hn.trans hnm) hn t
  have Hsep := mellinModeWindow_log_separation hn hnm
  linarith only [(abs_le.mp Hn).1,(abs_le.mp Hm).2,Hgap,Hsep]

theorem corrected_time_separation_of_lipschitz {S : Set ℝ} {xStar : ℝ → ℝ}
    (H : ∀ s∈S, ∀ t∈S, |xStar t-xStar s|≤|t-s|) :
    ∀ s∈S, ∀ t∈S, s<t →
      3*(t-s)≤(4*t-xStar t)-(4*s-xStar s) ∧
      (4*t-xStar t)-(4*s-xStar s)≤5*(t-s) := by
  intro s hs t ht hst
  have H' := H s hs t ht
  rw [abs_of_pos (sub_pos.mpr hst)] at H'
  rcases abs_le.mp H' with ⟨HL,HR⟩
  constructor <;> linarith only [HL,HR]

/-- For the actual maximizing center, corrected time is strictly
increasing and its increments are uniformly comparable to ordinary
time. This supplies the geometry for later window-counting. -/
theorem eventually_mellin_windows_corrected_time_of_RR (T ε : ℝ) (hε : 0<ε) :
    ∃ η > (0:ℝ), ∀ᶠ q : ℕ in atTop,
      ∀ r>q+1, reverseSignRegular (psi (2*q)) r →
        ∃ xStar : ℝ → ℝ,
          (∀ t∈Ioc (0:ℝ) T, |xStar t|≤ε ∧ |xStar t|<η ∧
            ∃ w : ℝ → ℂ,
              (∀ x : ℝ, |x|≤η → mellinPerturbedPhaseZ q t x (w x)=0) ∧
              (w (xStar t)).re=0 ∧
              ∀ x : ℝ, |x|<η → x≠xStar t →
                (mellinPerturbedPhase q t x (w x)).re <
                (mellinPerturbedPhase q t (xStar t) (w (xStar t))).re) ∧
          (∀ s∈Ioc (0:ℝ) T, ∀ t∈Ioc (0:ℝ) T, s<t →
            3*(t-s)≤(4*t-xStar t)-(4*s-xStar s) ∧
            (4*t-xStar t)-(4*s-xStar s)≤5*(t-s)) := by
  obtain ⟨η,C,hη,hC,H⟩ := eventually_mellinActualEnvelope_unique_maximum_of_RR T ε hε
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨η,hη,?_⟩
  filter_upwards [H,hLog.eventually (eventually_ge_atTop C)] with q HQ Hlog r hr hRR
  obtain ⟨xStar,Hmax,HLip⟩ := HQ r hr hRR
  refine ⟨xStar,Hmax,corrected_time_separation_of_lipschitz ?_⟩
  intro s hs t ht
  exact (HLip s hs t ht).trans (mul_le_of_le_one_left (abs_nonneg _)
    ((div_le_one (hC.trans_le Hlog)).mpr Hlog))

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.mellinModeWindow_disjoint
#print axioms Nuttall.LimitTwo.eventually_mellin_windows_corrected_time_of_RR
