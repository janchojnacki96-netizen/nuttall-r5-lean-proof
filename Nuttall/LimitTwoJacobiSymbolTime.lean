import Nuttall.LimitTwoJacobiMomentFlow
import Nuttall.LimitTwoJacobiSymbol

/-! Exact logarithmic time derivative of the physical Mellin symbol
and its §9.5 bound at k=0. The statement uses a logarithmic derivative
as a ratio, so no global choice of logarithm is presumed. -/
namespace Nuttall.LimitTwo
open Matrix MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator ContDiff Topology

noncomputable def thetaTodaLambda (q k : ℕ) (t : ℝ) : ℝ :=
  signedThetaHankel (k-1) (2*q) t*signedThetaHankel (k+1) (2*q) t/
    (signedThetaHankel k (2*q) t)^2

theorem thetaJacobi_charpoly_time_hasDerivAt_of_RR {n r : ℕ}
    (hRR : reverseSignRegular (psi (2*(n+1))) r) (hr : n+1 < r)
    {t : ℝ} (ht : 0 < t) (z : ℂ) :
    HasDerivAt (fun x => (thetaJacobi (n+1) x).charpoly.eval z)
      ((thetaTodaLambda (n+1) (n+1) t:ℂ)*(thetaJacobiPrefix (n+1) n t).charpoly.eval z) t := by
  let q := n+1
  let f := psi (2*q)
  let p (k : ℕ) (x : ℝ) :=
    z^k-∑ i : Fin k,
      ((jacobiMomentSolution (fun j => iteratedDeriv j f x) k i):ℂ)*z^i.val
  have hPos (k : ℕ) (hk : k≤q) : 0 < signedThetaHankel k (2*q) t :=
    signed_wronskian_psi_of_reverseSignRegular hRR (by dsimp [q] at hk ⊢; omega)
      (by dsimp [q] at hk; omega) ht
  have hW (k : ℕ) (hk : k≤q) : wronskian f k t ≠ 0 :=
    (mul_ne_zero_iff.mp (hPos k hk).ne').2
  have h (k : ℕ) (hk : k≤q) (x : ℝ) (hx : 0 < x) :
      (thetaJacobiPrefix q k x).charpoly.eval z=p k x :=
    thetaJacobiPrefix_charpoly_eval_eq_criticalJet_of_RR hRR hr hk hx z
  have E : (fun x => (thetaJacobi q x).charpoly.eval z)=ᶠ[𝓝 t] p q := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact h q le_rfl x hx
  have HG : -(wronskian f (n+2) t*wronskian f n t/(wronskian f (n+1) t)^2) =
      thetaTodaLambda q q t := by
    rw [thetaToda_gamma_eq_neg_lambda q n t,neg_neg]
    unfold thetaTodaLambda
    dsimp [q]
  rw [h n (by omega) t ht,← HG]
  exact (jacobiJetSymbol_hasDerivAt (contDiff_psi (2*q)) n t (hW n (by omega)) (hW q le_rfl) z)
    |>.congr_of_eventuallyEq E

/-- The exact log-time slope expressed by the final diagonal
resolvent entry. No derivative of a large diagonal beta is taken. -/
theorem thetaMellinSymbol_logDerivative_eq_last_of_RR {n r : ℕ}
    (hRR : reverseSignRegular (psi (2*(n+1))) r) (hr : n+1 < r)
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ≠ 0) :
    let A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ := z • 1-thetaJacobi (n+1) t
    let F := fun x => frozenThetaInverseSymbol (Finset.range (n+2)) (n+1) x z
    deriv F t / F t =
      (thetaTodaLambda (n+1) (n+1) t:ℂ)*A⁻¹ (Fin.last n) (Fin.last n) := by
  intro A F
  let J (x : ℝ) := (thetaJacobi (n+1) x).charpoly.eval z
  have hZ : z^(n+1) ≠ 0 := pow_ne_zero _ hz
  have h (x : ℝ) (hx : 0 < x) : J x=z^(n+1)*F x :=
    thetaJacobi_charpoly_eval_eq_full_mellin_symbol_of_RR hRR hr hx hz
  have E : F=ᶠ[𝓝 t] fun x => J x/(z^(n+1)) := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact (eq_div_iff hZ).mpr ((h x hx).trans (mul_comm _ _)).symm
  have H := (thetaJacobi_charpoly_time_hasDerivAt_of_RR hRR hr ht z).div_const (z^(n+1))
  have Hd := (H.congr_of_eventuallyEq E).deriv
  change deriv F t = _ at Hd
  rw [Hd,E.eq_of_nhds,div_div_div_cancel_right₀ hZ]
  have K := imaginaryJacobi_inv_last_eq_charpoly_ratio n
    (fun k => deriv (fun x => Real.log (signedThetaHankel (k+1) (2*(n+1)) x /
      signedThetaHankel k (2*(n+1)) x)) t)
    (fun k => Real.sqrt (thetaTodaLambda (n+1) k t)) z
  rw [div_eq_mul_inv, mul_assoc]
  congr 1
  exact (K.trans (div_eq_mul_inv _ _)).symm

/-- An actual quantified version of (9.5) for k=0, before
scaling the spectral position by a. Both constants are independent
of rank, physical time on (0,T], and the real diagonal. -/
theorem eventually_thetaMellinSymbol_logDerivative_le_of_RR (T : ℝ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r > q+1, reverseSignRegular (psi (2*q)) r → ∀ t ∈ Ioc (0:ℝ) T,
        ∀ {z : ℂ}, 2*(C*(q:ℝ)/Real.log q) < |z.im| →
          let F := fun x => frozenThetaInverseSymbol (Finset.range (q+1)) q x z
          ‖deriv F t/F t‖ ≤ (D*(q:ℝ)^2/(Real.log q)^2)/(|z.im|-2*(C*(q:ℝ)/Real.log q)) := by
  obtain ⟨C,hC,H⟩ := eventually_thetaJacobi_strip_resolvent_of_RR T
  obtain ⟨D,hD,HD⟩ := eventually_theta_todaRatios_le_of_RR T
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [H,HD,eventually_ge_atTop (2:ℕ)] with q H HD hq r hr hRR t ht z hz F
  have hZ : z ≠ 0 := by
    rintro rfl
    simp only [Complex.zero_im,abs_zero] at hz
    have hR : 0 ≤ C*(q:ℝ)/Real.log q := div_nonneg (by positivity)
      (Real.log_nonneg (by exact_mod_cast (show 1≤q by omega)))
    linarith only [hR,hz]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hRR' : n+1<r := by omega
  have E := thetaMellinSymbol_logDerivative_eq_last_of_RR hRR hRR' ht.1 hZ
  change ‖deriv F t/F t‖ ≤ _
  change deriv F t/F t = _ at E
  obtain ⟨hL₀,hL⟩ := HD r hr hRR (n+1) (by omega) le_rfl t ht
  obtain ⟨_,hInv⟩ := (H r hr hRR t ht).2 z hz
  have hEntry := (matrix_entry_norm_le_l2_opNorm
    (z • 1-thetaJacobi (n+1) t)⁻¹ (Fin.last n) (Fin.last n)).trans hInv
  change 0 ≤ thetaTodaLambda (n+1) (n+1) t at hL₀
  change thetaTodaLambda (n+1) (n+1) t ≤ _ at hL
  rw [E,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hL₀]
  exact (mul_le_mul hL hEntry (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.thetaJacobi_charpoly_time_hasDerivAt_of_RR
#print axioms Nuttall.LimitTwo.thetaMellinSymbol_logDerivative_eq_last_of_RR
#print axioms Nuttall.LimitTwo.eventually_thetaMellinSymbol_logDerivative_le_of_RR
