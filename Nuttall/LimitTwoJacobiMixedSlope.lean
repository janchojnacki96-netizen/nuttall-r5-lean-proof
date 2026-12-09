import Nuttall.LimitTwoJacobiSymbolTime
import Nuttall.LimitTwoIntegratedScales
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Cauchy estimates in the *scaled* spectral variable for the actual
logarithmic time derivative of the normalized critical symbol. -/
namespace Nuttall.LimitTwo
open Matrix MeasureTheory Set Filter Metric
open scoped Topology

private theorem abs_im_le_of_ball {w v : ℂ} {c : ℝ} (h : v ∈ closedBall w c) :
    |w.im| ≤ |v.im|+c := by
  calc
    _ = |v.im+(w-v).im| := by rw [Complex.sub_im]; congr 1; ring
    _ ≤ |v.im|+|(w-v).im| := abs_add_le _ _
    _ ≤ |v.im|+c := add_le_add le_rfl ((Complex.abs_im_le_norm _).trans
      (by rw [← dist_eq_norm,dist_comm]; exact h))

/-- The ratio is the exact logarithmic time derivative. It is a
holomorphic numerator/denominator expression at spectral positions
off the characteristic roots. -/
noncomputable def thetaMellinSymbol_logTimeSlope (q : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  let F := fun x => frozenThetaInverseSymbol (Finset.range (q+1)) q x z
  deriv F t/F t

theorem thetaMellinSymbol_logTimeSlope_eq_charpoly_ratio_of_RR {q r : ℕ}
    (hq : 0 < q) (hRR : reverseSignRegular (psi (2*q)) r) (hr : q<r)
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ≠ 0) :
    thetaMellinSymbol_logTimeSlope q t z =
      (thetaTodaLambda q q t:ℂ)*(thetaJacobiPrefix q (q-1) t).charpoly.eval z/
        (thetaJacobi q t).charpoly.eval z := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  unfold thetaMellinSymbol_logTimeSlope
  simp only [Nat.succ_eq_add_one]
  rw [thetaMellinSymbol_logDerivative_eq_last_of_RR hRR hr ht hz]
  have K := imaginaryJacobi_inv_last_eq_charpoly_ratio n
    (fun k => deriv (fun x => Real.log (signedThetaHankel (k+1) (2*(n+1)) x /
      signedThetaHankel k (2*(n+1)) x)) t)
    (fun k => Real.sqrt (thetaTodaLambda (n+1) k t)) z
  change (z • 1-thetaJacobi (n+1) t)⁻¹ (Fin.last n) (Fin.last n) =
    (thetaJacobiPrefix (n+1) n t).charpoly.eval z / (thetaJacobi (n+1) t).charpoly.eval z at K
  rw [K,← mul_div_assoc,show n+1-1=n by omega]

/-- In the scaled variable w, on any fixed positive imaginary
distance c, all fixed-order z-derivatives of the exact log-time
slope are uniformly bounded by C_k a/log q. This is an explicit
o(a) result for (9.5) at the genuine critical scale a. -/
theorem eventually_thetaMellinSymbol_mixedSlope_le_of_RR (T c : ℝ) (hc : 0 < c) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ q : ℕ in atTop,
      ∀ r > q+1, reverseSignRegular (psi (2*q)) r → ∀ t ∈ Ioc (0:ℝ) T,
        ∀ w : ℂ, c ≤ |w.im| →
          let a := criticalWindowRadius q
          ‖iteratedDeriv k (fun v => thetaMellinSymbol_logTimeSlope q t ((a:ℂ)*v)) w‖ ≤
            D*(a:ℝ)/Real.log q := by
  obtain ⟨C,D,hC,hD,H⟩ := eventually_thetaMellinSymbol_logDerivative_le_of_RR T
  obtain ⟨C',hC',HC'⟩ := eventually_thetaJacobi_strip_resolvent_of_RR T
  let R : ℝ := c/2
  let M := max C C'
  let K := (16*(k.factorial:ℝ)*D/c)/R^k
  have hR : 0 < R := by unfold R; positivity
  have hM : 0 < M := hC.trans_le (le_max_left ..)
  have hK : 0 < K := by unfold K R; positivity
  refine ⟨K,hK,?_⟩
  have hLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hSqrt := Real.tendsto_sqrt_atTop.comp hLog
  filter_upwards [H,HC',eventually_criticalFloor_bounds,
    hSqrt.eventually (eventually_ge_atTop (16*M/c))] with q HQ HCQ hFloor hSL
  intro r hr hRR t ht w hw a
  let L := Real.log (q:ℝ)
  let S := criticalLogScale q
  have hL : 0 < L := zero_lt_one.trans_le hFloor.1
  have ha : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a from zero_lt_one.trans_le hFloor.2.2.1)
  have hS : 0 < S := zero_lt_one.trans_le hFloor.2.1
  have hq : 0 < q := by
    by_contra! Hq
    have he : q=0 := by omega
    simp [he,L] at hL
  have hSq : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hS2 : S^2 ≤ L := by
    unfold S criticalLogScale
    rw [Real.sq_sqrt (Real.log_nonneg hFloor.1)]
    linarith only [Real.log_le_sub_one_of_pos hL]
  have hSL' : S ≤ Real.sqrt L := (Real.le_sqrt hS.le hL.le).mpr hS2
  have hgap : 2*(M*(q:ℝ)/L) ≤ (a:ℝ)*c/4 := by
    have Hsmall : 16*M*S ≤ c*L := by
      have H1 := (div_le_iff₀ hc).mp hSL
      change 16*M ≤ Real.sqrt L*c at H1
      have H2 := mul_le_mul_of_nonneg_right H1 hSq.le
      calc
        _ ≤ (16*M)*Real.sqrt L :=
          mul_le_mul_of_nonneg_left hSL' (by positivity : 0 ≤ 16*M)
        _ ≤ (Real.sqrt L*c)*Real.sqrt L := H2
        _ = c*(Real.sqrt L)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hL.le]
    have Hq := mul_le_mul_of_nonneg_left hFloor.2.2.2.1 (by positivity : 0 ≤ 2*M)
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hL).mpr
    calc
      _ = (2*M)*(q:ℝ) := by ring
      _ ≤ (2*M)*(2*(a:ℝ)*S) := Hq
      _ = ((a:ℝ)/4)*(16*M*S) := by ring
      _ ≤ ((a:ℝ)/4)*(c*L) := mul_le_mul_of_nonneg_left Hsmall (by positivity)
      _ = _ := by ring
  let B := (4*D*(q:ℝ)^2/L^2)/((a:ℝ)*c)
  let V : Set ℂ := {v | 2*(M*(q:ℝ)/L) < |(((a:ℂ)*v)).im|}
  let F (v : ℂ) := thetaMellinSymbol_logTimeSlope q t ((a:ℂ)*v)
  let G (v : ℂ) := (thetaTodaLambda q q t:ℂ)*
    (thetaJacobiPrefix q (q-1) t).charpoly.eval ((a:ℂ)*v)/
      (thetaJacobi q t).charpoly.eval ((a:ℂ)*v)
  have hAbs (v : ℂ) : |(((a:ℂ)*v)).im|=(a:ℝ)*|v.im| := by
    simp [Complex.mul_im,abs_mul,abs_of_nonneg ha.le]
  have hDisk (v : ℂ) (hv : v ∈ closedBall w R) :
      (a:ℝ)*c/4 ≤ |(((a:ℂ)*v)).im|-2*(M*(q:ℝ)/L) := by
    rw [hAbs]
    have H : c/2 ≤ |v.im| := by linarith only [abs_im_le_of_ball hv,hw,show R=c/2 from rfl]
    linarith only [mul_le_mul_of_nonneg_left H ha.le,hgap]
  have hVc : closedBall w R ⊆ V := fun v hv => by
    have H := hDisk v hv
    change 2*(M*(q:ℝ)/L)<_
    linarith only [H,mul_pos ha hc]
  have hRle {v : ℂ} (hv : v ∈ V) : 2*(C'*(q:ℝ)/L) < |(((a:ℂ)*v)).im| := by
    have H : 2*(C'*(q:ℝ)/L) ≤ 2*(M*(q:ℝ)/L) := by gcongr; exact le_max_right ..
    exact H.trans_lt hv
  have hNZ {v : ℂ} (hv : v ∈ V) :
      (thetaJacobi q t).charpoly.eval ((a:ℂ)*v) ≠ 0 :=
    fun h => (not_le_of_gt (hRle hv)) ((HCQ r hr hRR t ht).1 _ h)
  have hEq : EqOn F G V := by
    intro v hv
    have hz : (a:ℂ)*v ≠ 0 := by
      intro h0
      have HL := hRle hv
      rw [h0,Complex.zero_im,abs_zero] at HL
      have H : 0 ≤ 2*(C'*(q:ℝ)/L) := by positivity
      exact (not_lt_of_ge H) HL
    exact thetaMellinSymbol_logTimeSlope_eq_charpoly_ratio_of_RR hq hRR (by omega) ht.1 hz
  have hG : DifferentiableOn ℂ G V := by
    intro v hv
    have H : Differentiable ℂ (fun v : ℂ => (a:ℂ)*v) := by fun_prop
    have hCst : DifferentiableAt ℂ (fun _ : ℂ => (thetaTodaLambda q q t:ℂ)) v :=
      differentiableAt_const _
    exact ((hCst.mul
      ((thetaJacobiPrefix q (q-1) t).charpoly.differentiableAt.comp v (H v))).div
      ((thetaJacobi q t).charpoly.differentiableAt.comp v (H v)) (hNZ hv)).differentiableWithinAt
  have hDiff := (hG.congr (fun _ hv => hEq hv)).diffContOnCl_ball hVc
  have hB (v : ℂ) (hv : v ∈ sphere w R) : ‖F v‖ ≤ B := by
    have HV := hDisk v (sphere_subset_closedBall hv)
    have HC : 2*(C*(q:ℝ)/L) ≤ 2*(M*(q:ℝ)/L) := by gcongr; exact le_max_left ..
    have HG : (a:ℝ)*c/4 ≤ |(((a:ℂ)*v)).im|-2*(C*(q:ℝ)/L) := by linarith only [HV,HC]
    have H' : 2*(C*(q:ℝ)/L) < |(((a:ℂ)*v)).im| := by
      linarith only [HG,mul_pos ha hc]
    have H := HQ r hr hRR t ht H'
    exact H.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) HG).trans_eq (by
      unfold B L; ring))
  have HB := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hDiff hB
  change ‖iteratedDeriv k F w‖ ≤ _
  apply HB.trans
  have hQ : (q:ℝ)^2 ≤ (2*(a:ℝ)*S)^2 :=
    pow_le_pow_left₀ (by positivity) hFloor.2.2.2.1 2
  have hQ' : (q:ℝ)^2 ≤ 4*(a:ℝ)^2*L := by
    exact hQ.trans ((show (2*(a:ℝ)*S)^2 = 4*(a:ℝ)^2*S^2 by ring).trans_le
      (mul_le_mul_of_nonneg_left hS2 (by positivity)))
  have hRat : (q:ℝ)^2/((a:ℝ)*L^2) ≤ 4*(a:ℝ)/L := by
    apply (div_le_div_iff₀ (by positivity) hL).mpr
    calc
      _ ≤ (4*(a:ℝ)^2*L)*L := mul_le_mul_of_nonneg_right hQ' hL.le
      _ = _ := by ring
  let J := (4*(k.factorial:ℝ)*D/c)/R^k
  calc
    _ = J*((q:ℝ)^2/((a:ℝ)*L^2)) := by unfold J B; field_simp
    _ ≤ J*(4*(a:ℝ)/L) := mul_le_mul_of_nonneg_left hRat (by unfold J; positivity)
    _ = _ := by unfold J K L; ring


end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.thetaMellinSymbol_logTimeSlope_eq_charpoly_ratio_of_RR
#print axioms Nuttall.LimitTwo.eventually_thetaMellinSymbol_mixedSlope_le_of_RR
