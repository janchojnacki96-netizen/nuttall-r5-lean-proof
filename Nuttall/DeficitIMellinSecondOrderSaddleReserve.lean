import Nuttall.DeficitIMellinSecondOrderLambert
import Nuttall.DeficitISecondOrderArithmetic

/-! The closed-form §10 saddle reserve. This does not use (a ge 0)
as a hypothesis, or assume a convergent subsequence of saddle choices.
The large-ε case is separated before using the sharp Lambert bound. -/

noncomputable section

namespace Nuttall.DeficitI

open Filter
open scoped Topology

set_option autoImplicit false

def secondOrderULogCap (C : ℝ) : ℝ :=
  saddleDeviation C / 2 + endpointRMax C ^ 2 / 4

def secondOrderEpsilonSplit (C δ : ℝ) : ℝ :=
  δ / (4 * secondOrderULogCap C)

def secondOrderSaddleReserve (C E δ : ℝ) : ℝ :=
  let m := min (secondOrderEpsilonSplit C δ * endpointRMin C / 4) (δ / 8)
  endpointRMin C * (2*m) / (2 + E * endpointRMax C)

private theorem secondOrderULogCap_pos (C : ℝ) : 0 < secondOrderULogCap C := by
  unfold secondOrderULogCap
  exact add_pos_of_pos_of_nonneg (half_pos (saddleDeviation_pos C))
    (div_nonneg (sq_nonneg _) (by norm_num))

theorem secondOrderSaddleReserve_pos {C E δ : ℝ} (hE : 0 ≤ E) (hδ : 0 < δ) :
    0 < secondOrderSaddleReserve C E δ := by
  have hSplit : 0 < secondOrderEpsilonSplit C δ :=
    div_pos hδ (mul_pos (by norm_num) (secondOrderULogCap_pos C))
  have hMin := endpointRMin_pos C
  have hMax := endpointRMax_pos C
  unfold secondOrderSaddleReserve
  dsimp only
  have hm : 0 < min (secondOrderEpsilonSplit C δ * endpointRMin C / 4) (δ/8) :=
    lt_min (div_pos (mul_pos hSplit hMin) (by norm_num)) (div_pos hδ (by norm_num))
  positivity

private theorem log_u_le_secondOrderULogCap
    {C u h R lam ε : ℝ}
    (hu : 0 < u) (hR : 0 < R) (hε : 0 ≤ ε) (hLam : 1 ≤ lam)
    (hRmax : R ≤ endpointRMax C) (hNear : |R-2| ≤ saddleDeviation C*ε)
    (hU : u=R-h) (hS : h=lam*R/(2+ε*R)) :
    Real.log u ≤ secondOrderULogCap C * ε := by
  have hDen : 0 < 2+ε*R := by positivity
  have hH : R/(2+ε*R) ≤ h := by
    rw [hS]
    apply div_le_div_of_nonneg_right _ hDen.le
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hLam hR.le
  have hU' : u ≤ R - R/(2+ε*R) := by linarith only [hU,hH]
  have hEq : R - R/(2+ε*R) = R/2 + ε*R^2/(2*(2+ε*R)) := by
    field_simp [hDen.ne'] <;> ring
  have hFrac : ε*R^2/(2*(2+ε*R)) ≤ ε*R^2/4 :=
    div_le_div_of_nonneg_left (mul_nonneg hε (sq_nonneg _)) (by norm_num)
      (by nlinarith only [mul_nonneg hε hR.le])
  have hSq : R^2 ≤ endpointRMax C ^ 2 := pow_le_pow_left₀ hR.le hRmax 2
  have hSε := mul_le_mul_of_nonneg_left hSq hε
  have hStep := Real.log_le_sub_one_of_pos hu
  have hδR := (abs_le.mp hNear).2
  unfold secondOrderULogCap
  nlinarith only [hStep,hU',hEq,hFrac,hSε,hδR]

private theorem secondOrder_reciprocalExact
    {W u R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hWε : ε*W=1)
    (hsolve : 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2))) :
    let A := W+Real.log u+1-(9/4-2*Real.log 2)
    0 < A ∧ ε*R/2=1/A := by
  intro A
  have hProduct : (ε*R/2)*A = 1 := by
    calc
      _ = R/2 * (ε*W + ε*(Real.log u+1-(9/4-2*Real.log 2))) := by dsimp only [A]; ring
      _ = R/2 * (2/R) := by rw [hWε, ← hsolve]
      _ = 1 := by field_simp [hR.ne'] <;> ring
  have hPos : 0 < ε*R/2 := by positivity
  have hA : 0 < A := by
    by_contra! hBad
    have H := mul_nonpos_of_nonneg_of_nonpos hPos.le hBad
    linarith only [H,hProduct]
  exact ⟨hA,(eq_div_iff hA.ne').2 hProduct⟩

private theorem secondOrder_offset_cancellation :
    mellinSecondOrderLambertOffset + 1 - (9/4-2*Real.log 2) = -Real.log Real.pi := by
  have h4 : Real.log (4:ℝ) = 2 * Real.log 2 := by
    rw [show (4:ℝ)=2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  unfold mellinSecondOrderLambertOffset
  rw [Real.log_mul (by norm_num) Real.pi_pos.ne', h4]
  ring

set_option maxHeartbeats 900000 in
theorem saddle_a_lower_secondOrder_of_log_controls
    {E δ ell W a b u h R lam ε : ℝ} (hδ : 0<δ)
    (hEll : 1 ≤ ell)
    (hD : 3 ≤ ell-Real.log ell-Real.log Real.pi+δ)
    (hDUpper : ell-Real.log ell-Real.log Real.pi+δ ≤ 2*ell)
    (hDGap : 1/(ell-Real.log ell-Real.log Real.pi+δ) ≤
      secondOrderEpsilonSplit (9/4-2*Real.log 2) δ * endpointRMin (9/4-2*Real.log 2) / 4)
    (hW : W≤ell-Real.log ell+mellinSecondOrderLambertOffset+δ/4) (hWε : ε*W=1)
    (hR : 0<R) (hu : 0<u) (hb : 0≤b) (hε : 0<ε) (hεE : ε≤E)
    (hLamLo : 1≤lam) (hLam : lam≤1+1/(ell-Real.log ell-Real.log Real.pi+δ))
    (hS : h=lam*R/(2+ε*R)) (hU : u=R-h) (hA : a=u-h) (hb₂ : b^2=4*u*h)
    (hsolve : 2/R=1+ε*(Real.log u+1-(9/4-2*Real.log 2))) :
    secondOrderSaddleReserve (9/4-2*Real.log 2) E δ / ell^2 ≤ a := by
  let C := (9/4:ℝ)-2*Real.log 2
  let D := ell-Real.log ell-Real.log Real.pi+δ
  let split := secondOrderEpsilonSplit C δ
  let B₀ := split*endpointRMin C/4
  let m := min B₀ (δ/8)
  have hEll0 : 0 < ell := zero_lt_one.trans_le hEll
  have hD0 : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have hLamHi : lam ≤ (4:ℝ)/3 := by
    have H : 1/D ≤ 1/(3:ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD
    change lam ≤ 1+1/D at hLam
    linarith only [hLam,H]
  obtain ⟨hRL,hRU,huL,huU,_,_,_,_⟩ :=
    endpointSaddle_box hR hu hb hε.le hεE ((by norm_num : (1/2:ℝ)≤1).trans hLamLo)
      hLamHi hS hU hb₂ hsolve
  have hMin := endpointRMin_pos C
  have hMax := endpointRMax_pos C
  have hE : 0 ≤ E := hε.le.trans hεE
  have hSplit : 0 < split := div_pos hδ (mul_pos (by norm_num) (secondOrderULogCap_pos C))
  have hB₀ : 0 < B₀ := div_pos (mul_pos hSplit hMin) (by norm_num)
  have hm : 0 < m := lt_min hB₀ (div_pos hδ (by norm_num))
  have hGap : m/ell^2 ≤ ε*R/2 - 1/D := by
    by_cases hs : ε≤split
    · have hUL := log_u_le_secondOrderULogCap hu hR hε.le hLamLo hRU
        (saddle_R_near_two hR hRU huL huU hε.le hsolve) hU hS
      have hSmall : Real.log u ≤ δ/4 := hUL.trans (by
        have H := mul_le_mul_of_nonneg_left hs (secondOrderULogCap_pos C).le
        have he : secondOrderULogCap C * split = δ/4 := by
          dsimp only [split,secondOrderEpsilonSplit]
          field_simp [(secondOrderULogCap_pos C).ne'] <;> ring
        simpa only [he] using H)
      obtain ⟨hZ,hRec⟩ := secondOrder_reciprocalExact hR hε hWε hsolve
      let Z := W+Real.log u+1-C
      have hZ0 : 0 < Z := hZ
      have hR' : ε*R/2 = 1/Z := hRec
      have hZcap : Z ≤ D-δ/2 := by
        dsimp only [Z,D,C]
        linarith only [hW,hSmall,secondOrder_offset_cancellation]
      have hZD : Z*D ≤ 4*ell^2 := by
        have hz : Z ≤ 2*ell := (show Z ≤ D by linarith only [hZcap,hδ]).trans hDUpper
        nlinarith only [mul_le_mul hz hDUpper hD0.le (show 0≤2*ell by positivity)]
      have hGain : (δ/8)/ell^2 ≤ 1/Z - 1/D := by
        have hDiff : 1/Z - 1/D = (D-Z)/(Z*D) := by field_simp [hZ0.ne',hD0.ne'] <;> ring
        rw [hDiff]
        calc
          _ = (δ/2)/(4*ell^2) := by field_simp [hEll0.ne'] <;> ring
          _ ≤ (δ/2)/(Z*D) := div_le_div_of_nonneg_left (half_pos hδ).le
            (mul_pos hZ0 hD0) hZD
          _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [hZcap]) (mul_pos hZ0 hD0).le
      rw [hR']
      exact (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hGain
    · have hEps : split * endpointRMin C ≤ ε*R :=
        mul_le_mul (le_of_not_ge hs) hRL hMin.le hε.le
      have hGap₀ : B₀ ≤ ε*R/2-1/D := by
        change 1/D ≤ B₀ at hDGap
        dsimp only [B₀] at hDGap ⊢
        linarith only [hEps,hDGap]
      have hE2 : (1:ℝ)≤ell^2 := by simpa only [one_pow] using
        (pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) hEll 2)
      have hML : m/ell^2 ≤ m := by
        simpa only [div_one] using div_le_div_of_nonneg_left hm.le
          (show (0:ℝ)<1 by norm_num) hE2
      exact hML.trans ((min_le_left _ _).trans hGap₀)
  have hNum : (2*m)/ell^2 ≤ ε*R-2*(lam-1) := by
    change lam ≤ 1+1/D at hLam
    rw [mul_div_assoc]
    linarith only [hGap,hLam]
  have hDen : 0 < 2+ε*R := by positivity
  have hAeq : a = R*(ε*R-2*(lam-1))/(2+ε*R) := by
    rw [hA,hU,hS]
    field_simp [hDen.ne'] <;> ring
  have hmN : 0 ≤ (2*m)/ell^2 := by positivity
  have hN : 0 ≤ ε*R-2*(lam-1) := hmN.trans hNum
  rw [hAeq]
  calc
    _ = (endpointRMin C*((2*m)/ell^2)) / (2+E*endpointRMax C) := by
      change (endpointRMin C*(2*m)/(2+E*endpointRMax C))/ell^2 = _
      have hDen' : 0 < 2+E*endpointRMax C := by positivity
      field_simp [hEll0.ne',hDen'.ne'] <;> ring
    _ ≤ _ := div_le_div₀ (mul_nonneg hR.le hN) (mul_le_mul hRL hNum hmN hR.le)
      hDen (add_le_add (le_refl (2:ℝ)) (mul_le_mul hεE hRU hR.le hE))

private theorem secondOrderWindow_tendsto_atTop (δ : ℝ) :
    Tendsto (fun q : ℕ => secondOrderWindowDenom δ (q:ℝ)) atTop atTop := by
  have hL : Tendsto (fun q : ℕ => Real.log (q:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto (fun q : ℕ => Real.log (Real.log (q:ℝ))/Real.log (q:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  apply tendsto_atTop.2
  intro K
  filter_upwards [hL.eventually (eventually_gt_atTop (0:ℝ)),
    hL.eventually (eventually_ge_atTop (2*(K+Real.log Real.pi-δ))),
    (tendsto_order.1 hLL).2 (1/2) (by norm_num)] with q hLq hK hLLq
  have H := (div_lt_iff₀ hLq).1 hLLq
  unfold secondOrderWindowDenom
  linarith only [hK,H]

set_option maxHeartbeats 950000 in
/-- Genuine uniform positive tip reserve for the larger §10 rank
window. The rank threshold is chosen before all X and saddle data.
No box assumption on the sign of a is needed. -/
theorem eventually_mellinSaddle_tip_clearance_secondOrder
    {A₀ δ : ℝ} (hA₀ : 0 < A₀) (hδ : 0 < δ) :
    let C := (9/4:ℝ)-2*Real.log 2
    let E := mellinEpsilonUpper A₀
    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0<q) {X a b u h R lam : ℝ} (hX : 0<X),
        Real.pi ≤ X → X ≤ A₀*(q:ℝ) →
        0<R → 0<u → 0≤b → 1≤lam →
        lam≤1+1/secondOrderWindowDenom δ (q:ℝ) →
        let ε := (mellinW q X hq hX)⁻¹
        h=lam*R/(2+ε*R) → u=R-h → a=u-h → b^2=4*u*h →
        2/R=1+ε*(Real.log u+1-C) →
        secondOrderSaddleReserve C E δ / (Real.log (q:ℝ))^2 ≤ a := by
  intro C E
  let B₀ := secondOrderEpsilonSplit C δ * endpointRMin C / 4
  have hB : 0 < B₀ :=
    div_pos (mul_pos (div_pos hδ (mul_pos (by norm_num) (secondOrderULogCap_pos C)))
      (endpointRMin_pos C)) (by norm_num)
  have hL : Tendsto (fun q : ℕ => Real.log (q:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hD := secondOrderWindow_tendsto_atTop δ
  filter_upwards [hL.eventually (eventually_ge_atTop (1:ℝ)),
    hL.eventually (eventually_ge_atTop (δ-Real.log Real.pi)),
    hD.eventually (eventually_ge_atTop (3:ℝ)),
    hD.eventually (eventually_ge_atTop (1/B₀)),
    eventually_mellinW_le_secondOrder_envelope (δ/4) (by positivity)]
    with q hLq hLLq hDq hDlarge hW
  intro hq X a b u h R lam hX hπ hXU hR hu hb hLamLo hLam ε hS hU hA hb₂ hsolve
  let W := mellinW q X hq hX
  let D := secondOrderWindowDenom δ (q:ℝ)
  have hD0 : 0 < D := lt_of_lt_of_le (by norm_num) hDq
  have hDgap : 1/D ≤ B₀ := by
    have H := (div_le_iff₀ hB).1 (show 1/B₀ ≤ D from hDlarge)
    exact (div_le_iff₀ hD0).2 (by simpa only [mul_comm] using H)
  have hDup : D ≤ 2*Real.log (q:ℝ) := by
    dsimp only [D,secondOrderWindowDenom]
    linarith only [hLLq,Real.log_nonneg hLq]
  obtain ⟨hε,hεE⟩ := mellinW_inv_le_uniform hq hX hA₀ hXU
  have hWε : ε*W=1 := by
    have H : 0 < W := (mellinW_spec hq hX).1
    change W⁻¹*W=1
    field_simp [H.ne']
  exact saddle_a_lower_secondOrder_of_log_controls hδ hLq hDq hDup hDgap
    (hW hq hX hπ) hWε hR hu hb hε hεE hLamLo hLam hS hU hA hb₂ hsolve

end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.secondOrderSaddleReserve_pos
#print axioms Nuttall.DeficitI.saddle_a_lower_secondOrder_of_log_controls

#print axioms Nuttall.DeficitI.eventually_mellinSaddle_tip_clearance_secondOrder
