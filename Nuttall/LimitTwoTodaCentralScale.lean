import Nuttall.LimitTwoTodaCentralDerivatives

/-! Uniform logarithmic cutoff for the central-model curvature. -/
namespace Nuttall.LimitTwo

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Central (8.2) and polynomial relative derivative bounds over
all p+1≤q+1 and 0<t≤T. The spatial cutoff is log q and
is independent of the evaluation point t. -/
theorem exists_eventually_todaCentralMass_jets_and_neg_log_curvature_le (T : ℝ) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ q : ℕ in atTop,
      ∀ p : ℕ, p ≤ q → ∀ t ∈ Ioc (0:ℝ) T,
        let Z := todaCentralMass (p+1) (2*q-(p+1)-1) (Real.log q)
        0 < Z t ∧ |deriv Z t| ≤ (D*(q:ℝ)^4)*Z t ∧
          |deriv (deriv Z) t| ≤ (D*(q:ℝ)^4)*Z t ∧ -deriv (deriv (fun x => Real.log (Z x))) t ≤ C*(q:ℝ)^2/(Real.log q)^2 := by
  let δ : ℝ := (Real.exp (-(1+2*(12-Real.log (4/15))))/3)/8
  let C₀ := 4/δ^2
  let X₀ := Real.pi*Real.exp (4*T)
  let c := min (1/16:ℝ) (Real.exp (-2)/8)
  have hδ : 0 < δ := by unfold δ; positivity
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hC₀ : 0 < C₀ := by unfold C₀; positivity
  have hCast : Tendsto (fun q : ℕ => (q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hCast
  have hSmall := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hCast
  refine ⟨4*C₀+192,2700*(1+2*C₀),by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (6:ℕ),
    hCast.eventually (eventually_ge_atTop (max (X₀*Real.exp 4) (max (8*X₀) (X₀^2)))),
    hLog.eventually (eventually_ge_atTop (max 1 (2*|T|+2))),
    (tendsto_order.1 hSmall).2 c hc] with q hq hX₀ hl hsmall
  intro p hp t ht Z
  let L := Real.log (q:ℝ)
  let X := Real.pi*Real.exp (4*t)
  let n := 2*q-(p+1)-1
  have hqR : (6:ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0:ℝ) < q := by linarith only [hqR]
  have hL1 : 1 ≤ L := (le_max_left ..).trans hl
  have hL₀ : 0 < L := zero_lt_one.trans_le hL1
  have hXt : 0 < X := by unfold X; positivity
  have hX : X ≤ X₀ := by
    unfold X X₀
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) Real.pi_pos.le
  have hX1 : 1 ≤ X := by
    have hExp : 1 ≤ Real.exp (4*t) := Real.one_le_exp (by linarith [ht.1])
    exact (by linarith [Real.pi_gt_three] : (1:ℝ) ≤ Real.pi).trans
      (le_mul_of_one_le_right Real.pi_pos.le hExp)
  have hB : 2 ≤ L-t := by
    have H : 2*|T|+2 ≤ L := (le_max_right ..).trans hl
    linarith only [H,ht.1,ht.2,le_abs_self T]
  have hBlo : 2*(Real.log ((q:ℝ)/X)/4)/3 ≤ L-t := by
    have hC : (q:ℝ)/X ≤ q := (div_le_iff₀ hXt).mpr (le_mul_of_one_le_right hq₀.le hX1)
    have hH := Real.log_le_log (div_pos hq₀ hXt) hC
    have H : 2*|T|+2 ≤ L := (le_max_right ..).trans hl
    linarith only [H,hL1,hH,ht.2,le_abs_self T]
  have HS := (div_lt_iff₀ hq₀).mp hsmall
  have HS₁ : L ≤ (1/16:ℝ)*(q:ℝ) :=
    HS.le.trans (mul_le_mul_of_nonneg_right (min_le_left ..) hq₀.le)
  have HS₂ : L ≤ (Real.exp (-2)/8)*(q:ℝ) :=
    HS.le.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hq₀.le)
  have hBq : L-t ≤ ((q:ℝ)-1)/2 := by linarith only [HS₁,hqR,ht.1]
  have hcut : L-t ≤ (((2*q)-2:ℕ):ℝ)/4*Real.exp (-2) := by
    have H : (q:ℝ) ≤ (((2*q)-2:ℕ):ℝ) := by exact_mod_cast (show q ≤ 2*q-2 by omega)
    have J := mul_le_mul_of_nonneg_right H (Real.exp_pos (-2)).le
    nlinarith only [HS₂,ht.1,J,mul_nonneg hq₀.le (Real.exp_pos (-2)).le]
  have hn : (q:ℝ)/2 ≤ n := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact_mod_cast (show q ≤ n*2 by dsimp [n]; omega)
  have hn₀ : (0:ℝ) < n := by linarith only [hn,hq₀]
  have hhalf : 3*(L-t)/(n:ℝ) ≤ 1/2 := (div_le_iff₀ hn₀).mpr (by linarith only [HS₁,hn,ht.1])
  have e : X=Real.pi*Real.exp (4*t) := rfl
  obtain ⟨hZ,H1,H2,H⟩ := todaCentralMass_jets_and_neg_log_curvature_le hq hp ht.1 hB
    ((mul_le_mul_of_nonneg_right hX (Real.exp_pos 4).le).trans ((le_max_left ..).trans hX₀))
    ((mul_le_mul_of_nonneg_left hX (by norm_num)).trans ((le_max_left ..).trans
      ((le_max_right ..).trans hX₀)))
    ((pow_le_pow_left₀ hXt.le hX 2).trans ((le_max_right ..).trans
      ((le_max_right ..).trans hX₀))) hBlo hBq hcut hhalf
  have hK : (inverseMomentBound 2 (q:ℝ)).toReal = C₀/L^2 := by
    unfold inverseMomentBound C₀
    change (ENNReal.ofReal (4*((δ*L)^2)⁻¹)).toReal = _
    rw [ENNReal.toReal_ofReal (by positivity)]
    field_simp
  have hKbound : (inverseMomentBound 2 (q:ℝ)).toReal ≤ C₀ := by
    rw [hK,div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right (by positivity) (by nlinarith only [hL1,sq_nonneg (L-1)])
  have hqn : (n:ℝ) ≤ 2*(q:ℝ) := by
    exact_mod_cast (show n ≤ 2*q by dsimp [n]; omega)
  have hpq : (p:ℝ) ≤ q := by exact_mod_cast hp
  have hD : 100*((n:ℝ)+1)^2*((p:ℝ)+2)*
      (1+((p:ℝ)+1)*(inverseMomentBound 2 (q:ℝ)).toReal)
        ≤ (2700*(1+2*C₀))*(q:ℝ)^4 := by
    have hR : 1+((p:ℝ)+1)*(inverseMomentBound 2 (q:ℝ)).toReal ≤ (1+2*C₀)*(q:ℝ) := by
      have E := mul_le_mul (show (p:ℝ)+1 ≤ 2*(q:ℝ) by linarith only [hpq,hqR])
        hKbound (by positivity : 0 ≤ (inverseMomentBound 2 (q:ℝ)).toReal)
        (by positivity : 0 ≤ 2*(q:ℝ))
      linarith only [E,hqR]
    have J := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+1)
      (show (n:ℝ)+1 ≤ 3*(q:ℝ) by linarith only [hqn,hqR]) 2
    have P : (p:ℝ)+2 ≤ 3*(q:ℝ) := by linarith only [hpq,hqR]
    calc
      _ ≤ 100*(3*(q:ℝ))^2*(3*(q:ℝ))*((1+2*C₀)*(q:ℝ)) := by gcongr
      _ = _ := by ring
  refine ⟨hZ,H1.trans (mul_le_mul_of_nonneg_right hD hZ.le),
    H2.trans (mul_le_mul_of_nonneg_right hD hZ.le),H.trans ?_⟩
  rw [hK]
  have hnp : (n:ℝ)*((p:ℝ)+1) ≤ 4*(q:ℝ)^2 := by
    have hp2 : ((p:ℝ)+1) ≤ 2*(q:ℝ) := by exact_mod_cast (show p+1 ≤ 2*q by omega)
    have hn2 : (n:ℝ) ≤ 2*(q:ℝ) := by exact_mod_cast (show n ≤ 2*q by dsimp [n]; omega)
    exact (mul_le_mul hn2 hp2 (by positivity) (by positivity)).trans_eq (by ring)
  have hLq : L ≤ (q:ℝ) := by
    exact (Real.log_le_sub_one_of_pos hq₀).trans (by linarith)
  have hRatio : 1 ≤ (q:ℝ)^2/L^2 :=
    (le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul] using pow_le_pow_left₀ hL₀.le hLq 2)
  calc
    _ ≤ 4*(q:ℝ)^2*(C₀/L^2)+192*((q:ℝ)^2/L^2) :=
      add_le_add (mul_le_mul_of_nonneg_right hnp (by positivity))
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hRatio (by norm_num : (0:ℝ) ≤ 192))
    _ = _ := by ring

/-- Central (8.2) with explicit uniform q²/log²q scale over
all p+1≤q+1 and 0<t≤T. The spatial cutoff is log q and
is independent of the evaluation point t. -/
theorem exists_eventually_todaCentralMass_neg_log_curvature_le (T : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop,
      ∀ p : ℕ, p ≤ q → ∀ t ∈ Ioc (0:ℝ) T,
        let Z := todaCentralMass (p+1) (2*q-(p+1)-1) (Real.log q)
        0 < Z t ∧ -deriv (deriv (fun x => Real.log (Z x))) t ≤ C*(q:ℝ)^2/(Real.log q)^2 := by
  obtain ⟨C,D,hC,_,H⟩ := exists_eventually_todaCentralMass_jets_and_neg_log_curvature_le T
  exact ⟨C,hC,H.mono fun q H p hp t ht => ⟨(H p hp t ht).1,(H p hp t ht).2.2.2⟩⟩

end Nuttall.LimitTwo

#print axioms Nuttall.LimitTwo.exists_eventually_todaCentralMass_neg_log_curvature_le

#print axioms Nuttall.LimitTwo.exists_eventually_todaCentralMass_jets_and_neg_log_curvature_le
