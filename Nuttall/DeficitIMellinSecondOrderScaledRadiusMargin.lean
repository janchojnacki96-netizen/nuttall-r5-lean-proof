import Nuttall.DeficitIMellinSecondOrderSaddleReserve

/-! The physical guarded half-plane in §10 at the cubic logarithmic
radius. All scalar thresholds are independent of X and of the saddle. -/

namespace Nuttall.DeficitI

open Filter
open scoped Topology

noncomputable section
set_option autoImplicit false

/-- One cubic-radius estimate using only the physical tip reserve
and the lower Lambert scale. -/
theorem mellin_scaled_radius_margin_secondOrder
    {q ε a c κ M P : ℝ}
    (hq : 0 < q) (hl : 0 < Real.log q) (hc : 0 < c) (hκ : 0 < κ)
    (hεL : κ ≤ ε*Real.log q) (ha : c/(Real.log q)^2 ≤ a)
    (hroom : 2*M/c ≤ Real.log q) (hguard : P < 2*c*κ*q/(Real.log q)^3) :
    let ell := Real.log q
    let d := 4*q*ε
    let ρ := 1/ell^3
    4*c*κ*q/ell^3 ≤ d*a ∧
    c/(2*ell^2) ≤ a-M*ρ ∧
    2*c*κ*q/ell^3 ≤ d*(a-M*ρ) ∧
    4*κ*q/ell^4 ≤ d*ρ ∧
    ∀ w : ℂ, a-M*ρ ≤ w.re → P < ((d:ℂ)*w).re := by
  intro ell d ρ
  have hκeps : κ/ell ≤ ε := (div_le_iff₀ hl).2 hεL
  have hBase : (4*q)*(κ/ell) ≤ d := mul_le_mul_of_nonneg_left hκeps (by positivity)
  have hBasePos : 0 < (4*q)*(κ/ell) := mul_pos (mul_pos (by norm_num) hq) (div_pos hκ hl)
  have hd : 0 < d := hBasePos.trans_le hBase
  have hroom' : 2*M ≤ ell*c := (div_le_iff₀ hc).1 hroom
  have hrad : M*ρ ≤ c/(2*ell^2) := by
    change M*(1/ell^3) ≤ c/(2*ell^2)
    rw [mul_one_div]
    apply (div_le_div_iff₀ (pow_pos hl 3) (mul_pos (by norm_num) (pow_pos hl 2))).2
    calc
      M*(2*ell^2) = (2*M)*ell^2 := by ring
      _ ≤ (ell*c)*ell^2 := mul_le_mul_of_nonneg_right hroom' (sq_nonneg ell)
      _ = c*ell^3 := by ring
  have hcHalf : 0 < c/(2*ell^2) :=
    div_pos hc (mul_pos (by norm_num) (pow_pos hl 2))
  have hHalf : c/ell^2 = 2*(c/(2*ell^2)) := by
    field_simp [hl.ne'] <;> ring
  have ham : c/(2*ell^2) ≤ a-M*ρ := by
    have ha' : c/ell^2 ≤ a := ha
    linarith only [hHalf,ha',hrad]
  have hs₀ : 4*c*κ*q/ell^3 ≤ d*a := by
    calc
      _ = ((4*q)*(κ/ell))*(c/ell^2) := by field_simp [hl.ne'] <;> ring
      _ ≤ _ := mul_le_mul hBase ha (div_pos hc (pow_pos hl 2)).le hd.le
  have hs₁ : 2*c*κ*q/ell^3 ≤ d*(a-M*ρ) := by
    calc
      _ = ((4*q)*(κ/ell))*(c/(2*ell^2)) := by field_simp [hl.ne'] <;> ring
      _ ≤ _ := mul_le_mul hBase ham hcHalf.le hd.le
  have hsρ : 4*κ*q/ell^4 ≤ d*ρ := by
    calc
      _ = ((4*q)*(κ/ell))*ρ := by dsimp only [ρ]; field_simp [hl.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBase (div_nonneg zero_le_one (pow_pos hl 3).le)
  refine ⟨hs₀,ham,hs₁,hsρ,?_⟩
  intro w hw
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact (hguard.trans_le hs₁).trans_le (mul_le_mul_of_nonneg_left hw hd.le)

/-- The fixed tube width and scaled real-part guard come before the
rank, and that rank comes before every allowed physical Mellin point. -/
theorem eventually_mellin_scaled_radius_margin_secondOrder
    {A₀ δ M P : ℝ} (hA₀ : 0 < A₀) (hδ : 0 < δ) :
    let C := (9/4:ℝ)-2*Real.log 2
    let E := mellinEpsilonUpper A₀
    let c := secondOrderSaddleReserve C E δ
    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) {X a b u h R lam : ℝ} (hX : 0 < X),
        Real.pi ≤ X → X ≤ A₀*(q:ℝ) →
        0 < R → 0 < u → 0 ≤ b → 1 ≤ lam →
        lam ≤ 1+1/secondOrderWindowDenom δ (q:ℝ) →
        let ε := (mellinW q X hq hX)⁻¹
        let ell := Real.log (q:ℝ)
        let d := 4*(q:ℝ)*ε
        let ρ := 1/ell^3
        h=lam*R/(2+ε*R) → u=R-h → a=u-h → b^2=4*u*h →
        2/R=1+ε*(Real.log u+1-C) →
        0 < ε ∧ ε ≤ E ∧ (1/2:ℝ) ≤ ε*ell ∧
        c/ell^2 ≤ a ∧
        2*c*(q:ℝ)/ell^3 ≤ d*a ∧
        c/(2*ell^2) ≤ a-M*ρ ∧
        c*(q:ℝ)/ell^3 ≤ d*(a-M*ρ) ∧
        2*(q:ℝ)/ell^4 ≤ d*ρ ∧
        ∀ w : ℂ, a-M*ρ ≤ w.re → P < ((d:ℂ)*w).re := by
  intro C E c
  have hE : 0 ≤ E := (mellinEpsilonUpper_pos hA₀).le
  have hc : 0 < c := secondOrderSaddleReserve_pos hE hδ
  let B := max P 0+1
  have hB : 0 < B := by
    dsimp only [B]
    linarith only [le_max_right P (0:ℝ)]
  have hPB : P < B := by
    dsimp only [B]
    linarith only [le_max_left P (0:ℝ)]
  have hL : Tendsto (fun q : ℕ => Real.log (q:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLq : Tendsto (fun q : ℕ => Real.log (q:ℝ)^3/(q:ℝ)) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n:=3)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  obtain ⟨Q,_,hQ⟩ := mellinW_inv_mul_log_eventually (κ:=(1/2:ℝ)) (by norm_num)
  filter_upwards [eventually_mellinSaddle_tip_clearance_secondOrder hA₀ hδ,
    eventually_ge_atTop Q, hL.eventually (eventually_gt_atTop (0:ℝ)),
    hL.eventually (eventually_ge_atTop (2*M/c)),
    (tendsto_order.1 hLq).2 (c/B) (div_pos hc hB)] with q hSad hRank hl hroom hsmall
  intro hq X a b u h R lam hX hπ hXA hR hu hb hlamLo hlam ε ell d ρ hS hU hA hb₂ hSolve
  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq
  have ha : c/ell^2 ≤ a :=
    hSad hq hX hπ hXA hR hu hb hlamLo hlam hS hU hA hb₂ hSolve
  obtain ⟨hε,hεE⟩ := mellinW_inv_le_uniform hq hX hA₀ hXA
  have he : (1/2:ℝ) ≤ ε*ell := hQ q hRank hq hX hπ
  have hBp : B < c*(q:ℝ)/ell^3 := by
    have hh := (div_lt_div_iff₀ hqR hB).1 hsmall
    apply (lt_div_iff₀ (pow_pos hl 3)).2
    simpa only [mul_comm B] using hh
  have hguard : P < 2*c*(1/2:ℝ)*(q:ℝ)/ell^3 := by
    calc
      P < c*(q:ℝ)/ell^3 := hPB.trans hBp
      _ = _ := by ring
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ :=
    mellin_scaled_radius_margin_secondOrder hqR hl hc (by norm_num : (0:ℝ)<1/2)
      he ha hroom hguard
  refine ⟨hε,hεE,he,ha,?_,h₁,?_,?_,h₄⟩
  · calc
      _ = 4*c*(1/2:ℝ)*(q:ℝ)/ell^3 := by ring
      _ ≤ _ := h₀
  · calc
      _ = 2*c*(1/2:ℝ)*(q:ℝ)/ell^3 := by ring
      _ ≤ _ := h₂
  · calc
      _ = 4*(1/2:ℝ)*(q:ℝ)/ell^4 := by ring
      _ ≤ _ := h₃

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.mellin_scaled_radius_margin_secondOrder
#print axioms Nuttall.DeficitI.eventually_mellin_scaled_radius_margin_secondOrder
