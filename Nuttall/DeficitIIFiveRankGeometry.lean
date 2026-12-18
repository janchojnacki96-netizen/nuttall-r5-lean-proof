import Nuttall.DeficitIITuningParameterGuards
import Nuttall.DeficitIIAdjacentSaddle
import Nuttall.DeficitIINegativeWitnessBridge
import Nuttall.DeficitIMellinScalarSaddle
import Mathlib.Tactic

/-! A16: signed scalar saddles for the five literal ranks and their
predecessors, uniformly on the A15 windows. No determinant hypotheses. -/
namespace Nuttall.DeficitII
open Filter Set
open Nuttall.DeficitI.MellinScalarSaddle
open scoped Topology
noncomputable section

abbrev tempoA16L : ℝ :=
  1 + |Real.log (1/2)| + |Real.log 3| + |1-tempoSaddleC|

private theorem tempoA16_L_pos : 0 < tempoA16L := by
  dsimp only [tempoA16L]
  positivity

private theorem tempoA16_log_bound {v : ℝ}
    (hv : 1/2 ≤ v) (hv' : v ≤ 3) :
    |Real.log v+1-tempoSaddleC| ≤ tempoA16L := by
  have hpos : 0 < v := by linarith
  have h₁ := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hv
  have h₂ := Real.log_le_log hpos hv'
  unfold tempoA16L
  apply abs_le.mpr
  constructor
  · linarith only [h₁, neg_abs_le (Real.log (1/2)), neg_abs_le (1-tempoSaddleC), abs_nonneg (Real.log 3)]
  · linarith only [h₂, le_abs_self (Real.log 3), le_abs_self (1-tempoSaddleC), abs_nonneg (Real.log (1/2))]

private theorem tempoA16_penalty {e v : ℝ} (he : 0 ≤ e)
    (hsmall : e*tempoA16L ≤ 1/4) (hv : 1/2 ≤ v) (hv' : v ≤ 3) :
    |e*(Real.log v+1-tempoSaddleC)| ≤ 1/4 := by
  rw [abs_mul, abs_of_nonneg he]
  exact (mul_le_mul_of_nonneg_left
    (tempoA16_log_bound hv hv') he).trans hsmall

/-- The actual central a=0 equation, bracketed near one. -/
theorem tempoA16_central_exists {e : ℝ} (he : 0 ≤ e)
    (hsmall : e*tempoA16L ≤ 1/4) :
    ∃ v : ℝ, v ∈ Icc (1/2) (3/2) ∧
      1/v = 1+e*(Real.log v+1-tempoSaddleC) := by
  let f (v : ℝ) :=
    1/v-(1+e*(Real.log v+1-tempoSaddleC))

  have hf : ContinuousOn f (Icc (1/2) (3/2)) := by
    apply continuousOn_of_forall_continuousAt
    intro v hv
    have hv0 : 0 < v := by linarith [hv.1]
    have hlog := Real.continuousAt_log hv0.ne'
    exact (continuousAt_const.div continuousAt_id hv0.ne').sub
      (continuousAt_const.add (continuousAt_const.mul
        ((hlog.add continuousAt_const).sub continuousAt_const)))

  have hleft : 0 ≤ f (1/2) := by
    have H := (abs_le.mp (tempoA16_penalty he hsmall
      (v:=1/2) le_rfl (by norm_num))).2
    dsimp only [f]
    rw [show (1:ℝ)/(1/2)=2 by norm_num]
    linarith only [H]

  have hright : f (3/2) ≤ 0 := by
    have H := (abs_le.mp (tempoA16_penalty he hsmall
      (v:=3/2) (by norm_num) (by norm_num))).1
    dsimp only [f]
    rw [show (1:ℝ)/(3/2)=2/3 by norm_num]
    linarith only [H]

  obtain ⟨v,hv,hz⟩ := (intermediate_value_Icc'
    (show (1/2:ℝ) ≤ 3/2 by norm_num) hf)
    (show (0:ℝ) ∈ Icc (f (3/2)) (f (1/2)) from
      ⟨hright,hleft⟩)

  exact ⟨v,hv,sub_eq_zero.mp hz⟩

/-- Totalize only outside the small-parameter region. -/
def tempoA16CentralU (e : ℝ) : ℝ :=
  if h : 0 ≤ e ∧ e*tempoA16L ≤ 1/4 then
    Classical.choose (tempoA16_central_exists h.1 h.2)
  else 1

theorem tempoA16_central_spec {e : ℝ} (he : 0 ≤ e)
    (hs : e*tempoA16L ≤ 1/4) :
    let v := tempoA16CentralU e
    v ∈ Icc (1/2) (3/2) ∧
      1/v = 1+e*(Real.log v+1-tempoSaddleC) := by
  dsimp only
  unfold tempoA16CentralU
  rw [dif_pos
    (show 0 ≤ e ∧ e*tempoA16L ≤ 1/4 from ⟨he,hs⟩)]
  exact Classical.choose_spec (tempoA16_central_exists he hs)

/-- A direct signed comparison of the two reciprocal equations.
The log term has the opposite monotonicity to the reciprocal. -/
theorem tempoA16_central_move {e e₀ v v₀ : ℝ} (he : 0 ≤ e)
    (hv : v ∈ Icc (1/2) (3/2))
    (hv₀ : v₀ ∈ Icc (1/2) (3/2))
    (hsol : 1/v = 1+e*(Real.log v+1-tempoSaddleC))
    (hsol₀ : 1/v₀ = 1+e₀*(Real.log v₀+1-tempoSaddleC)) :
    |v-v₀| ≤ 4*tempoA16L*|e-e₀| := by

  have hvp : 0 < v := by linarith [hv.1]
  have hv₀p : 0 < v₀ := by linarith [hv₀.1]

  let z := (e-e₀)*(Real.log v₀+1-tempoSaddleC)

  have hz : |z| ≤ tempoA16L*|e-e₀| := by
    dsimp only [z]
    rw [abs_mul, mul_comm (tempoA16L : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (tempoA16_log_bound hv₀.1
        (hv₀.2.trans (by norm_num)))
      (abs_nonneg _)

  have hrec : 1/v-1/v₀ =
      e*(Real.log v-Real.log v₀)+z := by
    rw [hsol,hsol₀]
    dsimp only [z]
    ring

  have hcross : v₀-v =
      v*v₀*(e*(Real.log v-Real.log v₀)+z) := by
    rw [← hrec]
    field_simp [hvp.ne',hv₀p.ne'] <;> ring

  have hprod : 0 ≤ v*v₀ :=
    mul_nonneg hvp.le hv₀p.le

  have hprod' : v*v₀ ≤ 4 := by
    calc
      _ ≤ (2:ℝ)*2 := mul_le_mul
        (hv.2.trans (by norm_num))
        (hv₀.2.trans (by norm_num))
        hv₀p.le (by norm_num)
      _ = _ := by norm_num

  have hmax := mul_le_mul_of_nonneg_right hprod'
    (mul_nonneg tempoA16_L_pos.le (abs_nonneg (e-e₀)))

  have hlow :=
    mul_le_mul_of_nonneg_left (abs_le.mp hz).1 hprod

  have hupp :=
    mul_le_mul_of_nonneg_left (abs_le.mp hz).2 hprod

  rcases le_total v v₀ with h | h

  · have hl := Real.log_le_log hvp h
    have H := mul_nonpos_of_nonneg_of_nonpos hprod
      (mul_nonpos_of_nonneg_of_nonpos he
        (sub_nonpos.mpr hl))
    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [hcross,hupp,hmax,H]

  · have hl := Real.log_le_log hv₀p h
    have H := mul_nonneg hprod
      (mul_nonneg he (sub_nonneg.mpr hl))
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [hcross,hlow,hmax,H]

theorem tempoA16_central_lambda_move {e e₀ v v₀ : ℝ}
    (he : 0 ≤ e) (he₁ : e ≤ 1)
    (hv : v ∈ Icc (1/2) (3/2))
    (hv₀ : v₀ ∈ Icc (1/2) (3/2))
    (hsol : 1/v = 1+e*(Real.log v+1-tempoSaddleC))
    (hsol₀ : 1/v₀ = 1+e₀*(Real.log v₀+1-tempoSaddleC)) :
    |(1+e*v)-(1+e₀*v₀)| ≤
      (2+4*tempoA16L)*|e-e₀| := by

  have hm := tempoA16_central_move he hv hv₀ hsol hsol₀
  have hv₀n : 0 ≤ v₀ := by linarith [hv₀.1]

  calc
    _ = |e*(v-v₀)+(e-e₀)*v₀| := by
      congr 1 <;> ring
    _ ≤ |e*(v-v₀)|+|(e-e₀)*v₀| :=
      abs_add_le _ _
    _ ≤ 4*tempoA16L*|e-e₀|+|e-e₀| * 2 := by
      rw [abs_mul,abs_mul,abs_of_nonneg he,
        abs_of_nonneg hv₀n]
      exact add_le_add
        ((mul_le_mul_of_nonneg_right he₁
          (abs_nonneg _)).trans
            (by simpa only [one_mul] using hm))
        (mul_le_mul_of_nonneg_left
          (hv₀.2.trans (by norm_num)) (abs_nonneg _))
    _ = _ := by ring

/-- Literal scalar family from I, in a signed box:
a can be negative. -/
structure TempoA16Saddle (e lam : ℝ) where
  R : ℝ
  u : ℝ
  h : ℝ
  a : ℝ
  b : ℝ
  R_box : R ∈ Icc (3/2) 3
  u_lower : 1/2 ≤ u
  h_pos : 0 < h
  b_pos : 0 < b
  h_eq : h = lam*R/(2+e*R)
  u_eq : u = R-h
  a_eq : a = u-h
  b_eq : b^2 = 4*u*h
  solve : 2/R = 1+e*(Real.log u+1-tempoSaddleC)

private theorem TempoA16Saddle.R_pos {e lam : ℝ}
    (S : TempoA16Saddle e lam) :
    0 < S.R := by
  linarith [S.R_box.1]

private theorem TempoA16Saddle.u_pos {e lam : ℝ}
    (S : TempoA16Saddle e lam) :
    0 < S.u := by
  linarith [S.u_lower]

private theorem TempoA16Saddle.a_index {e lam : ℝ}
    (S : TempoA16Saddle e lam) :
    S.a = 2*S.u-S.R := by
  linarith only [S.a_eq,S.u_eq]

private theorem TempoA16Saddle.index {e lam : ℝ}
    (S : TempoA16Saddle e lam) (he : 0 ≤ e) :
    lam = saddleIndex e S.R S.u := by

  have hden : 0 < 2+e*S.R := by
    linarith only [mul_nonneg he S.R_pos.le]

  have H := (eq_div_iff hden.ne').1 S.h_eq

  apply saddleIndex_eq_of_physical (h:=S.h)
    S.R_pos (by linarith only [S.u_eq])

  apply (mul_right_cancel₀ S.R_pos.ne')

  calc
    lam*S.R = S.h*(2+e*S.R) := H.symm
    _ = (S.h*(2/S.R+e))*S.R := by
      field_simp [S.R_pos.ne'] <;> ring

/-- Existence comes from I's exact scalar root, not from continuity
of the as-yet unconstructed signed RH contour. -/
theorem tempoA16_exists_saddle {e lam : ℝ} (he : 0 ≤ e)
    (hs : e*tempoA16L ≤ 1/4)
    (hl : 0 < lam) (hl' : lam ≤ 4/3) :
    Nonempty (TempoA16Saddle e lam) := by

  obtain ⟨R,hR,hh,hu,hb,hH,hU,hA,hB,hsolve⟩ :=
    exists_scalar_saddle (C:=tempoSaddleC) hl hl' he

  let f := scalarResidual tempoSaddleC lam e

  have hz : f R = 0 := sub_eq_zero.mpr hsolve

  have hleft : 0 < f (3/2) := by
    obtain ⟨h₁,h₂⟩ := scalarU_bounds hl hl' he
      (by norm_num : (0:ℝ)<3/2)

    have H := (abs_le.mp (tempoA16_penalty he hs
      (show 1/2 ≤ scalarU lam e (3/2) by
        linarith only [h₁])
      (h₂.trans (by norm_num)))).2

    change 0 < 2/(3/2)-
      (1+e*(Real.log (scalarU lam e (3/2))+1-tempoSaddleC))

    rw [show (2:ℝ)/(3/2)=4/3 by norm_num]
    linarith only [H]

  have hright : f 3 < 0 := by
    obtain ⟨h₁,h₂⟩ := scalarU_bounds hl hl' he
      (by norm_num : (0:ℝ)<3)

    have H := (abs_le.mp (tempoA16_penalty he hs
      (show 1/2 ≤ scalarU lam e 3 by
        linarith only [h₁]) h₂)).1

    change 2/3-
      (1+e*(Real.log (scalarU lam e 3)+1-tempoSaddleC)) < 0

    linarith only [H]

  have hanti : StrictAntiOn f (Ioi 0) :=
    scalarResidual_strictAntiOn hl hl' he

  have hlo : (3/2:ℝ) ≤ R := by
    by_contra! hbad
    have H := hanti (show R ∈ Ioi 0 from hR)
      (show (3/2:ℝ) ∈ Ioi 0 by norm_num) hbad
    rw [hz] at H
    exact (not_lt_of_ge hleft.le) H

  have hhi : R ≤ 3 := by
    by_contra! hbad
    have H := hanti (show (3:ℝ) ∈ Ioi 0 by norm_num)
      (show R ∈ Ioi 0 from hR) hbad
    rw [hz] at H
    exact (not_lt_of_ge hright.le) H

  have huL := (scalarU_bounds hl hl' he hR).1

  exact ⟨⟨R,
    scalarU lam e R,
    scalarH lam e R,
    scalarA lam e R,
    scalarB lam e R,
    ⟨hlo,hhi⟩,
    by linarith only [huL,hlo],
    hh,hb,hH,hU,hA,hB,hsolve⟩⟩

/-- Compare with a=0 at the SAME epsilon,
whichever rank is smaller. -/
theorem tempoA16_saddle_central_bound {e lam v : ℝ}
    (he : 0 < e) (S : TempoA16Saddle e lam)
    (hv : v ∈ Icc (1/2) (3/2))
    (hsol : 1/v = 1+e*(Real.log v+1-tempoSaddleC)) :
    |S.a| ≤ 9*|lam-(1+e*v)| := by

  have hvp : 0 < v := by linarith [hv.1]
  have hR : 0 < 2*v := by positivity
  have hRhi : 2*v ≤ 3 := by linarith [hv.2]

  have hsolve : 2/(2*v) =
      1+e*(Real.log v+1-tempoSaddleC) := by
    rw [← hsol]
    field_simp [hvp.ne'] <;> ring

  have hidx : 1+e*v = saddleIndex e (2*v) v := by
    unfold saddleIndex
    field_simp [hvp.ne'] <;> ring

  have ha : (0:ℝ) = 2*v-2*v := by ring

  rcases le_total lam (1+e*v) with h | h

  · obtain ⟨hn,hb⟩ := saddle_a_shift_bound
      he S.R_pos hR S.R_box.2 hRhi
      S.u_pos hv.1 h S.solve hsolve
      (S.index he.le) hidx S.a_index ha

    rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rw [sub_zero] at hn hb
    rw [abs_of_nonneg hn]
    linarith only [hb]

  · obtain ⟨hn,hb⟩ := saddle_a_shift_bound
      he hR S.R_pos hRhi S.R_box.2
      hvp S.u_lower h hsolve S.solve
      hidx (S.index he.le) ha S.a_index

    have hn' : S.a ≤ 0 := by linarith only [hn]

    rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonpos hn']

    linarith only [hb]

private theorem tempoA16_rank_near
    {q p j : ℕ} {lam : ℝ}
    (hq : 0 < q) (hlam : 0 ≤ lam) (hj : j ≤ 4)
    (hp : p = ⌊(q:ℝ)*lam⌋₊+j) :
    |(p:ℝ)/(q:ℝ)-lam| ≤ 4/(q:ℝ) := by

  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq

  have hfloor :=
    Nat.floor_le (mul_nonneg hqR.le hlam)

  have hceil := Nat.lt_floor_add_one ((q:ℝ)*lam)

  have hpR : (p:ℝ) =
      ((⌊(q:ℝ)*lam⌋₊:ℕ):ℝ)+(j:ℝ) := by
    exact_mod_cast hp

  have hjR : (j:ℝ) ≤ 4 := by exact_mod_cast hj
  have hj0 : 0 ≤ (j:ℝ) := Nat.cast_nonneg j

  have hdiff : |(p:ℝ)-(q:ℝ)*lam| ≤ 4 :=
    abs_le.mpr
      ⟨by linarith only [hceil,hpR,hj0],
        by linarith only [hfloor,hpR,hjR]⟩

  calc
    _ = |((p:ℝ)-(q:ℝ)*lam)/(q:ℝ)| := by
      congr 1 <;> field_simp [hqR.ne'] <;> ring
    _ = |(p:ℝ)-(q:ℝ)*lam|/(q:ℝ) := by
      rw [abs_div,abs_of_pos hqR]
    _ ≤ _ :=
      div_le_div_of_nonneg_right hdiff hqR.le

/-- The same central u used in A14's candidate rank. -/
def tempoA16U (W : ℕ → ℝ) (q : ℕ) : ℝ :=
  tempoA16CentralU (1/W q)

def tempoA16Band (M : ℝ) : ℝ :=
  72*(1+(2+4*tempoA16L)*(M+1))

/-- The central u is genuinely near one,
by the scalar equation. -/
theorem tempoA16_central_near_one {e : ℝ} (he : 0 ≤ e)
    (hs : e*tempoA16L ≤ 1/4) :
    |tempoA16CentralU e-1| ≤ 2*tempoA16L*e := by

  let v := tempoA16CentralU e
  obtain ⟨hv,hsol⟩ := tempoA16_central_spec he hs

  have hvp : 0 < v := by linarith [hv.1]
  have h := (div_eq_iff hvp.ne').1 hsol

  have heq : 1-v =
      v*(e*(Real.log v+1-tempoSaddleC)) := by
    linarith only [h]

  change |v-1| ≤ _

  rw [abs_sub_comm v 1,heq,abs_mul,abs_mul,
    abs_of_pos hvp,abs_of_nonneg he]

  have H := mul_le_mul_of_nonneg_left
    (tempoA16_log_bound hv.1
      (hv.2.trans (by norm_num))) he

  calc
    _ ≤ (2:ℝ)*(e*tempoA16L) := mul_le_mul
      (hv.2.trans (by norm_num)) H
      (by positivity) (by norm_num)
    _ = _ := by ring

/-- W may be A14's totalized W.
Only its eventual physical identity matters. -/
theorem tempoA16_u_tendsto (t₀ : ℝ) (W : ℕ → ℝ)
    (hW : ∀ᶠ q : ℕ in atTop, ∀ hq : 0 < q,
      W q = tempoPhysicalW q hq t₀) :
    Tendsto (tempoA16U W) atTop (𝓝 1) := by

  apply Metric.tendsto_nhds.2
  intro η hη

  have hL := tempoA16_L_pos

  let δ : ℝ :=
    min (1/(4*tempoA16L)) (η/(2*tempoA16L))

  have hδ : 0 < δ :=
    lt_min (by positivity) (by positivity)

  filter_upwards [
    hW,eventually_gt_atTop (0:ℕ),
    eventually_tempo_physicalEps_small t₀ hδ]
    with q H hq Hs

  let e := tempoPhysicalEps q hq t₀

  have he : 0 < e :=
    tempo_physicalEps_pos q hq t₀

  have hs : e < δ := Hs hq

  have hsmall : e*tempoA16L ≤ 1/4 := by
    have H := (lt_div_iff₀
      (show 0 < 4*tempoA16L by positivity)).1
      (hs.trans_le (min_le_left _ _))
    linarith only [H]

  have hnear :=
    tempoA16_central_near_one he.le hsmall

  have hη' := (lt_div_iff₀
    (show 0 < 2*tempoA16L by positivity)).1
    (hs.trans_le (min_le_right _ _))

  rw [Real.dist_eq,tempoA16U,H hq]

  change |tempoA16CentralU e-1| < η

  exact hnear.trans_lt (by linarith only [hη'])

/-- One eventual threshold for all five candidates, all points of their
windows and both ranks. A15 supplies the physical time and common line;
B6 supplies the adjacent band, not an assumed sign of a. -/
theorem eventually_tempoA16_fiveRank_geometry
    (t₀ M c κ : ℝ)
    (ht₀ : 0 < t₀) (hM : 0 ≤ M)
    (hc : 128 ≤ c) (hκ : 0 < κ)
    (W : ℕ → ℝ)
    (hW : ∀ᶠ q : ℕ in atTop, ∀ hq : 0 < q,
      W q = tempoPhysicalW q hq t₀) :
    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (j : Fin 5) (ec e : ℝ),
      let e₀ := tempoPhysicalEps q hq t₀
      |ec-e₀| ≤ M*e₀^3 →
      e ∈ Icc (ec-10/(q:ℝ)) (ec+10/(q:ℝ)) →
      let p := tempoCandidateRank W (tempoA16U W) q j.val
      let t := tempoPhysicalTime q e
      let d := 4*(q:ℝ)*e
      let x₀ := c/d

      2 ≤ p ∧ 0 < e ∧ e ≤ 1 ∧ 0 < t ∧
      |e/e₀-1| ≤ (M+1)*e₀^2 ∧
      tempoCommonEps q hq t = e ∧
      tempoCommonD q hq t = d ∧
      0 < d ∧ 0 < x₀ ∧
      tempoCommonD q hq t*x₀ = c ∧
      128 ≤ tempoCommonD q hq t*x₀ ∧
      x₀ ≤ κ*e^3 ∧
      9 ≤ (q:ℝ)*e^3 ∧

      ∃ (S : TempoA16Saddle e ((p:ℝ)/(q:ℝ)))
        (T : TempoA16Saddle e (((p-1:ℕ):ℝ)/(q:ℝ))),
        |S.a| ≤ tempoA16Band M*e^3 ∧
        0 ≤ T.a-S.a ∧
        T.a-S.a ≤ 9/(q:ℝ) ∧
        |S.a| ≤ (tempoA16Band M+1)*e^3 ∧
        |T.a| ≤ (tempoA16Band M+1)*e^3 := by

  have hL := tempoA16_L_pos

  let δ : ℝ :=
    min (1/12) (1/(8*tempoA16L))

  have hδ : 0 < δ :=
    lt_min (by norm_num) (by positivity)

  filter_upwards [
    hW,eventually_ge_atTop (2:ℕ),
    eventually_tempo_physicalEps_small t₀ hδ,
    eventually_tempo_mesh_le_cubic t₀,
    eventually_tempo_tuning_parameter_guards
      t₀ M c κ 1 ht₀ hM hc hκ zero_lt_one,
    eventually_mellin_cubic_buffer 9 (by norm_num)]
    with q Hw hq₂ Hsmall Hmesh Hphys Hcubic

  intro hq j ec e e₀ hcenter hwin p t d x₀

  have hqR : 0 < (q:ℝ) := by exact_mod_cast hq

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  have he₀δ : e₀ < δ := Hsmall hq

  have he₀s : e₀ ≤ 1/12 :=
    he₀δ.le.trans (min_le_left _ _)

  have he₀L : e₀*tempoA16L ≤ 1/8 := by
    have H := (lt_div_iff₀
      (show 0 < 8*tempoA16L by positivity)).1
      (he₀δ.trans_le (min_le_right _ _))
    linarith only [H]

  obtain ⟨he,ht,_,hrel,_,hrlo,hrhi,hE,hD,
    hd,hx,hline,hguard,hroom⟩ :=
    Hphys hq ec e hcenter hwin

  have heLo : e₀ ≤ 2*e := by
    have H := (le_div_iff₀ he₀).1 hrlo
    linarith only [H]

  have heHi : e ≤ 2*e₀ := by
    have H := (div_le_iff₀ he₀).1 hrhi
    linarith only [H,he₀]

  have he₁ : e ≤ 1 := by
    linarith only [heHi,he₀s]

  have heL : e*tempoA16L ≤ 1/4 := by
    have H := mul_le_mul_of_nonneg_right heHi hL.le
    nlinarith only [H,he₀L]

  -- Central scalar solutions at e₀ and e.

  let v₀ := tempoA16CentralU e₀
  let v := tempoA16CentralU e

  have hv₀spec := tempoA16_central_spec he₀.le
    (he₀L.trans (by norm_num))

  have hvspec :=
    tempoA16_central_spec he.le heL

  have hv₀ : v₀ ∈ Icc (1/2) (3/2) :=
    hv₀spec.1

  have hv : v ∈ Icc (1/2) (3/2) :=
    hvspec.1

  have hv₀p : 0 < v₀ := by linarith [hv₀.1]

  have hv₀eq : tempoA16U W q = v₀ := by
    unfold tempoA16U
    rw [Hw hq] <;> rfl

  let lam₀ := 1+e₀*v₀

  have hlam₀ : 1 ≤ lam₀ := by
    dsimp only [lam₀]
    linarith only [mul_nonneg he₀.le hv₀p.le]

  -- Exact A5 central rank scale.

  have hWq : 0 < W q := by
    rw [Hw hq]
    exact tempo_physicalW_pos q hq t₀

  have he₀eq : e₀ = 1/W q := by
    rw [Hw hq] <;> rfl

  have hsol₀ : 2/(2*v₀) =
      1+e₀*(Real.log v₀+1-tempoSaddleC) := by
    calc
      2/(2*v₀) = 1/v₀ := by field_simp [hv₀p.ne']
      _ = _ := hv₀spec.2

  have hh₀ : v₀ =
      lam₀*(2*v₀)/(2+e₀*(2*v₀)) := by
    apply (eq_div_iff
      (show 0 < 2+e₀*(2*v₀) by positivity).ne').2
    dsimp only [lam₀]
    ring

  obtain ⟨_,hLam⟩ := tempo_central_scale
    hWq (show 0 < 2*v₀ by positivity)
    he₀eq (show v₀=2*v₀-v₀ by ring)
    rfl hh₀ hsol₀

  have hp : p = ⌊(q:ℝ)*lam₀⌋₊+j.val := by
    change ⌊(q:ℝ)*
      (1+1/tempoScaleDenom W (tempoA16U W) q)⌋₊+
        j.val = _
    unfold tempoScaleDenom
    rw [hv₀eq,← hLam]

  have hj : j.val ≤ 4 := by
    have := j.isLt
    omega

  have hpq : q ≤ p := by
    have H : q ≤ ⌊(q:ℝ)*lam₀⌋₊ :=
      (Nat.le_floor_iff' hq.ne').2 (by
        nlinarith only [
          mul_le_mul_of_nonneg_left hlam₀ hqR.le])
    omega

  have hp₂ : 2 ≤ p := hq₂.trans hpq

  have hnear := tempoA16_rank_near
    (lam:=lam₀) (p:=p) hq
    (by linarith only [hlam₀]) hj hp

  have hmesh : 4/(q:ℝ) ≤ e₀^3 :=
    (div_le_div_of_nonneg_right
      (by norm_num : (4:ℝ)≤10) hqR.le).trans
        (Hmesh hq)

  have hpow := pow_le_pow_left₀ he₀.le he₀s 3

  have hLamup : lam₀ ≤ 1+1/8 := by
    have H := mul_le_mul he₀s hv₀.2
      hv₀p.le (by norm_num : (0:ℝ)≤1/12)
    dsimp only [lam₀]
    linarith only [H]

  -- Both ranks are in the scalar existence domain.

  have hlp : 0 < (p:ℝ)/(q:ℝ) := by
    exact div_pos
      (by exact_mod_cast (show 0<p by omega)) hqR

  have hlp' : (p:ℝ)/(q:ℝ) ≤ 4/3 := by
    have H := (abs_le.mp hnear).2
    linarith only [H,hmesh,hpow,hLamup]

  have hprev : 0 < (((p-1:ℕ):ℝ)/(q:ℝ)) :=
    div_pos
      (by exact_mod_cast (show 0<p-1 by omega)) hqR

  have hord : ((p-1:ℕ):ℝ)/(q:ℝ) ≤
      (p:ℝ)/(q:ℝ) :=
    div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.sub_le p 1) hqR.le

  obtain ⟨S⟩ :=
    tempoA16_exists_saddle he.le heL hlp hlp'

  obtain ⟨T⟩ :=
    tempoA16_exists_saddle he.le heL hprev
      (hord.trans hlp')

  -- Convert A15's relative bound into a cubic displacement.

  have hclose : |e-e₀| ≤ (M+1)*e₀^3 := by
    have H := hrel
    rw [show e/e₀-1=(e-e₀)/e₀ by
          rw [sub_div,div_self he₀.ne'],
      abs_div,abs_of_pos he₀] at H
    calc
      _ ≤ (M+1)*e₀^2*e₀ :=
        (div_le_iff₀ he₀).1 H
      _ = _ := by ring

  have hmove := tempoA16_central_lambda_move
    he.le he₁ hv hv₀ hvspec.2 hv₀spec.2

  have hLamnear : |(p:ℝ)/(q:ℝ)-(1+e*v)| ≤
      (1+(2+4*tempoA16L)*(M+1))*e₀^3 := by

    have hC : 0 ≤ 2+4*tempoA16L := by positivity

    calc
      _ = |((p:ℝ)/(q:ℝ)-lam₀)+
            (lam₀-(1+e*v))| := by
        congr 1 <;> ring

      _ ≤ |(p:ℝ)/(q:ℝ)-lam₀|+
            |lam₀-(1+e*v)| :=
        abs_add_le _ _

      _ ≤ e₀^3+
            (2+4*tempoA16L)*((M+1)*e₀^3) := by
        rw [abs_sub_comm lam₀ (1+e*v)]
        exact add_le_add (hnear.trans hmesh)
          (hmove.trans
            (mul_le_mul_of_nonneg_left hclose hC))

      _ = _ := by ring

  -- Derive the cubic band at p, not assume it.

  have hband : |S.a| ≤ tempoA16Band M*e^3 := by

    have H :=
      tempoA16_saddle_central_bound he S hv hvspec.2

    have hC : 0 ≤ 1+(2+4*tempoA16L)*(M+1) := by
      positivity

    calc
      _ ≤ 9*((1+(2+4*tempoA16L)*(M+1))*e₀^3) :=
        H.trans
          (mul_le_mul_of_nonneg_left hLamnear (by norm_num))

      _ ≤ 9*((1+(2+4*tempoA16L)*(M+1))*(2*e)^3) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ he₀.le heLo 3) hC)
          (by norm_num)

      _ = _ := by
        unfold tempoA16Band
        ring

  -- The cubic Mellin buffer applies at actual positive t.

  have hX : 0 < Real.pi*Real.exp (4*t) :=
    mul_pos Real.pi_pos (Real.exp_pos _)

  have hπ : Real.pi ≤ Real.pi*Real.exp (4*t) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.one_le_exp
        (show 0 ≤ 4*t by linarith only [ht]))
      Real.pi_pos.le

  have hbuf : 9 ≤ (q:ℝ)*e^3 := by
    have H := Hcubic hq hX hπ
    change 9 ≤ (q:ℝ)*(tempoCommonEps q hq t)^3 at H
    have heq : tempoCommonEps q hq t = e := by simpa only [t] using hE
    rwa [heq] at H

  -- B6: compare p-1 and p at the same actual epsilon.

  have hshift := saddle_a_shift_bound
    he T.R_pos S.R_pos T.R_box.2 S.R_box.2
    T.u_pos S.u_lower hord
    T.solve S.solve
    (T.index he.le) (S.index he.le)
    T.a_index S.a_index

  have hboth := adjacent_rank_cubic_band
    (p:=p) (q:=q) hp₂ hq he hbuf hshift hband

  have hstep := adjacent_rank_lambda_difference
    (p:=p) (q:=q) (by omega)

  have hshift' : T.a-S.a ≤ 9/(q:ℝ) := by
    calc
      _ ≤ 9*((p:ℝ)/(q:ℝ)-
          ((p-1:ℕ):ℝ)/(q:ℝ)) := hshift.2
      _ = _ := by rw [hstep]; ring

  exact ⟨hp₂,he,he₁,ht,hrel,hE,hD,hd,hx,
    hline,hguard,hroom,hbuf,
    S,T,hband,hshift.1,hshift',hboth.1,hboth.2⟩

end
end Nuttall.DeficitII

#print axioms Nuttall.DeficitII.tempoA16_central_exists
#print axioms Nuttall.DeficitII.tempoA16_central_lambda_move
#print axioms Nuttall.DeficitII.tempoA16_exists_saddle
#print axioms Nuttall.DeficitII.tempoA16_u_tendsto
#print axioms Nuttall.DeficitII.eventually_tempoA16_fiveRank_geometry
