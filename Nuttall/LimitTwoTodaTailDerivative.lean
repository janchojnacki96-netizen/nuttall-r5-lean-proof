import Nuttall.LimitTwoGammaCurvature
import Nuttall.LimitTwoTailEnvelope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace Nuttall.LimitTwo

private theorem positivePow_hasDerivAt (n : ℕ) (hn : 1 < n) (x : ℝ) :
    HasDerivAt (fun z : ℝ => (max 0 z)^n) ((n:ℝ)*(max 0 x)^(n-1)) x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · have H : (fun _ : ℝ => (0:ℝ)) =ᶠ[nhds x] fun z => (max 0 z)^n := by
      filter_upwards [gt_mem_nhds h] with z hz
      simp [max_eq_left hz.le, Nat.ne_of_gt (by omega : 0 < n)]
    rw [max_eq_left h.le, zero_pow (by omega : n-1 ≠ 0), mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq H.symm
  · have h0 : n ≠ 0 := by omega
    have h1 : n-1 ≠ 0 := by omega
    simp only [max_self, zero_pow h1, mul_zero]
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0:ℝ))]
    apply HasDerivWithinAt.union
    · refine (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr ?_ ?_
      · intro z hz
        simp [max_eq_left (show z ≤ 0 from hz), h0]
      · simp [h0]
    · have J := (hasDerivAt_id (0:ℝ)).pow n
      simp [h1] at J
      refine J.hasDerivWithinAt.congr ?_ ?_
      · intro z hz
        simp [max_eq_right (show 0 ≤ z from hz)]
      · simp
  · have H : (fun z : ℝ => z^n) =ᶠ[nhds x] fun z => (max 0 z)^n := by
      filter_upwards [lt_mem_nhds h] with z hz
      rw [max_eq_right hz.le]
    simpa [max_eq_right h.le] using (((hasDerivAt_id x).pow n).congr_of_eventuallyEq H.symm)

noncomputable def todaTailPower (n : ℕ) (s t : ℝ) : ℝ := (max 0 (s-t))^n

theorem todaTailPower_hasDerivAt (n : ℕ) (hn : 1 < n) (s t : ℝ) :
    HasDerivAt (todaTailPower n s) (-(n:ℝ)*todaTailPower (n-1) s t) t := by
  convert (positivePow_hasDerivAt n hn (s-t)).comp t ((hasDerivAt_id t).const_sub s) using 1
  all_goals first | rfl | simp [todaTailPower]

/-- One coordinate of the fixed-domain form of the §8 gamma integrand. -/
noncomputable def todaTailFactor (n : ℕ) (Y s t : ℝ) : ℝ :=
  todaTailPower n s t * (Y-s+t)

noncomputable def todaTailFactorD (n : ℕ) (Y s t : ℝ) : ℝ :=
  -(n:ℝ)*todaTailPower (n-1) s t * (Y-s+t) + todaTailPower n s t

noncomputable def todaTailFactorDD (n : ℕ) (Y s t : ℝ) : ℝ :=
  (n:ℝ)*((n-1 : ℕ):ℝ)*todaTailPower (n-2) s t * (Y-s+t) -
    2*(n:ℝ)*todaTailPower (n-1) s t

theorem todaTailFactor_hasDerivAt (n : ℕ) (hn : 2 < n) (Y s t : ℝ) :
    HasDerivAt (todaTailFactor n Y s) (todaTailFactorD n Y s t) t := by
  have H := (todaTailPower_hasDerivAt n (by omega) s t).mul ((hasDerivAt_id t).const_add (Y-s))
  convert H using 1
  · rfl
  · simp only [todaTailFactorD, id_eq, mul_one]

theorem todaTailFactorD_hasDerivAt (n : ℕ) (hn : 2 < n) (Y s t : ℝ) :
    HasDerivAt (todaTailFactorD n Y s) (todaTailFactorDD n Y s t) t := by
  have H := (((todaTailPower_hasDerivAt (n-1) (by omega) s t).const_mul (-(n:ℝ))).mul
    ((hasDerivAt_id t).const_add (Y-s))).add (todaTailPower_hasDerivAt n (by omega) s t)
  convert H using 1
  · rfl
  · simp only [todaTailFactorDD, id_eq, mul_one]
    rw [show n-1-1 = n-2 by omega]
    ring

/-- A common envelope for the value and the first two derivatives at nonnegative t,
valid also at the moving face s=t, where all three terms vanish. -/
theorem todaTailFactor_bounds (n : ℕ) (hn : 2 < n) {Y s t : ℝ}
    (hY : 0 ≤ Y) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let M := (1+Y)*(1+s)^(n+1)
    |todaTailFactor n Y s t| ≤ M ∧
      |todaTailFactorD n Y s t| ≤ ((n:ℝ)+1)*M ∧
      |todaTailFactorDD n Y s t| ≤ ((n:ℝ)+1)^2*M := by
  dsimp only
  let M := (1+Y)*(1+s)^(n+1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  by_cases h : s ≤ t
  · simp [todaTailFactor, todaTailFactorD, todaTailFactorDD, todaTailPower,
      max_eq_left (sub_nonpos.mpr h), zero_pow (by omega : n ≠ 0),
      zero_pow (by omega : n-1 ≠ 0), zero_pow (by omega : n-2 ≠ 0)]
    exact ⟨hM, by positivity, by positivity⟩
  have hm : 0 ≤ max 0 (s-t) := le_max_left _ _
  have hms : max 0 (s-t) ≤ 1+s := max_le (by positivity) (by linarith)
  have hp (k : ℕ) (hk : k ≤ n) : todaTailPower k s t ≤ (1+s)^n :=
    (pow_le_pow_left₀ hm hms _).trans (pow_le_pow_right₀ (by linarith) hk)
  have hbase : 0 ≤ (1+s)^n := by positivity
  have h1 : 0 ≤ (1+Y)*(1+s) := by positivity
  have habs : |Y-s+t| ≤ (1+Y)*(1+s) := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hY hs]
  have hmul (k : ℕ) (hk : k ≤ n) :
      |todaTailPower k s t * (Y-s+t)| ≤ M := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ todaTailPower k s t from pow_nonneg hm _)]
    calc
      _ ≤ (1+s)^n * ((1+Y)*(1+s)) :=
        mul_le_mul (hp k hk) habs (abs_nonneg _) hbase
      _ = M := by unfold M; rw [pow_succ]; ring
  have hpow (k : ℕ) (hk : k ≤ n) : |todaTailPower k s t| ≤ M := by
    rw [abs_of_nonneg (show 0 ≤ todaTailPower k s t from pow_nonneg hm _)]
    apply (hp k hk).trans
    change (1+s)^n ≤ (1+Y)*(1+s)^(n+1)
    rw [pow_succ]
    nlinarith only [mul_nonneg hY (mul_nonneg hbase (show 0 ≤ 1+s by positivity)), mul_nonneg hbase hs]
  refine ⟨hmul n le_rfl, ?_, ?_⟩
  · unfold todaTailFactorD
    apply (abs_add_le ..).trans
    rw [mul_assoc, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
    have H := mul_le_mul_of_nonneg_left (hmul (n-1) (by omega)) (Nat.cast_nonneg n)
    change _ ≤ ((n:ℝ)+1)*M
    nlinarith only [H, hpow n le_rfl]
  · unfold todaTailFactorDD
    apply (abs_sub ..).trans
    rw [mul_assoc ((n:ℝ)*((n-1:ℕ):ℝ)), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*((n-1:ℕ):ℝ))]
    rw [abs_mul (2*(n:ℝ)), abs_of_nonneg (by positivity : 0 ≤ 2*(n:ℝ))]
    change _ ≤ ((n:ℝ)+1)^2*M
    have H := mul_le_mul_of_nonneg_left (hmul (n-2) (by omega))
      (show 0 ≤ (n:ℝ)*((n-1:ℕ):ℝ) by positivity)
    have J := mul_le_mul_of_nonneg_left (hpow (n-1) (by omega))
      (show 0 ≤ 2*(n:ℝ) by positivity)
    have K : ((n-1 : ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n 1
    have E := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left K (Nat.cast_nonneg n)) hM
    nlinarith only [H,J,E,hM]

private theorem abs_mul_le_mul_of_abs_le {a b A B : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) : |a*b| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- For a fixed finite set of nodes, the common bounds propagate to the
entire t-dependent product. The p² count includes both the one-index
and the ordered two-index contributions to the second derivative. -/
theorem todaTailProduct_derivatives {ι : Type*} (I : Finset ι) (n : ℕ) (hn : 2 < n)
    (Y : ℝ) (s : ι → ℝ) (hY : 0 ≤ Y) (hs : ∀ i, 0 ≤ s i) :
    let F := fun t => ∏ i ∈ I, todaTailFactor n Y (s i) t
    let M := ∏ i ∈ I, ((1+Y)*(1+s i)^(n+1))
    let P := (I.card:ℝ)*((n:ℝ)+1)
    ∃ d dd : ℝ → ℝ, (∀ t, HasDerivAt F (d t) t ∧ HasDerivAt d (dd t) t) ∧
      (∀ t ≥ 0, |F t| ≤ M ∧ |d t| ≤ P*M ∧ |dd t| ≤ P^2*M) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul,
        zero_pow (by decide : (2:ℕ) ≠ 0), mul_one]
      exact ⟨fun _ => 0, fun _ => 0, fun t => ⟨hasDerivAt_const t 1, hasDerivAt_const t 0⟩,
        fun _ _ => by norm_num⟩
  | @insert j I hj ih =>
      dsimp only at ih ⊢
      obtain ⟨d, dd, H, J⟩ := ih
      let F := fun t => ∏ i ∈ I, todaTailFactor n Y (s i) t
      let M := ∏ i ∈ I, ((1+Y)*(1+s i)^(n+1))
      let P := (I.card:ℝ)*((n:ℝ)+1)
      let f := todaTailFactor n Y (s j)
      let f1 := todaTailFactorD n Y (s j)
      let f2 := todaTailFactorDD n Y (s j)
      let A := (1+Y)*(1+s j)^(n+1)
      let L := (n:ℝ)+1
      have hei : ((insert j I).card:ℝ)*((n:ℝ)+1) = P+L := by
        rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
        dsimp [P,L]
        ring
      simp only [Finset.prod_insert hj, hei]
      change ∃ d' dd' : ℝ → ℝ,
        (∀ t, HasDerivAt (fun x => f x * F x) (d' t) t ∧ HasDerivAt d' (dd' t) t) ∧
        ∀ t ≥ 0, |f t * F t| ≤ A*M ∧ |d' t| ≤ (P+L)*(A*M) ∧ |dd' t| ≤ (P+L)^2*(A*M)
      refine ⟨fun t => f1 t * F t + f t*d t,
        fun t => (f2 t*F t + f1 t*d t)+(f1 t*d t+f t*dd t), ?_, ?_⟩
      · intro t
        have hf := todaTailFactor_hasDerivAt n hn Y (s j) t
        have hg := todaTailFactorD_hasDerivAt n hn Y (s j) t
        exact ⟨hf.mul (H t).1, (hg.mul (H t).1).add (hf.mul (H t).2)⟩
      · intro t ht
        obtain ⟨F0,F1,F2⟩ := J t ht
        change |F t| ≤ M at F0
        change |d t| ≤ P*M at F1
        change |dd t| ≤ P^2*M at F2
        obtain ⟨f0, f_1, f_2⟩ := todaTailFactor_bounds n hn hY (hs j) ht
        change |f t| ≤ A at f0
        change |f1 t| ≤ L*A at f_1
        change |f2 t| ≤ L^2*A at f_2
        have h01 := abs_mul_le_mul_of_abs_le f_1 F0
        have h02 := abs_mul_le_mul_of_abs_le f0 F1
        have h20 := abs_mul_le_mul_of_abs_le f_2 F0
        have h11 := abs_mul_le_mul_of_abs_le f_1 F1
        have h02' := abs_mul_le_mul_of_abs_le f0 F2
        refine ⟨abs_mul_le_mul_of_abs_le f0 F0, ?_, ?_⟩
        · exact (abs_add_le ..).trans (by nlinarith only [h01,h02])
        · have U := abs_add_le (f2 t*F t) (f1 t*d t)
          have V := abs_add_le (f1 t*d t) (f t*dd t)
          exact (abs_add_le ..).trans (by nlinarith only [U,V,h20,h11,h02'])

/-- The superexponential one-coordinate weight resulting after taking
absolute values in all the first two derivative formulas. -/
noncomputable def todaTailEnvelope (D X u : ℝ) : ℝ :=
  Real.exp (D*u-X*Real.exp (4*u))

private theorem todaTailEnvelope_affine_majorant {D X u : ℝ}
    (hD : 0 ≤ D) (hX : 1 ≤ X) :
    todaTailEnvelope D X u ≤
      Real.exp (D*Real.log (1+D)/4-X/2) * Real.exp (-(2*X)*u) := by
  let R := Real.log (1+D)/4
  have heR : Real.exp (4*R) = 1+D := by
    rw [show 4*R = Real.log (1+D) by dsimp [R]; ring, Real.exp_log (by positivity)]
  have Hb : D*u ≤ D*R+(X/2)*Real.exp (4*u) := by
    by_cases h : u ≤ R
    · linarith [mul_le_mul_of_nonneg_left h hD,
        mul_nonneg (show 0 ≤ X/2 by linarith) (Real.exp_pos (4*u)).le]
    have hUR : 0 ≤ u-R := sub_nonneg.mpr (le_of_not_ge h)
    have G : (1+D)*(1+4*(u-R)) ≤ Real.exp (4*u) := by
      calc
        _ ≤ (1+D)*Real.exp (4*(u-R)) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (4*(u-R))]) (by positivity)
        _ = _ := by rw [← heR, ← Real.exp_add]; congr 1; ring
    have H := mul_le_mul_of_nonneg_left G (show 0 ≤ X/2 by linarith)
    have HD : D ≤ (X/2)*(1+D)*4 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hX) hD, hD, hX]
    have HD' := mul_le_mul_of_nonneg_right HD hUR
    nlinarith only [H, HD', show 0 ≤ X/2*(1+D) by positivity]
  have He := Real.add_one_le_exp (4*u)
  have H := mul_le_mul_of_nonneg_left He (show 0 ≤ X/2 by linarith)
  unfold todaTailEnvelope
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [show D*Real.log (1+D)/4 = D*R by dsimp [R]; ring]
  linarith only [Hb,H]

theorem todaTailEnvelope_integrable {D X : ℝ} (hD : 0 ≤ D) (hX : 1 ≤ X) :
    IntegrableOn (todaTailEnvelope D X) (Ioi 0) := by
  have hK : 0 < 2*X := by linarith
  apply ((integrableOn_exp_mul_Ioi (a := -(2*X)) (neg_neg_of_pos hK) 0).const_mul
    (Real.exp (D*Real.log (1+D)/4-X/2))).mono'
  · unfold todaTailEnvelope
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ todaTailEnvelope D X u from Real.exp_nonneg _)]
    exact todaTailEnvelope_affine_majorant hD hX

theorem integral_todaTailEnvelope_le {D X : ℝ} (hD : 0 ≤ D) (hX : 1 ≤ X) :
    (∫ u in Ioi 0, todaTailEnvelope D X u) ≤
      Real.exp (D*Real.log (1+D)/4-X/2)/(2*X) := by
  have hK : 0 < 2*X := by linarith
  have H := (integrableOn_exp_mul_Ioi (a := -(2*X)) (neg_neg_of_pos hK) 0).const_mul
    (Real.exp (D*Real.log (1+D)/4-X/2))
  calc
    _ ≤ ∫ u in Ioi 0, Real.exp (D*Real.log (1+D)/4-X/2) * Real.exp (-(2*X)*u) :=
      setIntegral_mono_on (todaTailEnvelope_integrable hD hX) H measurableSet_Ioi
        (fun _ hu => todaTailEnvelope_affine_majorant hD hX)
    _ = _ := by rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hK)]; simp [div_eq_mul_inv]

theorem integral_todaTailEnvelope_tail_le {B D X : ℝ}
    (hB : 1/4 ≤ B) (hD : 0 ≤ D) (hX : 1 ≤ X) (hstart : 4*D*B ≤ X*Real.exp (4*B)) :
    (∫ u in Ioi B, todaTailEnvelope D X u) ≤
      Real.exp (-(3/4)*(X*Real.exp (4*B)))/(3*(X*Real.exp (4*B))) := by
  have H := (todaTailEnvelope_integrable hD hX).mono_set
    (Ioi_subset_Ioi (show 0 ≤ B by linarith))
  simpa only [one_mul] using integral_superexp_tail_le (todaTailEnvelope D X) hB
    (show 0 < X by linarith) hD (A := 1) zero_le_one hstart H (by simp [todaTailEnvelope])

private theorem todaVandermonde_pair_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |b-a| * |Real.exp (4*b)-Real.exp (4*a)| ≤ Real.exp (5*a)*Real.exp (5*b) := by
  have H : |b-a| ≤ Real.exp (a+b) := by
    rw [abs_le]
    constructor <;> linarith [Real.add_one_le_exp (a+b)]
  have ea : 1 ≤ Real.exp (4*a) := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
  have eb : 1 ≤ Real.exp (4*b) := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
  have J : |Real.exp (4*b)-Real.exp (4*a)| ≤ Real.exp (4*a)*Real.exp (4*b) := by
    rw [abs_le]
    constructor <;> nlinarith only [ea,eb,mul_nonneg (sub_nonneg.mpr ea) (sub_nonneg.mpr eb)]
  calc
    _ ≤ Real.exp (a+b)*(Real.exp (4*a)*Real.exp (4*b)) :=
      mul_le_mul H J (abs_nonneg _) (Real.exp_nonneg _)
    _ = _ := by simp_rw [← Real.exp_add]; congr 1; ring

/-- Extending the ordered-pair product to all pairs costs only a
linear-in-p exponent in each coordinate. -/
theorem todaTail_vandermonde_envelope {p : ℕ} (s : Fin p → ℝ) (hs : ∀ i, 0 ≤ s i) :
    |(Matrix.vandermonde s).det *
      (Matrix.vandermonde (fun i => Real.exp (4*s i))).det| ≤
        ∏ i : Fin p, Real.exp ((10*(p:ℝ))*s i) := by
  simp only [Matrix.det_vandermonde, abs_mul, Finset.abs_prod]
  rw [← Finset.prod_mul_distrib]
  calc
    _ ≤ ∏ i : Fin p, ∏ j : Fin p, Real.exp (5*s i)*Real.exp (5*s j) := by
      apply Finset.prod_le_prod₀ (fun _ _ => mul_nonneg
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _))
      intro i _
      rw [← Finset.prod_mul_distrib]
      apply (Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (fun j _ => todaVandermonde_pair_bound (hs i) (hs j))).trans
      exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _) (fun _ _ => by positivity)
        (fun j _ _ => by rw [← Real.exp_add, ← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [hs i,hs j]))
    _ = _ := by
      simp only [← Real.exp_add, ← Real.exp_sum]
      congr 1
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        Fintype.card_fin, ← Finset.mul_sum]
      ring

/-- A common envelope for the value and two t derivatives of the
shifted determinant density, before multiplication by the Y gamma weight.
The deliberately loose degree D=n+6+10p is enough for the tail estimate. -/
theorem todaTail_density_derivatives {p n : ℕ} (hn : 2 < n) (s : Fin p → ℝ)
    (hs : ∀ i, 0 ≤ s i) {Y : ℝ} (hY : 0 ≤ Y) :
    let W := (Matrix.vandermonde s).det *
      (Matrix.vandermonde (fun i => Real.exp (4*s i))).det *
      ∏ i : Fin p, Real.exp (5*s i-Real.pi*Real.exp (4*s i))
    let F := fun t => W * ∏ i : Fin p, todaTailFactor n Y (s i) t
    let P := (p:ℝ)*((n:ℝ)+1)
    let M := (1+Y)^p * ∏ i : Fin p, todaTailEnvelope ((n:ℝ)+6+10*p) Real.pi (s i)
    ∃ d dd : ℝ → ℝ, (∀ t, HasDerivAt F (d t) t ∧ HasDerivAt d (dd t) t) ∧
      (∀ t ≥ 0, |F t| ≤ M ∧ |d t| ≤ P*M ∧ |dd t| ≤ P^2*M) := by
  dsimp only
  let V := (Matrix.vandermonde s).det *
    (Matrix.vandermonde (fun i => Real.exp (4*s i))).det
  let E := ∏ i : Fin p, Real.exp (5*s i-Real.pi*Real.exp (4*s i))
  let M0 := ∏ i : Fin p, ((1+Y)*(1+s i)^(n+1))
  let M := (1+Y)^p * ∏ i : Fin p, todaTailEnvelope ((n:ℝ)+6+10*p) Real.pi (s i)
  let W := V*E
  have hE : 0 ≤ E := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hM0 : 0 ≤ M0 := Finset.prod_nonneg fun i _ =>
    mul_nonneg (by positivity) (pow_nonneg (by linarith [hs i]) _)
  have H : |W| *M0 ≤ M := by
    rw [show |W| = |V| *E by simp only [W, abs_mul, abs_of_nonneg hE]]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (todaTail_vandermonde_envelope s hs) hE) hM0).trans ?_
    dsimp [E, M0, M]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show ((∏ i : Fin p, Real.exp (10*(p:ℝ)*s i)) *
        ∏ i : Fin p, Real.exp (5*s i-Real.pi*Real.exp (4*s i))) *
        ((1+Y)^p * ∏ i : Fin p, (1+s i)^(n+1)) =
      (1+Y)^p * (((∏ i : Fin p, Real.exp (10*(p:ℝ)*s i)) *
        ∏ i : Fin p, Real.exp (5*s i-Real.pi*Real.exp (4*s i))) *
        ∏ i : Fin p, (1+s i)^(n+1)) by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun i _ =>
      mul_nonneg (by positivity) (pow_nonneg (by linarith [hs i]) _))
    intro i _
    have J : (1+s i)^(n+1) ≤ Real.exp (((n:ℝ)+1)*s i) := by
      rw [show ((n:ℝ)+1) = ((n+1:ℕ):ℝ) by simp, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (show 0 ≤ 1+s i by linarith [hs i])
        (show 1+s i ≤ Real.exp (s i) by linarith [Real.add_one_le_exp (s i)]) _
    apply (mul_le_mul_of_nonneg_left J (by positivity)).trans_eq
    unfold todaTailEnvelope
    simp_rw [← Real.exp_add]
    congr 1
    ring
  obtain ⟨d, dd, A, B⟩ := todaTailProduct_derivatives (Finset.univ : Finset (Fin p)) n hn Y s hY hs
  refine ⟨fun t => W*d t, fun t => W*dd t, fun t => ⟨(A t).1.const_mul W, (A t).2.const_mul W⟩, ?_⟩
  intro t ht
  obtain ⟨B0,B1,B2⟩ := B t ht
  simp only [Finset.card_univ, Fintype.card_fin] at B1 B2
  have B0' := abs_mul_le_mul_of_abs_le (le_refl |W|) B0
  have B1' := abs_mul_le_mul_of_abs_le (le_refl |W|) B1
  have B2' := abs_mul_le_mul_of_abs_le (le_refl |W|) B2
  refine ⟨B0'.trans H, ?_, ?_⟩
  · have K := mul_le_mul_of_nonneg_left H (show 0 ≤ (p:ℝ)*((n:ℝ)+1) by positivity)
    change _ ≤ (p:ℝ)*((n:ℝ)+1)*M
    change _ ≤ |W| *((p:ℝ)*((n:ℝ)+1)*M0) at B1'
    nlinarith only [B1',K]
  · have K := mul_le_mul_of_nonneg_left H (sq_nonneg ((p:ℝ)*((n:ℝ)+1)))
    change _ ≤ ((p:ℝ)*((n:ℝ)+1))^2*M
    change _ ≤ |W| *(((p:ℝ)*((n:ℝ)+1))^2*M0) at B2'
    nlinarith only [B2',K]

/-- The nonnegative majorant over the union of coordinate tails is at
most the number of coordinates times the one-coordinate tail cost. -/
theorem todaTail_product_integral_tail_le {p : ℕ} {B D X : ℝ} (hB : 0 ≤ B)
    (hD : 0 ≤ D) (hX : 1 ≤ X) :
    let μ := Measure.pi (fun _ : Fin p => volume.restrict (Ioi (0:ℝ)))
    let f := todaTailEnvelope D X
    (∫ s in {s : Fin p → ℝ | ∃ i, B < s i}, (∏ i : Fin p, f (s i)) ∂μ) ≤
      (p:ℝ)*(∫ x in Ioi B, f x)*(∫ x in Ioi 0, f x)^(p-1) := by
  classical
  dsimp only
  let μ₀ := volume.restrict (Ioi (0:ℝ))
  let μ := Measure.pi (fun _ : Fin p => μ₀)
  let f := todaTailEnvelope D X
  let F := fun s : Fin p → ℝ => ∏ i : Fin p, f (s i)
  let S := fun i : Fin p => Set.univ.pi (fun j : Fin p => if j=i then Ioi B else univ)
  let T := {s : Fin p → ℝ | ∃ i, B < s i}
  have hS (i : Fin p) : MeasurableSet (S i) := by
    apply MeasurableSet.univ_pi
    intro j
    split <;> simp
  have hmem (i : Fin p) (s : Fin p → ℝ) : s ∈ S i ↔ B < s i := by
    simp only [S, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · intro h
      simpa using h i
    · intro h j
      split
      · rename_i he
        subst j
        exact h
      · trivial
  have hT : MeasurableSet T := by
    have H : T = ⋃ i, S i := by
      ext s
      simp only [T, Set.mem_ofPred_eq, Set.mem_iUnion, hmem]
    rw [H]
    exact MeasurableSet.iUnion hS
  have hf : Integrable f μ₀ := todaTailEnvelope_integrable hD hX
  have hF : Integrable F μ := Integrable.fintype_prod fun _ => hf
  have hFi (i : Fin p) : Integrable ((S i).indicator F) μ := hF.indicator (hS i)
  have hcalc (i : Fin p) :
      (∫ s in S i, F s ∂μ) =
        (∫ x in Ioi B, f x)*(∫ x in Ioi 0, f x)^(p-1) := by
    dsimp only [μ, S]
    rw [Measure.restrict_pi_pi]
    change (∫ s, ∏ i : Fin p, f (s i)
        ∂(Measure.pi (fun j : Fin p => μ₀.restrict (if j=i then Ioi B else univ)))) = _
    rw [integral_fintype_prod_eq_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have A : μ₀.restrict (Ioi B) = volume.restrict (Ioi B) := by
      change (volume.restrict (Ioi (0:ℝ))).restrict (Ioi B) = _
      rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hB)]
    have E : (if i=i then Ioi B else (Set.univ : Set ℝ)) = Ioi B := by simp
    rw [E, A]
    congr 1
    rw [Finset.prod_congr rfl (g := fun _ => ∫ x, f x ∂μ₀)]
    · simp [Finset.card_erase_of_mem (Finset.mem_univ i), μ₀]
    · intro j hj
      simp [Finset.ne_of_mem_erase hj]
  change (∫ s in T, F s ∂μ) ≤ _
  rw [← integral_indicator hT]
  calc
    _ ≤ ∫ s, ∑ i : Fin p, (S i).indicator F s ∂μ := by
      apply integral_mono (hF.indicator hT) (integrable_finsetSum _ (fun i _ => hFi i))
      intro s
      have hFs : 0 ≤ F s := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
      by_cases ht : s ∈ T
      · obtain ⟨i, hi⟩ := ht
        rw [Set.indicator_of_mem (show s ∈ T from ⟨i,hi⟩)]
        have H := Finset.single_le_sum (f := fun j => (S j).indicator F s)
          (fun j _ => by by_cases h : s ∈ S j <;> simp [h,hFs]) (Finset.mem_univ i)
        rwa [Set.indicator_of_mem ((hmem i s).2 hi)] at H
      · rw [Set.indicator_of_notMem ht]
        exact Finset.sum_nonneg fun i _ => by by_cases h : s ∈ S i <;> simp [h,hFs]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hFi i)]
      simp_rw [integral_indicator (hS _), hcalc]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      ring

private theorem todaTail_pow_exp_integral (n : ℕ) :
    (∫ y in Ioi (0:ℝ), y^n * Real.exp (-y)) = (n.factorial:ℝ) := by
  have H := Real.Gamma_eq_integral (s := (n:ℝ)+1) (by positivity)
  simpa only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial, mul_comm] using H.symm

private theorem todaTail_pow_exp_integrable (n : ℕ) :
    IntegrableOn (fun y : ℝ => y^n * Real.exp (-y)) (Ioi 0) := by
  have H := Real.GammaIntegral_convergent (s := (n:ℝ)+1) (by positivity)
  simpa only [add_sub_cancel_right, Real.rpow_natCast, mul_comm] using H

/-- The extra gamma factor from the common derivative majorant
costs at most 2^(p+1), including normalization. -/
theorem todaTail_gamma_envelope (n p : ℕ) :
    let f := fun y : ℝ => y^n * (1+y)^p * Real.exp (-y) / ((n+p).factorial:ℝ)
    IntegrableOn f (Ioi 0) ∧ (∫ y in Ioi 0, f y) ≤ (2:ℝ)^(p+1) := by
  let c : ℝ := ((n+p).factorial:ℝ)
  let f := fun y : ℝ => y^n * (1+y)^p * Real.exp (-y) / c
  let g := fun y : ℝ => (2:ℝ)^p/c * (y^n * Real.exp (-y) + y^(n+p)*Real.exp (-y))
  have hc : 0 < c := by dsimp [c]; positivity
  have hg : IntegrableOn g (Ioi 0) :=
    ((todaTail_pow_exp_integrable n).add (todaTail_pow_exp_integrable (n+p))).const_mul _
  have H (y : ℝ) (hy : 0 ≤ y) : f y ≤ g y := by
    have Hpow : (1+y)^p ≤ (2:ℝ)^p*(1+y^p) := by
      by_cases h : y ≤ 1
      · apply (pow_le_pow_left₀ (show 0 ≤ 1+y by positivity) (show 1+y ≤ 2 by linarith) p).trans
        nlinarith only [mul_nonneg (show 0 ≤ (2:ℝ)^p by positivity) (pow_nonneg hy p)]
      · have hy' : 1 ≤ y := le_of_not_ge h
        have K := pow_le_pow_left₀ (show 0 ≤ 1+y by positivity) (show 1+y ≤ 2*y by linarith) p
        rw [mul_pow] at K
        nlinarith only [K, show 0 ≤ (2:ℝ)^p by positivity]
    calc
      f y = (1+y)^p*(y^n*Real.exp (-y)/c) := by dsimp [f]; ring
      _ ≤ (2:ℝ)^p*(1+y^p)*(y^n*Real.exp (-y)/c) :=
        mul_le_mul_of_nonneg_right Hpow (show 0 ≤ y^n*Real.exp (-y)/c by positivity)
      _ = g y := by dsimp [g]; rw [pow_add]; ring
  have hf : IntegrableOn f (Ioi 0) := by
    apply hg.mono' (by dsimp [f]; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f y by
      have hy' : 0 ≤ y := hy.le
      dsimp [f]; positivity)]
    exact H y hy.le
  refine ⟨hf, (setIntegral_mono_on hf hg measurableSet_Ioi (fun y hy => H y hy.le)).trans ?_⟩
  dsimp [g]
  rw [integral_const_mul, integral_add (todaTail_pow_exp_integrable n)
    (todaTail_pow_exp_integrable (n+p)), todaTail_pow_exp_integral, todaTail_pow_exp_integral]
  have hfact : (n.factorial:ℝ) ≤ c := by
    dsimp [c]
    exact_mod_cast (Nat.factorial_le (Nat.le_add_right n p))
  change (2:ℝ)^p/c * ((n.factorial:ℝ)+c) ≤ _
  rw [pow_succ, div_mul_eq_mul_div, div_le_iff₀ hc]
  nlinarith only [mul_le_mul_of_nonneg_left hfact (show 0 ≤ (2:ℝ)^p by positivity)]

set_option maxHeartbeats 650000 in
/-- The joint majorant is integrable, and its mass outside the
cutoff cube has the explicit superexponential one-coordinate factor. -/
theorem todaTail_joint_envelope {p n : ℕ} {B D X : ℝ} (hB : 1/4 ≤ B)
    (hD : 0 ≤ D) (hX : 1 ≤ X) (hstart : 4*D*B ≤ X*Real.exp (4*B)) :
    let μ := Measure.pi (fun _ : Fin p => volume.restrict (Ioi (0:ℝ)))
    let ν := (volume : Measure ℝ).restrict (Ioi 0)
    let T := {s : Fin p → ℝ | ∃ i, B < s i}
    let F := fun z : (Fin p → ℝ) × ℝ =>
      (∏ i : Fin p, todaTailEnvelope D X (z.1 i)) *
        (z.2^n * (1+z.2)^p * Real.exp (-z.2) / ((n+p).factorial:ℝ))
    let U := Real.exp (D*Real.log (1+D)/4-X/2)/(2*X)
    let J := Real.exp (-(3/4)*(X*Real.exp (4*B)))/(3*(X*Real.exp (4*B)))
    Integrable F (μ.prod ν) ∧
      (∫ z in T ×ˢ (Set.univ : Set ℝ), F z ∂(μ.prod ν)) ≤
        (p:ℝ)*J*U^(p-1)*(2:ℝ)^(p+1) := by
  dsimp only
  let μ := Measure.pi (fun _ : Fin p => volume.restrict (Ioi (0:ℝ)))
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let T := {s : Fin p → ℝ | ∃ i, B < s i}
  let f := todaTailEnvelope D X
  let P := fun s : Fin p → ℝ => ∏ i : Fin p, f (s i)
  let G := fun y : ℝ => y^n * (1+y)^p * Real.exp (-y) / ((n+p).factorial:ℝ)
  let U := Real.exp (D*Real.log (1+D)/4-X/2)/(2*X)
  let J := Real.exp (-(3/4)*(X*Real.exp (4*B)))/(3*(X*Real.exp (4*B)))
  have hP : Integrable P μ := Integrable.fintype_prod fun _ => todaTailEnvelope_integrable hD hX
  have H := todaTail_gamma_envelope n p
  change Integrable G ν ∧ (∫ y, G y ∂ν) ≤ _ at H
  have hG0 : 0 ≤ ∫ y, G y ∂ν := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro y hy
    have H0 : 0 ≤ y := hy.le
    dsimp [G]
    positivity
  have hX0 : 0 < X := by linarith
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hI0 : 0 ≤ ∫ x in Ioi 0, f x := integral_nonneg fun _ => Real.exp_nonneg _
  have hsu : (∫ s in T, P s ∂μ) ≤ (p:ℝ)*J*U^(p-1) := by
    apply (todaTail_product_integral_tail_le (p := p) (by linarith : 0 ≤ B) hD hX).trans
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (integral_todaTailEnvelope_tail_le hB hD hX hstart)
        (Nat.cast_nonneg p)
    · exact pow_le_pow_left₀ hI0 (integral_todaTailEnvelope_le hD hX) _
    · exact pow_nonneg hI0 _
    · exact mul_nonneg (Nat.cast_nonneg p) hJ
  change Integrable (fun z => P z.1 * G z.2) (μ.prod ν) ∧
    (∫ z in T ×ˢ (Set.univ : Set ℝ), P z.1 * G z.2 ∂(μ.prod ν)) ≤ _
  refine ⟨hP.mul_prod H.1, ?_⟩
  rw [← Measure.prod_restrict, integral_prod_mul, Measure.restrict_univ]
  exact mul_le_mul hsu H.2 hG0 (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hJ) (pow_nonneg hU _))

/-- Use a single majorant on a fixed integration domain twice. This works
for a restricted measure too, so no moving-boundary formula is needed. -/
theorem todaTail_integral_hasDerivAt_twice {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f f1 f2 : ℝ → α → ℝ} {M : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ∀ x > 0, AEStronglyMeasurable (f x) μ)
    (hf1 : ∀ x > 0, AEStronglyMeasurable (f1 x) μ)
    (hf2 : AEStronglyMeasurable (f2 t) μ)
    (hM : Integrable M μ)
    (hbound : ∀ᵐ a ∂μ, ∀ x > 0, |f x a| ≤ M a ∧ |f1 x a| ≤ M a ∧ |f2 x a| ≤ M a)
    (hderiv : ∀ᵐ a ∂μ, ∀ x > 0, HasDerivAt (fun y => f y a) (f1 x a) x ∧
        HasDerivAt (fun y => f1 y a) (f2 x a) x) :
    HasDerivAt (fun x => ∫ a, f x a ∂μ) (∫ a, f1 t a ∂μ) t ∧
      HasDerivAt (deriv (fun x => ∫ a, f x a ∂μ)) (∫ a, f2 t a ∂μ) t := by
  have H (x : ℝ) (hx : 0 < x) :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds hx)
      (Filter.Eventually.mono (Ioi_mem_nhds hx) hf)
      (hM.mono' (hf x hx) (hbound.mono fun a ha => by simpa [Real.norm_eq_abs] using (ha x hx).1))
      (hf1 x hx)
      (hbound.mono fun a ha y hy => by simpa [Real.norm_eq_abs] using (ha y hy).2.1)
      hM (hderiv.mono fun a ha y hy => (ha y hy).1)
  have J := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds ht)
    (Filter.Eventually.mono (Ioi_mem_nhds ht) hf1) (H t ht).1 hf2
    (hbound.mono fun a ha y hy => by simpa [Real.norm_eq_abs] using (ha y hy).2.2)
    hM (hderiv.mono fun a ha y hy => (ha y hy).2)
  have E : (fun x => ∫ a, f1 x a ∂μ) =ᶠ[nhds t] deriv (fun x => ∫ a, f x a ∂μ) :=
    Filter.Eventually.mono (Ioi_mem_nhds ht) fun x hx => (H x hx).2.deriv.symm
  exact ⟨(H t ht).2, J.2.congr_of_eventuallyEq E.symm⟩

/-- The shifted §8 density on fixed coordinates, with the normalization Γ(m)
and with the moving lower faces implemented by the positive-part powers. -/
noncomputable def todaTailDensity (p n : ℕ) (z : (Fin p → ℝ) × ℝ) (t : ℝ) : ℝ :=
  (z.2^n * Real.exp (-z.2) / ((n+p).factorial:ℝ)) *
  ((Matrix.vandermonde z.1).det *
    (Matrix.vandermonde (fun i => Real.exp (4*z.1 i))).det *
    (∏ i : Fin p, Real.exp (5*z.1 i-Real.pi*Real.exp (4*z.1 i)))) *
    ∏ i : Fin p, todaTailFactor n z.2 (z.1 i) t

private theorem todaTailDensity_continuous (p n : ℕ) :
    Continuous (todaTailDensity p n).uncurry := by
  simp only [Function.uncurry_def, todaTailDensity, Matrix.det_vandermonde,
    todaTailFactor, todaTailPower]
  fun_prop

private theorem todaTailDensity_deriv_continuous (p n : ℕ) (hn : 2 < n) :
    Continuous (fun x : ((Fin p → ℝ) × ℝ) × ℝ => deriv (todaTailDensity p n x.1) x.2) := by
  classical
  have E (z : (Fin p → ℝ) × ℝ) (t : ℝ) :
      deriv (todaTailDensity p n z) t =
        (z.2^n * Real.exp (-z.2) / ((n+p).factorial:ℝ)) *
        ((Matrix.vandermonde z.1).det *
          (Matrix.vandermonde (fun i => Real.exp (4*z.1 i))).det *
          (∏ i : Fin p, Real.exp (5*z.1 i-Real.pi*Real.exp (4*z.1 i)))) *
        ∑ i : Fin p, todaTailFactorD n z.2 (z.1 i) t *
          ∏ j ∈ (Finset.univ.erase i), todaTailFactor n z.2 (z.1 j) t := by
    let C : ℝ := (z.2^n * Real.exp (-z.2) / ((n+p).factorial:ℝ)) *
      ((Matrix.vandermonde z.1).det *
        (Matrix.vandermonde (fun i => Real.exp (4*z.1 i))).det *
        (∏ i : Fin p, Real.exp (5*z.1 i-Real.pi*Real.exp (4*z.1 i))))
    change deriv (fun w => C * ∏ i : Fin p, todaTailFactor n z.2 (z.1 i) w) t = C * _
    simpa only [smul_eq_mul, mul_comm] using ((HasDerivAt.fun_finsetProd
      (u := (Finset.univ : Finset (Fin p)))
      (fun i _ => todaTailFactor_hasDerivAt n hn z.2 (z.1 i) t)).const_mul C).deriv
  simp_rw [E, Matrix.det_vandermonde, todaTailFactor, todaTailFactorD, todaTailPower]
  fun_prop

noncomputable def todaTailMeasure (p : ℕ) (B : ℝ) : Measure ((Fin p → ℝ) × ℝ) :=
  ((Measure.pi (fun _ : Fin p => volume.restrict (Ioi (0:ℝ)))).prod
    ((volume : Measure ℝ).restrict (Ioi 0))).restrict
      ({s : Fin p → ℝ | ∃ i, B < s i} ×ˢ (Set.univ : Set ℝ))

private theorem ae_todaTailMeasure_pos (p : ℕ) (B : ℝ) :
    ∀ᵐ z ∂todaTailMeasure p B, (∀ i, 0 ≤ z.1 i) ∧ 0 ≤ z.2 := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have he : ∀ᵐ x ∂ν, 0 ≤ x := (ae_restrict_mem measurableSet_Ioi).mono fun _ h => h.le
  apply ae_restrict_of_ae
  apply (Measure.ae_prod_iff_ae_ae
    (show MeasurableSet {z : (Fin p → ℝ) × ℝ | (∀ i, 0 ≤ z.1 i) ∧ 0 ≤ z.2} by
      have H (i : Fin p) : Measurable (fun z : (Fin p → ℝ) × ℝ => z.1 i) :=
        (measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst : (Fin p → ℝ) × ℝ → Fin p → ℝ))
      have E : {z : (Fin p → ℝ) × ℝ | (∀ i, 0 ≤ z.1 i) ∧ 0 ≤ z.2} =
          (⋂ i : Fin p, {z : (Fin p → ℝ) × ℝ | 0 ≤ z.1 i}) ∩
            {z : (Fin p → ℝ) × ℝ | 0 ≤ z.2} := by ext z; simp
      rw [E]
      exact (MeasurableSet.iInter fun i : Fin p => measurableSet_le measurable_const (H i)).inter
        (measurableSet_le measurable_const measurable_snd))).2
  have hz : ∀ᵐ z ∂(Measure.pi (fun _ : Fin p => ν)), ∀ i, 0 ≤ z i := by
    rw [ae_all_iff]
    intro i
    exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin p => ν) (i := i) he
  filter_upwards [hz] with z h
  exact he.mono (fun _ hk => ⟨h,hk⟩)

set_option maxHeartbeats 900000 in
/-- The fixed-domain tail integral and its first two derivatives have
one common, explicit superexponential cutoff bound. -/
theorem todaTail_integral_derivative_bounds {p n : ℕ} (hn : 2 < n)
    {B t : ℝ} (hB : 1/4 ≤ B) (ht : 0 < t)
    (hstart : 4*((n:ℝ)+6+10*p)*B ≤ Real.pi*Real.exp (4*B)) :
    let D := (n:ℝ)+6+10*p
    let P := (p:ℝ)*((n:ℝ)+1)
    let U := Real.exp (D*Real.log (1+D)/4-Real.pi/2)/(2*Real.pi)
    let J := Real.exp (-(3/4)*(Real.pi*Real.exp (4*B)))/(3*(Real.pi*Real.exp (4*B)))
    let K := (1+P)^2*((p:ℝ)*J*U^(p-1)*(2:ℝ)^(p+1))
    let Z := fun x => ∫ z, todaTailDensity p n z x ∂todaTailMeasure p B
    |Z t| ≤ K ∧ |deriv Z t| ≤ K ∧ |deriv (deriv Z) t| ≤ K := by
  dsimp only
  let D := (n:ℝ)+6+10*p
  let P := (p:ℝ)*((n:ℝ)+1)
  let μ := todaTailMeasure p B
  let f := fun t z => todaTailDensity p n z t
  let f1 := fun t z => deriv (todaTailDensity p n z) t
  let f2 := fun t z => deriv (deriv (todaTailDensity p n z)) t
  let G := fun z : (Fin p → ℝ) × ℝ =>
    (∏ i : Fin p, todaTailEnvelope D Real.pi (z.1 i)) *
      (z.2^n * (1+z.2)^p * Real.exp (-z.2) / ((n+p).factorial:ℝ))
  let M := fun z => (1+P)^2 * G z
  have hp0 : 0 ≤ P := by dsimp [P]; positivity
  have hi := todaTail_joint_envelope (p := p) (n := n) hB (D := D) (X := Real.pi)
    (by dsimp [D]; positivity) (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi) hstart
  have hMG : Integrable M μ := (hi.1.restrict).const_mul _
  have hf (x : ℝ) : AEStronglyMeasurable (f x) μ :=
    ((todaTailDensity_continuous p n).measurable.comp measurable_prodMk_right).aestronglyMeasurable
  have hf1 (x : ℝ) : AEStronglyMeasurable (f1 x) μ :=
    ((todaTailDensity_deriv_continuous p n hn).measurable.comp measurable_prodMk_right).aestronglyMeasurable
  have hf2 (x : ℝ) : AEStronglyMeasurable (f2 x) μ :=
    ((measurable_deriv_with_param (f := fun z => deriv (todaTailDensity p n z))
      (todaTailDensity_deriv_continuous p n hn)).comp measurable_prodMk_right).aestronglyMeasurable
  have Fix : ∀ᵐ z ∂μ, ∀ x > 0,
      (HasDerivAt (fun y => f y z) (f1 x z) x ∧ HasDerivAt (fun y => f1 y z) (f2 x z) x) ∧
        (|f x z| ≤ M z ∧ |f1 x z| ≤ M z ∧ |f2 x z| ≤ M z) := by
    filter_upwards [ae_todaTailMeasure_pos p B] with z hz
    intro x hx
    let A := z.2^n * Real.exp (-z.2) / ((n+p).factorial:ℝ)
    let V := (1+z.2)^p * ∏ i : Fin p, todaTailEnvelope D Real.pi (z.1 i)
    have hA : 0 ≤ A := by have H := hz.2; dsimp [A]; positivity
    obtain ⟨d, dd, H, J⟩ := todaTail_density_derivatives hn z.1 hz.1 hz.2
    have H0 (y : ℝ) : HasDerivAt (fun w => f w z) (A*d y) y := by
      convert (H y).1.const_mul A using 1
      funext w
      dsimp [f, todaTailDensity, A]
      ring
    have H1 (y : ℝ) : f1 y z = A*d y := (H0 y).deriv
    have H2 : HasDerivAt (fun y => f1 y z) (A*dd x) x := by
      simpa only [H1] using (H x).2.const_mul A
    have H2eq : f2 x z = A*dd x := H2.deriv
    refine ⟨⟨by simpa only [H1] using H0 x, by rwa [H2eq]⟩, ?_⟩
    obtain ⟨J0,J1,J2⟩ := J x hx.le
    change |d x| ≤ P*V at J1
    change |dd x| ≤ P^2*V at J2
    have hV : 0 ≤ V := (abs_nonneg _).trans J0
    have E : G z = A*V := by dsimp [G,V,A]; ring
    have C : |f x z| ≤ A*V := by
      have E' : f x z = A*((Matrix.vandermonde z.1).det *
        (Matrix.vandermonde (fun i => Real.exp (4*z.1 i))).det *
        (∏ i : Fin p, Real.exp (5*z.1 i-Real.pi*Real.exp (4*z.1 i))) *
        (∏ i : Fin p, todaTailFactor n z.2 (z.1 i) x)) := by dsimp [f,todaTailDensity,A]; ring
      rw [E', abs_mul, abs_of_nonneg hA]
      exact mul_le_mul_of_nonneg_left J0 hA
    have C1 := mul_le_mul_of_nonneg_left J1 hA
    have C2 := mul_le_mul_of_nonneg_left J2 hA
    change |f x z| ≤ M z ∧ |f1 x z| ≤ M z ∧ |f2 x z| ≤ M z
    rw [H1, H2eq, abs_mul, abs_mul, abs_of_nonneg hA]
    have hAV : 0 ≤ A*V := mul_nonneg hA hV
    have M0 : 1 ≤ (1+P)^2 := by nlinarith only [hp0, sq_nonneg P]
    have M1 : P ≤ (1+P)^2 := by nlinarith only [hp0, sq_nonneg P]
    have M2 : P^2 ≤ (1+P)^2 := by nlinarith only [hp0]
    dsimp [M]
    rw [E]
    exact ⟨C.trans (by nlinarith only [mul_le_mul_of_nonneg_right M0 hAV]),
      C1.trans (by nlinarith only [mul_le_mul_of_nonneg_right M1 hAV]),
      C2.trans (by nlinarith only [mul_le_mul_of_nonneg_right M2 hAV])⟩
  have H := todaTail_integral_hasDerivAt_twice ht (fun x _ => hf x) (fun x _ => hf1 x)
    (hf2 t) hMG (Fix.mono fun _ h x hx => (h x hx).2) (Fix.mono fun _ h x hx => (h x hx).1)
  have Hbound : (∫ z, M z ∂μ) ≤ (1+P)^2 *
      ((p:ℝ)*(Real.exp (-(3/4)*(Real.pi*Real.exp (4*B)))/(3*(Real.pi*Real.exp (4*B)))) *
      (Real.exp (D*Real.log (1+D)/4-Real.pi/2)/(2*Real.pi))^(p-1)*(2:ℝ)^(p+1)) := by
    rw [show (∫ z, M z ∂μ) = (1+P)^2*(∫ z, G z ∂μ) by exact integral_const_mul _ _]
    exact mul_le_mul_of_nonneg_left hi.2 (sq_nonneg _)
  have est (g : ((Fin p → ℝ) × ℝ) → ℝ) (hgm : AEStronglyMeasurable g μ)
      (hg : ∀ᵐ z ∂μ, |g z| ≤ M z) : |∫ z, g z ∂μ| ≤ ∫ z, M z ∂μ := by
    have hgI := hMG.mono' hgm (by simpa only [Real.norm_eq_abs] using hg)
    exact (abs_integral_le_integral_abs).trans (integral_mono_ae hgI.abs hMG hg)
  change |∫ z, f t z ∂μ| ≤ _ ∧ |deriv (fun x => ∫ z, f x z ∂μ) t| ≤ _ ∧
    |deriv (deriv (fun x => ∫ z, f x z ∂μ)) t| ≤ _
  rw [H.1.deriv, H.2.deriv]
  exact ⟨(est _ (hf t) (Fix.mono fun _ h => (h t ht).2.1)).trans Hbound,
    (est _ (hf1 t) (Fix.mono fun _ h => (h t ht).2.2.1)).trans Hbound,
    (est _ (hf2 t) (Fix.mono fun _ h => (h t ht).2.2.2)).trans Hbound⟩

private theorem todaTail_ratio_error {z c z' c' ε M : ℝ}
    (hc : 0 < c) (hε : 0 ≤ ε) (hεh : ε ≤ 1/2)
    (h0 : |z-c| ≤ ε*c) (h1 : |z'-c'| ≤ ε*c) (hC : |c'| ≤ M*c) :
    0 < z ∧ |z'/z-c'/c| ≤ 2*ε*(1+M) := by
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hC) hc
  have hz : c/2 ≤ z := by
    have H := mul_le_mul_of_nonneg_right hεh hc.le
    linarith [(abs_le.mp h0).1]
  have hz0 : 0 < z := by linarith
  have hzc : 0 < z*c := mul_pos hz0 hc
  refine ⟨hz0, ?_⟩
  rw [div_sub_div _ _ hz0.ne' hc.ne', abs_div, abs_of_pos hzc, div_le_iff₀ hzc]
  have E : z'*c-z*c' = (z'-c')*c-c'*(z-c) := by ring
  rw [E]
  have H := abs_mul_le_mul_of_abs_le h1 (show |c| ≤ c by simp [abs_of_pos hc])
  have J := abs_mul_le_mul_of_abs_le hC h0
  have K : 0 ≤ 2*ε*(1+M)*c := by positivity
  exact (abs_sub ..).trans (by nlinarith only [H,J,mul_le_mul_of_nonneg_left hz K])

/-- Relative errors in the mass and its first two derivatives remain small
in the logarithmic curvature Z″/Z − (Z′/Z)². -/
theorem todaTail_curvature_error {z c z1 c1 z2 c2 ε M : ℝ}
    (hc : 0 < c) (hε : 0 ≤ ε) (hεh : ε ≤ 1/2)
    (h0 : |z-c| ≤ ε*c) (h1 : |z1-c1| ≤ ε*c) (h2 : |z2-c2| ≤ ε*c)
    (hc1 : |c1| ≤ M*c) (hc2 : |c2| ≤ M*c) :
    0 < z ∧
    |(z2/z-(z1/z)^2)-(c2/c-(c1/c)^2)| ≤ 2*ε*(1+M)*(2+3*M) := by
  obtain ⟨hz, H⟩ := todaTail_ratio_error hc hε hεh h0 h1 hc1
  obtain ⟨_, J⟩ := todaTail_ratio_error hc hε hεh h0 h2 hc2
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hc1) hc
  let δ := 2*ε*(1+M)
  change |z1/z-c1/c| ≤ δ at H
  change |z2/z-c2/c| ≤ δ at J
  have K : |c1/c| ≤ M := by rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]; exact hc1
  have Hδ : δ ≤ 1+M := by
    dsimp [δ]
    nlinarith only [mul_le_mul_of_nonneg_right hεh (show 0 ≤ 1+M by positivity)]
  have K' : |z1/z+c1/c| ≤ 1+3*M := by
    have E : z1/z+c1/c = (z1/z-c1/c)+2*(c1/c) := by ring
    rw [E]
    apply (abs_add_le ..).trans
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [H,K,Hδ]
  have E : (z2/z-(z1/z)^2)-(c2/c-(c1/c)^2) =
      (z2/z-c2/c)-(z1/z-c1/c)*(z1/z+c1/c) := by ring
  refine ⟨hz, ?_⟩
  rw [E]
  have R := abs_mul_le_mul_of_abs_le H K'
  change _ ≤ δ*(2+3*M)
  exact (abs_sub ..).trans (by nlinarith only [J,R])

#print axioms todaTail_integral_derivative_bounds
#print axioms todaTail_joint_envelope
#print axioms todaTail_product_integral_tail_le
#print axioms todaTail_gamma_envelope
#print axioms todaTail_density_derivatives
#print axioms todaTail_curvature_error
#print axioms todaTail_integral_hasDerivAt_twice
#print axioms integral_todaTailEnvelope_le
#print axioms integral_todaTailEnvelope_tail_le
#print axioms todaTailProduct_derivatives
#print axioms todaTailFactor_bounds
#print axioms todaTailPower_hasDerivAt
#print axioms todaTailFactorD_hasDerivAt
end Nuttall.LimitTwo
