import Nuttall.LimitTwoInverseMomentReference
import Mathlib.MeasureTheory.Integral.Pi
import Nuttall.LimitTwoGammaMomentContinuity
import Nuttall.LimitTwoGammaVandermondeIntegral

open Filter MeasureTheory Set
open scoped ENNReal BigOperators

namespace Nuttall.LimitTwo

section Tonelli
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]

private theorem inverseMoment_lintegral_coordinate {n : ℕ} (i : Fin (n+1))
    (W : (Fin (n+1) → α) → ℝ≥0∞) (hW : Measurable W) :
    (∫⁻ u, W u ∂(Measure.pi (fun _ : Fin (n+1) => μ))) =
      ∫⁻ v, ∫⁻ x, W (i.insertNth x v) ∂μ ∂(Measure.pi (fun _ : Fin n => μ)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α) i).symm
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).symm
  let g := fun z : α × (Fin n → α) => W (e z)
  have hg : Measurable g := hW.comp e.measurable
  calc
    _ = ∫⁻ z, g z ∂(μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
      (he.lintegral_comp_emb e.measurableEmbedding W).symm
    _ = ∫⁻ z : (Fin n → α) × α, g z.swap
        ∂((Measure.pi (fun _ : Fin n => μ)).prod μ) := (lintegral_prod_swap g).symm
    _ = _ := lintegral_prod (fun z : (Fin n → α) × α => g z.swap)
      (hg.comp measurable_swap).aemeasurable

/-- A conditional bound can be multiplied by any nonnegative measurable
function of the other coordinates, before integrating. -/
theorem inverseMoment_tonelli {n : ℕ} (i : Fin (n+1))
    (W : (Fin (n+1) → α) → ℝ≥0∞) (hW : Measurable W)
    (g : α → ℝ≥0∞) (hg : Measurable g)
    (F : (Fin n → α) → ℝ≥0∞) (hF : Measurable F) (C : ℝ≥0∞)
    (h : ∀ᵐ v ∂(Measure.pi (fun _ : Fin n => μ)),
      (∫⁻ x, g x * W (i.insertNth x v) ∂μ) ≤
        C * (∫⁻ x, W (i.insertNth x v) ∂μ)) :
    (∫⁻ u, F (i.removeNth u) * (g (u i)*W u) ∂(Measure.pi (fun _ : Fin (n+1) => μ))) ≤
      C * (∫⁻ u, F (i.removeNth u)*W u ∂(Measure.pi (fun _ : Fin (n+1) => μ))) := by
  have hm : Measurable (fun u : Fin (n+1) → α => i.removeNth u) :=
    Measurable.of_eval (fun j => measurable_pi_apply (i.succAbove j))
  have hL : Measurable (fun u => F (i.removeNth u)*(g (u i)*W u)) :=
    (hF.comp hm).mul ((hg.comp (measurable_pi_apply i)).mul hW)
  have hR : Measurable (fun u => F (i.removeNth u)*W u) := (hF.comp hm).mul hW
  rw [inverseMoment_lintegral_coordinate i _ hL, inverseMoment_lintegral_coordinate i _ hR]
  simp only [Fin.removeNth_insertNth, Fin.insertNth_apply_same]
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α) i).symm
  have he : Measurable (fun z : (Fin n → α) × α => (@Fin.insertNth n (fun _ => α) i z.2 z.1)) :=
    e.measurable.comp measurable_swap
  have hI : Measurable (fun v => ∫⁻ x, F v*W (i.insertNth x v) ∂μ) := by
    exact ((hF.comp measurable_fst).mul (hW.comp he)).lintegral_prod_right'
  rw [← lintegral_const_mul C hI]
  apply lintegral_mono_ae
  filter_upwards [h] with v hv
  have hWv : Measurable (fun x => W (i.insertNth x v)) :=
    (hW.comp he).comp measurable_prodMk_left
  have hgWv : Measurable (fun x => g x*W (i.insertNth x v)) := hg.mul hWv
  rw [lintegral_const_mul _ hgWv, lintegral_const_mul _ hWv]
  rw [mul_left_comm C (F v)]
  exact mul_le_mul_right hv (F v)

/-- The second-moment sum in §8 is obtained by adding the coordinate
bounds, without an a priori integrability assumption on its numerator. -/
theorem inverseMoment_tonelli_sum {n : ℕ}
    (W : (Fin (n+1) → α) → ℝ≥0∞) (hW : Measurable W)
    (g : α → ℝ≥0∞) (hg : Measurable g) (C : ℝ≥0∞)
    (h : ∀ i : Fin (n+1), ∀ᵐ v ∂(Measure.pi (fun _ : Fin n => μ)),
      (∫⁻ x, g x * W (i.insertNth x v) ∂μ) ≤
        C * (∫⁻ x, W (i.insertNth x v) ∂μ)) :
    (∫⁻ u, (∑ i : Fin (n+1), g (u i))*W u ∂(Measure.pi (fun _ : Fin (n+1) => μ))) ≤
      (n+1:ℝ≥0∞)*C*(∫⁻ u, W u ∂(Measure.pi (fun _ : Fin (n+1) => μ))) := by
  simp_rw [Finset.sum_mul]
  have hM (i : Fin (n+1)) : Measurable (fun u => g (u i)*W u) :=
    (hg.comp (measurable_pi_apply i)).mul hW
  rw [lintegral_finsetSum _ (fun i _ => hM i)]
  calc
    _ ≤ ∑ _i : Fin (n+1), C*(∫⁻ u, W u ∂(Measure.pi (fun _ : Fin (n+1) => μ))) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [one_mul] using inverseMoment_tonelli i W hW g hg (fun _ => 1) measurable_const C (h i)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

/-- §5 uses products over distinct indices. The extra factors are
nonnegative weights of the remaining coordinates at each removal. -/
theorem inverseMoment_tonelli_prod {n : ℕ} [Nonempty α]
    (W : (Fin (n+1) → α) → ℝ≥0∞) (hW : Measurable W)
    (g : α → ℝ≥0∞) (hg : Measurable g) (C : ℝ≥0∞)
    (h : ∀ i : Fin (n+1), ∀ᵐ v ∂(Measure.pi (fun _ : Fin n => μ)),
      (∫⁻ x, g x * W (i.insertNth x v) ∂μ) ≤
        C * (∫⁻ x, W (i.insertNth x v) ∂μ))
    (S : Finset (Fin (n+1))) :
    (∫⁻ u, (∏ i ∈ S, g (u i))*W u ∂(Measure.pi (fun _ : Fin (n+1) => μ))) ≤
      C^S.card*(∫⁻ u, W u ∂(Measure.pi (fun _ : Fin (n+1) => μ))) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let x₀ : α := Classical.choice inferInstance
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => α) i).symm
    let F := fun v : Fin n → α => ∏ j ∈ S, g ((e (x₀,v)) j)
    have hF : Measurable F := Finset.measurable_fun_prod _ (fun j _ =>
      hg.comp ((measurable_pi_apply j).comp (e.measurable.comp measurable_prodMk_left)))
    have he (u : Fin (n+1) → α) : F (i.removeNth u) = ∏ j ∈ S, g (u j) := by
      apply Finset.prod_congr rfl
      intro j hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (show j ≠ i by
        intro hji
        exact hi (hji ▸ hj))
      simp [e, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
    have H := inverseMoment_tonelli i W hW g hg F hF C (h i)
    simp_rw [he] at H
    rw [Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_right ih C)
    simpa only [Finset.prod_insert hi, mul_assoc, mul_comm, mul_left_comm] using H

end Tonelli

private noncomputable def inverseMomentBase (X : ℝ) (a : ℕ) (u : ℝ) : ℝ :=
  u^a * Real.exp (5*u-X*Real.exp (4*u))

private noncomputable def inverseMomentVandermondes {p : ℕ} (u : Fin p → ℝ) : ℝ :=
  |(Matrix.vandermonde u).det| *
    |(Matrix.vandermonde (fun i => Real.exp (4*u i))).det|

private noncomputable def inverseMomentNodeMass {p : ℕ} (X : ℝ) (a : ℕ)
    (u : Fin p → ℝ) : ℝ :=
  (∏ i : Fin p, inverseMomentBase X a (u i))*inverseMomentVandermondes u

/-- Gamma-weighted first-mode density on the compact cube, omitting
only the common positive normalization Γ(m). -/
noncomputable def inverseMomentCubeDensity {p : ℕ} (X : ℝ) (a : ℕ) (u : Fin p → ℝ) : ℝ :=
  inverseMomentNodeMass X a u * polyGammaIntegral 0 (nodePolynomial u) a

/-- The factorization used to compare with the physical cofactor density. -/
theorem inverseMomentCubeDensity_eq_explicit {p : ℕ} (X : ℝ) (a : ℕ)
    (u : Fin p → ℝ) :
    inverseMomentCubeDensity X a u =
      ((∏ i : Fin p, u i ^ a) * (∏ i : Fin p, Real.exp (5*u i-X*Real.exp (4*u i)))) *
        (|(Matrix.vandermonde u).det| *
          |(Matrix.vandermonde (fun i => Real.exp (4*u i))).det|) *
        polyGammaIntegral 0 (nodePolynomial u) a := by
  simp only [inverseMomentCubeDensity, inverseMomentNodeMass, inverseMomentBase,
    inverseMomentVandermondes, Finset.prod_mul_distrib]

theorem inverseMomentCubeDensity_continuous (p a : ℕ) (X : ℝ) :
    Continuous (inverseMomentCubeDensity (p := p) X a) := by
  have E (u : Fin p → ℝ) : polyGammaIntegral 0 (nodePolynomial u) a = gammaNodeMoment a u := by
    unfold polyGammaIntegral gammaNodeMoment
    simp_rw [nodePolynomial_eval]
    congr 1
    funext y
    ring
  have H := continuous_gammaNodeMoment p a
  change Continuous (fun u : Fin p → ℝ => inverseMomentCubeDensity X a u)
  simp_rw [inverseMomentCubeDensity, E, inverseMomentNodeMass, inverseMomentVandermondes,
    inverseMomentBase, Matrix.det_vandermonde]
  fun_prop

private theorem inverseMomentNodeMass_nonneg {p a : ℕ} {X : ℝ} {u : Fin p → ℝ}
    (hu : ∀ i, 0 ≤ u i) : 0 ≤ inverseMomentNodeMass X a u := by
  unfold inverseMomentNodeMass inverseMomentVandermondes
  exact mul_nonneg (Finset.prod_nonneg fun i _ =>
    mul_nonneg (pow_nonneg (hu i) _) (Real.exp_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

private theorem inverseMomentVandermonde_perm {p : ℕ} (u : Fin p → ℝ)
    (σ : Equiv.Perm (Fin p)) :
    |(Matrix.vandermonde (fun i => u (σ i))).det| = |(Matrix.vandermonde u).det| :=
  Matrix.abs_det_submatrix_equiv_equiv σ (Equiv.refl _) (Matrix.vandermonde u)

private theorem inverseMomentCubeDensity_perm {p a : ℕ} (X : ℝ) (u : Fin p → ℝ)
    (σ : Equiv.Perm (Fin p)) :
    inverseMomentCubeDensity X a (fun i => u (σ i)) = inverseMomentCubeDensity X a u := by
  have H : nodePolynomial (fun i => u (σ i)) = nodePolynomial u := by
    unfold nodePolynomial
    exact Equiv.prod_comp σ (fun i => Polynomial.X-Polynomial.C (u i))
  unfold inverseMomentCubeDensity inverseMomentNodeMass inverseMomentVandermondes
  rw [H, inverseMomentVandermonde_perm u σ,
    inverseMomentVandermonde_perm (fun i => Real.exp (4*u i)) σ,
    Equiv.prod_comp σ (fun i => inverseMomentBase X a (u i))]

private theorem inverseMomentCubeDensity_snoc {p a : ℕ} (X : ℝ) (v : Fin p → ℝ) (x : ℝ) :
    inverseMomentCubeDensity X a (Fin.snoc v x) =
      inverseMomentNodeMass X a v *
        (inverseMomentSlice X v a x * polyGammaIntegral 0 (nodePolynomial (Fin.snoc v x)) a) := by
  have E : (fun i : Fin (p+1) => Real.exp (4*(@Fin.snoc p (fun _ => ℝ) v x i))) =
      (@Fin.snoc p (fun _ => ℝ) (fun j => Real.exp (4*v j)) (Real.exp (4*x))) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  unfold inverseMomentCubeDensity inverseMomentNodeMass inverseMomentVandermondes
  rw [E, det_vandermonde_snoc, det_vandermonde_snoc, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, abs_mul, Finset.abs_prod, inverseMomentBase,
    inverseMomentSlice, inverseMomentPairWeight, Finset.prod_mul_distrib]
  ring

private theorem inverseMomentCubeDensity_insert {p a : ℕ} (X : ℝ) (i : Fin (p+1))
    (v : Fin p → ℝ) (x : ℝ) :
    inverseMomentCubeDensity X a (i.insertNth x v) =
      inverseMomentNodeMass X a v *
        (inverseMomentSlice X v a x * polyGammaIntegral 0 (nodePolynomial (Fin.snoc v x)) a) := by
  let σ : Equiv.Perm (Fin (p+1)) :=
    (finSuccEquiv' (Fin.last p)).trans (finSuccEquiv' i).symm
  have E : (fun j => (@Fin.insertNth p (fun _ => ℝ) i x v) (σ j)) = Fin.snoc v x := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [σ, Fin.insertNth_apply_same]
    · have h : σ k.castSucc = i.succAbove k := by
        dsimp [σ]
        rw [← Fin.succAbove_last_apply]
        simp only [finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]
      simp only [h, Fin.insertNth_apply_succAbove, Fin.snoc_castSucc]
  rw [← inverseMomentCubeDensity_perm X (i.insertNth x v) σ, E, inverseMomentCubeDensity_snoc]

noncomputable def inverseMomentInv (k : ℕ) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((u^k)⁻¹)

theorem inverseMomentInv_measurable (k : ℕ) : Measurable (inverseMomentInv k) := by
  unfold inverseMomentInv
  fun_prop

noncomputable def inverseMomentBound (k : ℕ) (q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (4*(((Real.exp (-(1+2*(12-Real.log (4/15))))/3)/8*Real.log q)^k)⁻¹)

private theorem inverseMoment_cube_coordinate {p a k : ℕ} (i : Fin (p+1))
    (hk : k ≤ a) (hp : p ≤ 2*a) {q X B : ℝ}
    (hX : 0 < X) (hq : 1 < q) (h4 : X*Real.exp 4 ≤ q) (h8 : 8*X ≤ q)
    (hXX : X^2 ≤ q) (ha : q/2 ≤ (a:ℝ)) (hB : 2*(Real.log (q/X)/4)/3 ≤ B)
    (hcut : B ≤ ((a+p+1:ℕ):ℝ)/4 * Real.exp (-2))
    (hhalf : 3*B/((a:ℝ)+1) ≤ 1/2) :
    let μ := (volume : Measure ℝ).restrict (Icc 0 B)
    let W := fun u : Fin (p+1) → ℝ => ENNReal.ofReal (inverseMomentCubeDensity X a u)
    ∀ᵐ v ∂(Measure.pi (fun _ : Fin p => μ)),
      (∫⁻ x, inverseMomentInv k x * W (i.insertNth x v) ∂μ) ≤
        inverseMomentBound k q * (∫⁻ x, W (i.insertNth x v) ∂μ) := by
  dsimp only
  let μ := (volume : Measure ℝ).restrict (Icc 0 B)
  have he : ∀ᵐ v ∂(Measure.pi (fun _ : Fin p => μ)), ∀ j, v j ∈ Icc 0 B := by
    rw [ae_all_iff]
    intro j
    exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin p => μ) (i := j)
      (ae_restrict_mem measurableSet_Icc)
  filter_upwards [he] with v hv
  obtain ⟨hU, _, _⟩ := inverseMoment_window hX hq h4 h8 hXX
  have hB0 : 0 ≤ B := by linarith
  let A := inverseMomentNodeMass X a v
  let G := fun u => polyGammaIntegral 0 (nodePolynomial (Fin.snoc v u)) a
  let K := 4*(((Real.exp (-(1+2*(12-Real.log (4/15))))/3)/8*Real.log q)^k)⁻¹
  let T := fun j x => inverseMomentSlice X v j x*G x
  have hA : 0 ≤ A := inverseMomentNodeMass_nonneg (fun j => (hv j).1)
  have hG' (u : ℝ) : G u = polyGammaIntegral 0 (nodePolynomial v) (a+1) -
      u*polyGammaIntegral 0 (nodePolynomial v) a := polyGammaIntegral_snoc_affine v u le_rfl a
  have hG : Continuous G := by
    change Continuous (fun u => G u)
    simp_rw [hG']
    fun_prop
  have hG0 (x : ℝ) (hx : x ∈ Icc 0 B) : 0 ≤ G x := by
    have H := fullGammaInverseMoment_ratio v hB0 (fun j => (hv j).1) (fun j => (hv j).2) a hcut
    have J := fullGamma_snoc_sandwich v hB0 hx.1 hx.2 (fun j => (hv j).1)
      (fun j => (hv j).2) a hcut
    exact (mul_nonneg H.1.le (by linarith)).trans J.1
  have hT (j : ℕ) : Integrable (T j) μ :=
    ((inverseMomentSlice_continuous X v j).mul hG).integrableOn_Icc
  have hT0 (j : ℕ) : 0 ≤ᵐ[μ] T j := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (inverseMomentSlice_nonneg X v j hx.1) (hG0 x hx)
  have H (j : ℕ) : (∫⁻ x, ENNReal.ofReal (T j x) ∂μ) =
      ENNReal.ofReal (∫ x, T j x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hT j) (hT0 j)).symm
  have hTa (x : ℝ) :
      ENNReal.ofReal (inverseMomentCubeDensity X a (i.insertNth x v)) =
        ENNReal.ofReal A * ENNReal.ofReal (T a x) := by
    rw [inverseMomentCubeDensity_insert X i v x, ← ENNReal.ofReal_mul hA]
  have hL : (fun x => inverseMomentInv k x *
      ENNReal.ofReal (inverseMomentCubeDensity X a (i.insertNth x v))) =ᵐ[μ]
      fun x => ENNReal.ofReal A * ENNReal.ofReal (T (a-k) x) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, μ.ae_ne 0] with x hx hx0
    rw [hTa, mul_left_comm]
    congr 1
    unfold inverseMomentInv
    rw [← ENNReal.ofReal_mul (show 0 ≤ (x^k)⁻¹ from inv_nonneg.mpr (pow_nonneg hx.1 _))]
    congr 1
    dsimp [T,inverseMomentSlice]
    rw [← show x^k*x^(a-k) = x^a by rw [← pow_add]; congr 1; omega]
    field_simp [pow_ne_zero _ hx0]
  have htmeas (j : ℕ) : Measurable (fun x => ENNReal.ofReal (T j x)) :=
    (((inverseMomentSlice_continuous X v j).mul hG).measurable).ennreal_ofReal
  change (∫⁻ x, _ ∂μ) ≤ ENNReal.ofReal K * ∫⁻ x, _ ∂μ
  rw [lintegral_congr_ae hL]
  simp_rw [hTa]
  have hlogq : 0 < Real.log q := Real.log_pos hq
  rw [lintegral_const_mul _ (htmeas (a-k)), lintegral_const_mul _ (htmeas a), H, H, mul_left_comm (ENNReal.ofReal K),
    ← ENNReal.ofReal_mul (show 0 ≤ K by dsimp [K]; positivity)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (inverseMomentSlice_log_bound_gamma v
    (fun j => (hv j).1) hk hp hX hq h4 h8 hXX ha hB (fun j => (hv j).2) hcut hhalf)) _

/-- The sum of inverse k-th powers under the first-mode gamma density
on the compact cube. In §8 take k=2. -/
theorem inverseMoment_cube_sum {p a k : ℕ} (hk : k ≤ a) (hp : p ≤ 2*a) {q X B : ℝ}
    (hX : 0 < X) (hq : 1 < q) (h4 : X*Real.exp 4 ≤ q) (h8 : 8*X ≤ q)
    (hXX : X^2 ≤ q) (ha : q/2 ≤ (a:ℝ)) (hB : 2*(Real.log (q/X)/4)/3 ≤ B)
    (hcut : B ≤ ((a+p+1:ℕ):ℝ)/4 * Real.exp (-2))
    (hhalf : 3*B/((a:ℝ)+1) ≤ 1/2) :
    let μ := Measure.pi (fun _ : Fin (p+1) => (volume : Measure ℝ).restrict (Icc 0 B))
    let W := fun u : Fin (p+1) → ℝ => ENNReal.ofReal (inverseMomentCubeDensity X a u)
    (∫⁻ u, (∑ i : Fin (p+1), inverseMomentInv k (u i))*W u ∂μ) ≤
      (p+1:ℝ≥0∞)*inverseMomentBound k q*(∫⁻ u, W u ∂μ) := by
  dsimp only
  exact inverseMoment_tonelli_sum _ (inverseMomentCubeDensity_continuous (p+1) a X).measurable.ennreal_ofReal
    _ (inverseMomentInv_measurable k) _
    (fun i => inverseMoment_cube_coordinate i hk hp hX hq h4 h8 hXX ha hB hcut hhalf)

/-- Products of inverses over distinct coordinates. In §5 take k=1
and sum over subsets of the designated size. -/
theorem inverseMoment_cube_prod {p a k : ℕ} (hk : k ≤ a) (hp : p ≤ 2*a) {q X B : ℝ}
    (hX : 0 < X) (hq : 1 < q) (h4 : X*Real.exp 4 ≤ q) (h8 : 8*X ≤ q)
    (hXX : X^2 ≤ q) (ha : q/2 ≤ (a:ℝ)) (hB : 2*(Real.log (q/X)/4)/3 ≤ B)
    (hcut : B ≤ ((a+p+1:ℕ):ℝ)/4 * Real.exp (-2))
    (hhalf : 3*B/((a:ℝ)+1) ≤ 1/2) (S : Finset (Fin (p+1))) :
    let μ := Measure.pi (fun _ : Fin (p+1) => (volume : Measure ℝ).restrict (Icc 0 B))
    let W := fun u : Fin (p+1) → ℝ => ENNReal.ofReal (inverseMomentCubeDensity X a u)
    (∫⁻ u, (∏ i ∈ S, inverseMomentInv k (u i))*W u ∂μ) ≤
      (inverseMomentBound k q)^S.card*(∫⁻ u, W u ∂μ) := by
  dsimp only
  exact inverseMoment_tonelli_prod _ (inverseMomentCubeDensity_continuous (p+1) a X).measurable.ennreal_ofReal
    _ (inverseMomentInv_measurable k) _
    (fun i => inverseMoment_cube_coordinate i hk hp hX hq h4 h8 hXX ha hB hcut hhalf) S

/-- The factor binomial(p+1,ℓ) from the sum of all products of
ℓ distinct inverse powers. This gives the moment factor used in §5. -/
theorem inverseMoment_cube_elementary {p a k : ℕ} (hk : k ≤ a) (hp : p ≤ 2*a)
    {q X B : ℝ} (hX : 0 < X) (hq : 1 < q) (h4 : X*Real.exp 4 ≤ q) (h8 : 8*X ≤ q)
    (hXX : X^2 ≤ q) (ha : q/2 ≤ (a:ℝ)) (hB : 2*(Real.log (q/X)/4)/3 ≤ B)
    (hcut : B ≤ ((a+p+1:ℕ):ℝ)/4 * Real.exp (-2))
    (hhalf : 3*B/((a:ℝ)+1) ≤ 1/2) (l : ℕ) :
    let μ := Measure.pi (fun _ : Fin (p+1) => (volume : Measure ℝ).restrict (Icc 0 B))
    let W := fun u : Fin (p+1) → ℝ => ENNReal.ofReal (inverseMomentCubeDensity X a u)
    let L := (Finset.univ : Finset (Fin (p+1))).powersetCard l
    (∫⁻ u, (∑ S ∈ L, ∏ i ∈ S, inverseMomentInv k (u i))*W u ∂μ) ≤
      ((p+1).choose l : ℝ≥0∞)*(inverseMomentBound k q)^l*(∫⁻ u, W u ∂μ) := by
  dsimp only
  let μ := Measure.pi (fun _ : Fin (p+1) => (volume : Measure ℝ).restrict (Icc 0 B))
  let W := fun u : Fin (p+1) → ℝ => ENNReal.ofReal (inverseMomentCubeDensity X a u)
  let L := (Finset.univ : Finset (Fin (p+1))).powersetCard l
  let f := fun (S : Finset (Fin (p+1))) (u : Fin (p+1) → ℝ) =>
    (∏ i ∈ S, inverseMomentInv k (u i))*W u
  let M := (inverseMomentBound k q)^l*(∫⁻ u, W u ∂μ)
  have hW : Measurable W := (inverseMomentCubeDensity_continuous (p+1) a X).measurable.ennreal_ofReal
  have hf (S : Finset (Fin (p+1))) : Measurable (f S) := by
    exact (S.measurable_fun_prod (fun j _ => (inverseMomentInv_measurable k).comp
      (measurable_pi_apply j))).mul hW
  simp_rw [Finset.sum_mul]
  change (∫⁻ u, ∑ S ∈ L, f S u ∂μ) ≤ _
  rw [lintegral_finsetSum L (fun S _ => hf S)]
  calc
    _ ≤ ∑ _S ∈ L, M := by
      apply Finset.sum_le_sum
      intro S hS
      have H := inverseMoment_cube_prod hk hp hX hq h4 h8 hXX ha hB hcut hhalf S
      change (∫⁻ u, f S u ∂μ) ≤ (inverseMomentBound k q)^S.card*∫⁻ u, W u ∂μ at H
      have hcard := (Finset.mem_powersetCard.mp hS).2
      simpa only [M,hcard] using H
    _ = _ := by
      simp only [L, M, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, mul_assoc]
      rfl

/-- Finiteness of the compact reference mass; together with the
Tonelli inequalities this also proves finiteness of their numerators. -/
theorem inverseMoment_cube_mass_finite (p a : ℕ) (X B : ℝ) :
    (∫⁻ u : Fin p → ℝ, ENNReal.ofReal (inverseMomentCubeDensity X a u)
      ∂(Measure.pi (fun _ : Fin p => (volume : Measure ℝ).restrict (Icc 0 B)))) < ∞ := by
  rw [← Measure.restrict_pi_pi (μ := fun _ : Fin p => (volume : Measure ℝ))]
  have H := (inverseMomentCubeDensity_continuous p a X).continuousOn.integrableOn_compact
    (μ := Measure.pi (fun _ : Fin p => (volume : Measure ℝ)))
    (isCompact_univ_pi (fun _ : Fin p => isCompact_Icc (α := ℝ) (a := 0) (b := B)))
  exact (lintegral_mono fun u => ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
    (by simpa only [Real.norm_eq_abs] using (hasFiniteIntegral_iff_norm _).mp H.hasFiniteIntegral)

/-- A uniform positive denominator for the compact, gamma-weighted
first-mode measure in §8. The separated box has side length `1/(2p)`;
using both Vandermondes gives total power `p*p`. -/
theorem inverseMoment_cube_mass_lower {p a : ℕ} (hp : 0 < p) {X B : ℝ}
    (hX : 0 ≤ X) (hB : 2 ≤ B)
    (hcut : B ≤ ((a+p+1 : ℕ):ℝ)/4 * Real.exp (-2)) :
    Real.exp (-6-(p:ℝ)*X*Real.exp 8) * (1/(2*(p:ℝ)))^(p*p) / 2 ≤
      ∫ u in Set.Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B),
        inverseMomentCubeDensity X a u := by
  classical
  let h : ℝ := 1/(2*(p:ℝ))
  have hpR : 0 < (p:ℝ) := by exact_mod_cast hp
  have hh : 0 < h := by dsimp [h]; positivity
  have hph : 2*(p:ℝ)*h = 1 := by dsimp [h]; field_simp
  let l (i : Fin p) : ℝ := 1+2*(i.val:ℝ)*h
  let r (i : Fin p) : ℝ := l i+h
  let S := Set.Icc l r
  let C := Set.Icc (fun _ : Fin p => (0:ℝ)) (fun _ => B)
  have hl (i : Fin p) : 1 ≤ l i := by dsimp [l]; exact le_add_of_nonneg_right (by positivity)
  have hr (i : Fin p) : r i ≤ 2 := by
    have hi : (i.val:ℝ)+1 ≤ (p:ℝ) := by exact_mod_cast (show i.val+1 ≤ p from i.isLt)
    have H := mul_le_mul_of_nonneg_right hi hh.le
    dsimp [r,l]
    linarith
  have hSC : S ⊆ C := fun u hu => ⟨fun i => (by linarith [hl i, hu.1 i]),
    fun i => (hu.2 i).trans ((hr i).trans hB)⟩
  let μ : Measure (Fin p → ℝ) := volume
  have hIS : IntegrableOn (inverseMomentCubeDensity X a) S μ :=
    (inverseMomentCubeDensity_continuous p a X).continuousOn.integrableOn_compact isCompact_Icc
  have hIC : IntegrableOn (inverseMomentCubeDensity X a) C μ :=
    (inverseMomentCubeDensity_continuous p a X).continuousOn.integrableOn_compact isCompact_Icc
  have hg (b : ℝ) (hb : 0 ≤ b) (hbc : b ≤ B) (u : Fin p → ℝ)
      (hu : ∀ i, 0 ≤ u i) (hub : ∀ i, u i ≤ b) :
      polyGammaIntegral b (nodePolynomial u) a / 2 ≤
        polyGammaIntegral 0 (nodePolynomial u) a := by
    have H := abs_polyGammaSmall_le_half u hb hu hub a (hbc.trans hcut)
    rw [polyGammaIntegral_split _ _ hb]
    linarith [neg_abs_le (polyGammaSmall b (nodePolynomial u) a)]
  have hCpos (u : Fin p → ℝ) (hu : u ∈ C) : 0 ≤ inverseMomentCubeDensity X a u := by
    have hb : 0 ≤ B := by linarith
    have hG := hg B hb le_rfl u hu.1 hu.2
    exact mul_nonneg (inverseMomentNodeMass_nonneg hu.1)
      ((show 0 ≤ polyGammaIntegral B (nodePolynomial u) a / 2 by
        linarith [polyGammaIntegral_pos_of_nodes_le u hb hu.2 a]).trans hG)
  let d : ℕ := ∑ i : Fin p, (Finset.Ioi i).card
  have hcount : d+d+p = p*p := by
    have E : d = ∑ i : Fin p, i.val := by
      dsimp [d]
      simp_rw [Fin.card_Ioi]
      have H := Equiv.sum_comp Fin.revPerm (fun i : Fin p => i.val)
      simpa [Fin.revPerm, Fin.val_rev, Nat.sub_sub, Nat.add_comm] using H
    have H : d + d = p*(p-1) := by
      nth_rw 2 [E]
      dsimp [d]
      rw [← Finset.sum_add_distrib]
      simp_rw [Fin.card_Ioi]
      calc
        _ = ∑ _i : Fin p, (p-1) := by
          apply Finset.sum_congr rfl
          intro i _
          have := i.isLt
          omega
        _ = _ := by simp
    have F : p*(p-1)+p = p*p := by
      calc
        _ = p*((p-1)+1) := by rw [Nat.mul_add, mul_one]
        _ = _ := congrArg (p * ·) (by omega)
    omega
  let c : ℝ := Real.exp (-6-(p:ℝ)*X*Real.exp 8) * h^(d+d) / 2
  have hlo (u : Fin p → ℝ) (hu : u ∈ S) : c ≤ inverseMomentCubeDensity X a u := by
    have h1 (i) : 1 ≤ u i := (hl i).trans (hu.1 i)
    have h2 (i) : u i ≤ 2 := (hu.2 i).trans (hr i)
    have h0 (i) : 0 ≤ u i := (by norm_num : (0:ℝ) ≤ 1).trans (h1 i)
    have hgap (i j : Fin p) (hij : i < j) : h ≤ u j-u i := by
      have hR : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
      have H := mul_le_mul_of_nonneg_right hR hh.le
      have hi := hu.2 i
      have hj := hu.1 j
      dsimp [l,r] at hi hj
      linarith
    have hexpgap (i j : Fin p) (hij : i < j) :
        h ≤ Real.exp (4*u j)-Real.exp (4*u i) := by
      have hk : 0 ≤ 4*(u j-u i) := by linarith [hgap i j hij]
      have he : 1 ≤ Real.exp (4*u i) := Real.one_le_exp (by linarith [h0 i])
      have he' : h ≤ Real.exp (4*(u j-u i))-1 := by
        linarith [Real.add_one_le_exp (4*(u j-u i)), hgap i j hij]
      have E : Real.exp (4*u j) = Real.exp (4*u i)*Real.exp (4*(u j-u i)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [E, ← mul_sub_one]
      calc
        h ≤ 1*(Real.exp (4*(u j-u i))-1) := by simpa using he'
        _ ≤ _ := mul_le_mul_of_nonneg_right he (hh.le.trans he')
    have hdet (v : Fin p → ℝ) (hv : ∀ i j, i < j → h ≤ v j-v i) :
        h^d ≤ |(Matrix.vandermonde v).det| := by
      refine le_trans ?_ (le_abs_self _)
      rw [Matrix.det_vandermonde, show h^d = ∏ i : Fin p, h^(Finset.Ioi i).card by
        exact (Finset.prod_pow_eq_pow_sum _ _ _).symm]
      apply Finset.prod_le_prod₀ (fun _ _ => pow_nonneg hh.le _)
      intro i _
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => hh.le) fun j hj => hv i j (Finset.mem_Ioi.mp hj)
    have hbnd (i) : Real.exp (-X*Real.exp 8) ≤ inverseMomentBase X a (u i) := by
      unfold inverseMomentBase
      have hpow : 1 ≤ u i ^ a := one_le_pow₀ (h1 i)
      have hE : Real.exp (4*u i) ≤ Real.exp 8 := Real.exp_le_exp.mpr (by linarith [h2 i])
      have H := mul_le_mul_of_nonneg_left hE hX
      have hE' : Real.exp (-X*Real.exp 8) ≤ Real.exp (5*u i-X*Real.exp (4*u i)) :=
        Real.exp_le_exp.mpr (by linarith [h0 i])
      exact hE'.trans (le_mul_of_one_le_left (Real.exp_nonneg _) hpow)
    have hBase : Real.exp (-(p:ℝ)*X*Real.exp 8) ≤ ∏ i : Fin p, inverseMomentBase X a (u i) := by
      have E := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin p)))
        (fun _ _ => Real.exp_nonneg (-X*Real.exp 8)) (fun i _ => hbnd i)
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at E
      convert E using 2; ring
    have hGamma : Real.exp (-6) / 2 ≤ polyGammaIntegral 0 (nodePolynomial u) a := by
      refine le_trans ?_ (hg 2 (by norm_num) hB u h0 h2)
      apply div_le_div_of_nonneg_right _ (by norm_num)
      refine le_trans ?_ (polyGammaIntegral_lower_on_double_interval u (B := 2) (T := 3)
        (by norm_num) (by norm_num) h2 a)
      norm_num
      exact le_mul_of_one_le_left (Real.exp_nonneg _) (one_le_pow₀ (by norm_num))
    unfold inverseMomentCubeDensity inverseMomentNodeMass inverseMomentVandermondes
    have E : c = Real.exp (-(p:ℝ)*X*Real.exp 8) * (h^d*h^d) * (Real.exp (-6)/2) := by
      dsimp [c]
      rw [pow_add, show -6-(p:ℝ)*X*Real.exp 8 = -(p:ℝ)*X*Real.exp 8 + (-6) by ring, Real.exp_add]
      ring
    rw [E]
    have hBN : 0 ≤ ∏ i : Fin p, inverseMomentBase X a (u i) :=
      Finset.prod_nonneg fun i _ => (Real.exp_nonneg _).trans (hbnd i)
    exact mul_le_mul
      (mul_le_mul hBase (mul_le_mul (hdet u hgap) (hdet _ hexpgap)
        (pow_nonneg hh.le _) (abs_nonneg _)) (by positivity) hBN)
      hGamma (by positivity) (mul_nonneg hBN (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hvol : (μ S).toReal = h^p := by
    rw [Real.volume_Icc_pi_toReal (show l ≤ r from fun i => le_add_of_nonneg_right hh.le)]
    simp [r, Finset.prod_const]
  have hfin : μ S ≠ ⊤ := by exact isCompact_Icc.measure_ne_top
  calc
    _ = ∫ _u in S, c ∂μ := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]
      change Real.exp (-6-(p:ℝ)*X*Real.exp 8)*h^(p*p)/2 = h^p*c
      rw [← hcount, pow_add _ (d+d) p]
      dsimp only [c]
      ring
    _ ≤ ∫ u in S, inverseMomentCubeDensity X a u ∂μ :=
      setIntegral_mono_on (integrableOn_const hfin) hIS measurableSet_Icc hlo
    _ ≤ _ := setIntegral_mono_set hIC (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu using hCpos u hu)
      hSC.eventuallySubset

#print axioms inverseMoment_cube_mass_lower

#print axioms inverseMoment_cube_elementary
#print axioms inverseMoment_cube_mass_finite
#print axioms inverseMoment_cube_sum
#print axioms inverseMoment_cube_prod
#print axioms inverseMoment_cube_coordinate
#print axioms inverseMoment_tonelli_sum
#print axioms inverseMoment_tonelli_prod
#print axioms inverseMoment_tonelli
end Nuttall.LimitTwo
