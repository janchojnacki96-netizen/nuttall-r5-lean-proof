import Nuttall.DeficitIISameWindowSaddleRooms
import Nuttall.DeficitIIInhomogeneousPointCorrection
import Nuttall.DeficitIIFirstModeCircleForcing
import Mathlib.Tactic

namespace Nuttall.DeficitII

open Complex Set MeasureTheory Filter
open Nuttall.DeficitI
open Nuttall.DeficitI.TruncatedDeformation

open scoped BigOperators InnerProductSpace
open scoped ComplexConjugate ENNReal Topology

noncomputable section

set_option maxHeartbeats 1500000

/-- Only the original 48 native circle fibres.
No off-contour receipt for the remaining lips. -/
def C63CircleTestBudget
    (stop : D10ActualStoppedContour)
    (e B : ℝ) (w : ℂ)
    (circle : Bool → ℝ) : Prop :=

  let A (j : Bool × Fin 24) :=
    d10StoppedSource stop.E stop.N stop.R
      (c58CircleIndex stop j)

  (∀ j v, v ∈ (A j).closedSource →
    B^2*e^3 ≤ ‖v-w‖) ∧

  ∃ hw : ∀ j, w ∉ (A j).closedSource,

    let T := c56ContourTest A
      (fun j => (circle j.1 : ℂ)) w hw

    ‖T‖^2 ≤ e^2/(Real.pi*B^4) ∧

    ‖T‖ ≤ Real.sqrt (e^2/(Real.pi*B^4))

private theorem c63_lp_energy
    (f : CauchyArcL2) :
    ‖f‖^2 = ∫ s : ℝ, ‖f s‖^2 := by
  calc
    ‖f‖^2 = (inner ℂ f f).re :=
      InnerProductSpace.norm_sq_eq_re_inner
        (𝕜 := ℂ) f
    _ = _ := by
      rw [MeasureTheory.L2.inner_def]
      have H :=
        Complex.reCLM.integral_comp_comm
          (MeasureTheory.L2.integrable_inner
            (𝕜 := ℂ) f f)
      calc
        _ = ∫ s : ℝ,
            (inner ℂ (f s) (f s)).re := by
          simpa only [Function.comp_def,
            Complex.reCLM_apply] using H.symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with s
          exact
            (InnerProductSpace.norm_sq_eq_re_inner
              (𝕜 := ℂ) (f s)).symm

/-- Circle clearance from the horizontal A49
displacement, then the exact C56 test budget. -/
theorem c63_native_circle_test_budget
    (stop : D10ActualStoppedContour)
    {e B a b : ℝ} {w : ℂ}
    (circle : Bool → ℝ)
    (he : 0 < e)
    (hB : 0 < B)
    (hCircle : ∀ tip,
      circle tip = 1 ∨ circle tip = -1)
    (hRadius : ∀ tip,
      (stop.E tip).ρ = e^8)
    (hTip : ∀ tip,
      (stop.E tip).chart.tip =
        cartPoint a (if tip then b else -b))
    (hShift :
      (3/2)*B^2*e^3 ≤ w.re-a)
    (hSmall :
      e^8 ≤ (B^2/2)*e^3) :
    C63CircleTestBudget stop e B w circle := by

  classical
  unfold C63CircleTestBudget
  dsimp only

  let A (j : Bool × Fin 24) :=
    d10StoppedSource stop.E stop.N stop.R
      (c58CircleIndex stop j)

  let σ (j : Bool × Fin 24) : ℂ :=
    (circle j.1 : ℂ)

  let g := B^2*e^3
  let K := (2*Real.pi)⁻¹*(1/g)

  let ℓ (j : Bool × Fin 24) :=
    (stop.E j.1).cellLen j.2

  have hg : 0 < g := by
    dsimp [g]
    positivity

  -- Both closed physical circles.
  have hGap (j : Bool × Fin 24)
      (v : ℂ)
      (hv : v ∈ (A j).closedSource) :
      g ≤ ‖v-w‖ := by

    change v ∈
      ((stop.E j.1).analyticSource
        (.inl j.2)).closedSource at hv

    have H :
        v ∈ ⋃ i : Fin 24,
          ((stop.E j.1).analyticSource
            (.inl i)).closedSource :=
      mem_iUnion_of_mem j.2 hv

    rw [(stop.E j.1).circle_closedSources] at H

    change
      ‖v-(stop.E j.1).chart.tip‖ =
        (stop.E j.1).ρ at H

    rw [hRadius j.1] at H

    have hCenter :
        (stop.E j.1).chart.tip.re = a := by
      rw [hTip j.1,cartPoint_re]

    have Hv :=
      Complex.abs_re_le_norm
        (v-(stop.E j.1).chart.tip)

    rw [Complex.sub_re,hCenter,H] at Hv

    have Hw :=
      Complex.abs_re_le_norm (w-v)

    rw [Complex.sub_re,norm_sub_rev w v] at Hw

    have Hv' := (le_abs_self _).trans Hv
    have Hw' := (le_abs_self _).trans Hw

    dsimp [g]
    nlinarith only [hShift,hSmall,Hv',Hw']

  have hOff (j : Bool × Fin 24) :
      w ∉ (A j).closedSource := by
    intro H
    have J := hGap j w H
    rw [sub_self,norm_zero] at J
    exact (not_le_of_gt hg) J

  let T := c56ContourTest A σ w hOff

  -- Original arclength support.
  have hSupport (j : Bool × Fin 24) :
      (A j).support = Icc 0 (ℓ j) := by
    change
      ((stop.E j.1).analyticSource
        (.inl j.2)).support = _
    rw [(stop.E j.1).analyticSource_support]
    rfl

  have hLen (j : Bool × Fin 24) :
      0 ≤ ℓ j :=
    ((stop.E j.1).cellFinite j.2).length_nonneg

  have hFinite (j : Bool × Fin 24) :
      IsFiniteMeasure
        (volume.restrict (A j).support) := by
    constructor
    rw [Measure.restrict_apply_univ,
      hSupport j,Real.volume_Icc]
    exact ENNReal.ofReal_lt_top

  have hSpeed (j : Bool × Fin 24) :
      (A j).speedBound = 1 := by
    change
      ((stop.E j.1).analyticSource
        (.inl j.2)).speedBound = 1
    rfl

  -- Retain the actual circle orientation.
  have hScale (j : Bool × Fin 24) :
      ‖cauchyArcCauchyScale (σ j)‖ =
        (2*Real.pi)⁻¹ := by

    have hσ : ‖σ j‖ = 1 := by
      rcases hCircle j.1 with H|H <;>
        simp [σ,H]

    have hD :
        ‖(((2*Real.pi : ℝ):ℂ)*I)‖ =
          2*Real.pi := by
      rw [norm_mul,Complex.norm_I,mul_one,
        Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (by positivity :
          0 < 2*Real.pi)]

    rw [cauchyArcCauchyScale,norm_div,
      hD,hσ,one_div]

  -- L² energy on a single native circle cell.
  have hCell (j : Bool × Fin 24) :
      ‖T.ofLp j‖^2 ≤ K^2*ℓ j := by

    let μ := volume.restrict (A j).support

    let k (s : ℝ) :=
      conj
        (cauchyArcCauchyScale (σ j) *
          ((A j).tangent s/((A j).point s-w)))

    let f := c56PointTest (A j) (σ j) w (hOff j)

    change ‖f‖^2 ≤ K^2*ℓ j

    letI : IsFiniteMeasure μ := hFinite j

    have hMem :
        MemLp ((A j).support.indicator k)
          2 (volume : Measure ℝ) :=
      c56_test_memLp (A j) (σ j) w (hOff j)

    have hLocal : MemLp k 2 μ :=
      (memLp_indicator_iff_restrict
        (A j).support_measurable.nullMeasurableSet
        ).mp hMem

    have hf :
        (f : ℝ → ℂ) =ᵐ[volume]
          (A j).support.indicator k :=
      MemLp.coeFn_toLp
        (c56_test_memLp
          (A j) (σ j) w (hOff j))

    have hBound :
        ∀ᵐ s ∂μ, ‖k s‖^2 ≤ K^2 := by

      filter_upwards [
        ae_restrict_mem (A j).support_measurable]
        with s hs

      have hp :
          (A j).point s ∈ (A j).closedSource :=
        subset_closure ⟨s,hs,rfl⟩

      have hd :=
        hGap j ((A j).point s) hp

      have hTan := (A j).tangent_bound s hs
      rw [hSpeed j] at hTan

      have hRatio :
          ‖(A j).tangent s‖ /
            ‖(A j).point s-w‖ ≤ 1/g := by
        apply
          (div_le_div_iff₀
            (hg.trans_le hd) hg).2
        calc
          _ ≤ 1*g :=
            mul_le_mul_of_nonneg_right
              hTan hg.le
          _ ≤ _ := by
            simpa only [one_mul] using hd

      apply pow_le_pow_left₀ (norm_nonneg _) _ 2

      calc
        ‖k s‖ =
            (2*Real.pi)⁻¹ *
              (‖(A j).tangent s‖ /
                ‖(A j).point s-w‖) := by
          simp only [k,Complex.norm_conj,
            norm_mul,norm_div,hScale j]
        _ ≤ K :=
          mul_le_mul_of_nonneg_left
            hRatio (by positivity)

    have hInt :=
      integral_mono_ae
        ((memLp_two_iff_integrable_sq_norm
          hLocal.aestronglyMeasurable).mp hLocal)
        (show Integrable
          (fun _ : ℝ => K^2) μ from
          integrable_const _)
        hBound

    have hVol :
        (volume : Measure ℝ).real
          (A j).support = ℓ j := by
      rw [hSupport j,
        Real.volume_real_Icc_of_le (hLen j),
        sub_zero]

    change
      (∫ s in (A j).support, ‖k s‖^2) ≤
        ∫ s in (A j).support, K^2 at hInt

    rw [setIntegral_const,smul_eq_mul,hVol] at hInt

    calc
      ‖f‖^2 = ∫ s : ℝ, ‖f s‖^2 :=
        c63_lp_energy f

      _ = ∫ s : ℝ,
          ‖(A j).support.indicator k s‖^2 :=
        integral_congr_ae
          (hf.mono
            (fun s H =>
              congrArg (fun z : ℂ => ‖z‖^2) H))

      _ = ∫ s in (A j).support, ‖k s‖^2 := by
        rw [← integral_indicator
          (A j).support_measurable]
        apply integral_congr_ae
        exact Eventually.of_forall
          (fun s => by
            by_cases H : s ∈ (A j).support <;>
              simp [H])

      _ ≤ K^2*ℓ j := by
        simpa only [mul_comm] using hInt

  -- C58: exact length, not a cell-count bound.
  have hTotal :
      (∑ j : Bool × Fin 24, ℓ j) =
        4*Real.pi*e^8 := by
    rw [Fintype.sum_prod_type]
    have hbFin :
        (Finset.univ : Finset Bool) =
          {false,true} := by decide
    rw [hbFin,Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [ℓ,c58_circle_length_sum,hRadius]
    ring

  have hEnergy :
      ‖T‖^2 ≤ K^2*(4*Real.pi*e^8) := by
    rw [cauchyContourL2_norm_sq]
    calc
      _ ≤ ∑ j : Bool × Fin 24, K^2*ℓ j :=
        Finset.sum_le_sum (fun j _ => hCell j)
      _ = _ := by
        rw [← Finset.mul_sum,hTotal]

  have hScaleExact :
      K^2*(4*Real.pi*e^8) =
        e^2/(Real.pi*B^4) := by
    dsimp [K,g]
    field_simp [Real.pi_ne_zero,hB.ne',he.ne']
      <;> ring

  have hSq :
      ‖T‖^2 ≤ e^2/(Real.pi*B^4) :=
    hEnergy.trans_eq hScaleExact

  refine ⟨hGap,hOff,hSq,?_⟩

  exact
    (sq_le_sq₀ (norm_nonneg T)
      (Real.sqrt_nonneg _)).mp
        (by rwa [Real.sq_sqrt (by positivity)])

/-- One common eventual threshold on the original
tuning window, valid for BOTH adjacent ranks.

The supplied root and stop are retained literally.
No reference-action margin or lens gap is needed. -/
theorem eventually_c63_same_window_circle_tests
    (t₀ M A B : ℝ)
    (ht₀ : 0 < t₀)
    (hM : 0 ≤ M)
    (hA : 0 ≤ A)
    (hB : 0 < B) :

    ∀ᶠ q : ℕ in atTop,

      ∀ (hq : 0 < q) (ec e : ℝ),

        let e₀ := tempoPhysicalEps q hq t₀

        |ec-e₀| ≤ M*e₀^3 →

        e ∈ Icc
          (ec-10/(q:ℝ))
          (ec+10/(q:ℝ)) →

        ∀ {lam : ℝ}
          (S : TempoA16Saddle e lam)
          (z : ℂ)
          (stop : D10ActualStoppedContour)
          (circle : Bool → ℝ),

          |S.a| ≤ A*e^3 →

          (7/16:ℝ)*‖z‖ ≤
            ‖((B*e:ℝ):ℂ)‖ →

          z*tempoSaddleH
            S.a S.b S.u S.h S.R e (z^2) =
              ((B*e:ℝ):ℂ) →

          (∀ tip,
            circle tip = 1 ∨ circle tip = -1) →

          (∀ tip,
            (stop.E tip).ρ = e^8) →

          (∀ tip,
            (stop.E tip).chart.tip =
              cartPoint S.a
                (if tip then S.b else -S.b)) →

          C63CircleTestBudget stop e B
            (c18W S.a S.b z) circle := by

  obtain ⟨εmax,hεmax,hShift⟩ :=
    a49_uniform_actual_stationary_shift
      A B hA hB

  let δ :=
    min (1/2:ℝ)
      (min (εmax/2) (B^2/4))

  have hδ : 0 < δ := by
    unfold δ
    exact lt_min (by norm_num)
      (lt_min (half_pos hεmax) (by positivity))

  filter_upwards [
    eventually_tempo_tuning_parameter_guards
      t₀ M 128 1 (1/2)
      ht₀ hM (by norm_num)
      (by norm_num) (by norm_num),
    eventually_tempo_physicalEps_small t₀ hδ
    ] with q HWin HSmall

  intro hq ec e e₀ hcenter hwin
    lam S z stop circle ha hz hstat
    hCircle hRadius hTip

  obtain ⟨he,_,_,_,_,_,hRatio,_⟩ :=
    HWin hq ec e hcenter hwin

  have he₀ : 0 < e₀ :=
    tempo_physicalEps_pos q hq t₀

  have hUp : e ≤ 2*e₀ := by
    have H := (div_le_iff₀ he₀).mp hRatio
    linarith only [H,he₀]

  have hs : e₀ < δ := HSmall hq

  have hs₁ : e₀ < 1/2 :=
    hs.trans_le (min_le_left _ _)

  have hs₂ : e₀ < εmax/2 :=
    hs.trans_le
      ((min_le_right _ _).trans
        (min_le_left _ _))

  have hs₃ : e₀ < B^2/4 :=
    hs.trans_le
      ((min_le_right _ _).trans
        (min_le_right _ _))

  have he₁ : e ≤ 1 := by
    linarith only [hUp,hs₁]

  have heMax : e < εmax := by
    linarith only [hUp,hs₂]

  have heB : e ≤ B^2/2 := by
    linarith only [hUp,hs₃]

  have h4 : e^4 ≤ 1 := by
    simpa using
      pow_le_pow_left₀ he.le he₁ 4

  have h5 : e^5 ≤ e := by
    calc
      _ = e*e^4 := by ring
      _ ≤ e*1 :=
        mul_le_mul_of_nonneg_left h4 he.le
      _ = e := mul_one e

  have hRadiusSmall :
      e^8 ≤ (B^2/2)*e^3 := by
    calc
      _ = e^5*e^3 := by ring
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right
          (h5.trans heB) (pow_nonneg he.le 3)

  exact c63_native_circle_test_budget
    stop circle he hB hCircle hRadius hTip
    (hShift S z he he₁ heMax ha hz hstat).1
    hRadiusSmall

end
end Nuttall.DeficitII
