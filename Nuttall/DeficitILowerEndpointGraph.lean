import Nuttall.DeficitIEndpointPhaseGraph

namespace Nuttall.DeficitI.LowerEndpointGraph

open Complex Set
open Nuttall.DeficitI.VerticalRoot
open Nuttall.DeficitI.BranchCompatibility
open Nuttall.DeficitI.EndpointPositivity
open Nuttall.DeficitI.PhysicalPhaseAdapter
open Nuttall.DeficitI.EndpointNegativeRay
open Nuttall.DeficitI.EndpointPhaseGraph
open Nuttall.DeficitI.TruncatedDeformation
open scoped ComplexConjugate

noncomputable section

/-- The selected strip root respects conjugation.
The logarithm branch is checked explicitly. -/
theorem stripRoot_conj
    {a b : ℝ} {w : ℂ}
    (hy : w.im ∈ Ioo (-b) b) :
    stripRoot a b (conj w) =
      conj (stripRoot a b w) := by

  have hr := radicand_re_pos (a := a) hy

  have harg :
      (radicand a b w).arg ≠ Real.pi :=
    (Complex.arg_lt_pi_iff.mpr
      (Or.inl hr.le)).ne

  have hrad :
      radicand a b (conj w) =
        conj (radicand a b w) := by
    simp [radicand]

  unfold stripRoot

  rw [hrad, Complex.log_conj _ harg,
    ← Complex.exp_conj]

  simp [Complex.conj_ofNat]

def rootSheet (a u : ℝ)
    (w T : ℂ) : ℂ :=
  ((a:ℂ)-w+T)/(2*(u:ℂ))

/-- A nonreal physical argument cannot give
a real sheet value when b > 0. -/
theorem rootSheet_im_ne_zero
    {a b u : ℝ} {w T : ℂ}
    (hu : 0 < u)
    (hb : 0 < b)
    (hw : w.im ≠ 0)
    (hT : T^2 = radicand a b w) :
    (rootSheet a u w T).im ≠ 0 := by

  let p := rootSheet a u w T

  have hu0 : (u:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hu.ne'

  have he :
      (2*(u:ℂ))*p = (a:ℂ)-w+T := by
    dsimp [p, rootSheet]
    field_simp [hu0] <;> ring

  intro hp
  change p.im = 0 at hp

  have hTi : T.im = w.im := by
    have H := congrArg Complex.im he
    simp [Complex.mul_im, Complex.mul_re,
      Complex.sub_im, hp] at H
    linarith

  have H := congrArg Complex.im hT

  simp only [radicand, pow_two,
    Complex.mul_im, Complex.add_im,
    Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im,
    sub_zero, mul_zero, zero_mul,
    add_zero, hTi] at H

  have hprod :
      (T.re-(w.re-a))*w.im = 0 := by
    nlinarith only [H]

  have hTr : T.re = w.re-a :=
    sub_eq_zero.mp
      ((mul_eq_zero.mp hprod).resolve_right hw)

  have hTeq : T = w-(a:ℂ) := by
    apply Complex.ext
    · simpa only [Complex.sub_re,
        Complex.ofReal_re] using hTr
    · simpa only [Complex.sub_im,
        Complex.ofReal_im, sub_zero] using hTi

  rw [hTeq] at hT
  unfold radicand at hT

  have hb0 : (b:ℂ)^2 = 0 := by
    linear_combination -hT

  exact (pow_ne_zero 2
    (Complex.ofReal_ne_zero.mpr hb.ne')) hb0

/-- Both logarithms respect conjugation
because their arguments are off the cut. -/
theorem localG_conj
    {u h R lam ε : ℝ} {w p : ℂ}
    (hp : p.im ≠ 0) :
    localG u h R lam ε (conj w) (conj p) =
      conj (localG u h R lam ε w p) := by

  have hp₁ : (1-p).im ≠ 0 := by
    simpa [Complex.sub_im] using
      neg_ne_zero.mpr hp

  have harg : p.arg ≠ Real.pi :=
    (Complex.arg_lt_pi_iff.mpr
      (Or.inr hp)).ne

  have harg₁ : (1-p).arg ≠ Real.pi :=
    (Complex.arg_lt_pi_iff.mpr
      (Or.inr hp₁)).ne

  have h₁ :
      1-conj p = conj (1-p) := by
    simp

  unfold localG

  rw [h₁,
    Complex.log_conj _ harg₁,
    Complex.log_conj _ harg]

  simp [Complex.conj_ofNat]

/-- A phase with the root made explicit.
Changing its sign exchanges the two sheets. -/
def phaseWithRoot
    (a u h R lam ε : ℝ)
    (w T : ℂ) : ℂ :=
  localG u h R lam ε w
    (rootSheet a u w T) -
  localG u h R lam ε w
    (rootSheet a u w (-T))

theorem phaseWithRoot_neg
    (a u h R lam ε : ℝ)
    (w T : ℂ) :
    phaseWithRoot a u h R lam ε w (-T) =
      -phaseWithRoot a u h R lam ε w T := by
  simp [phaseWithRoot, neg_sub]

theorem phaseWithRoot_conj
    {a b u h R lam ε : ℝ}
    {w T : ℂ}
    (hu : 0 < u)
    (hb : 0 < b)
    (hw : w.im ≠ 0)
    (hT : T^2 = radicand a b w) :
    phaseWithRoot a u h R lam ε
      (conj w) (conj T) =
    conj (phaseWithRoot
      a u h R lam ε w T) := by

  have hp :=
    rootSheet_im_ne_zero hu hb hw hT

  have hTm :
      (-T)^2 = radicand a b w := by
    simpa using hT

  have hq :=
    rootSheet_im_ne_zero hu hb hw hTm

  have hP :
      rootSheet a u (conj w) (conj T) =
        conj (rootSheet a u w T) := by
    simp [rootSheet, Complex.conj_ofNat]

  have hQ :
      rootSheet a u (conj w) (-conj T) =
        conj (rootSheet a u w (-T)) := by
    simp [rootSheet, Complex.conj_ofNat]

  unfold phaseWithRoot

  rw [hP, hQ, localG_conj hp,
    localG_conj hq, map_sub]

/-- Exact conjugation of the existing physical
local phase, away from the real axis. -/
theorem rightLocalPhase_conj
    {a b u h R lam ε : ℝ} {w : ℂ}
    (hu : 0 < u)
    (hb : 0 < b)
    (hy : w.im ∈ Ioo (-b) b)
    (hw : w.im ≠ 0) :
    rightLocalPhase a b u h R lam ε (conj w) =
      conj (rightLocalPhase
        a b u h R lam ε w) := by

  have H :=
    phaseWithRoot_conj
      (a := a) (b := b)
      (h := h) (R := R)
      (lam := lam) (ε := ε)
      hu hb hw (stripRoot_data
        (a := a) hy).1

  rw [← stripRoot_conj hy] at H

  simpa only [phaseWithRoot, rootSheet,
    rightLocalPhase, sub_eq_add_neg] using H

theorem conj_cartPoint (x y : ℝ) :
    conj (cartPoint x y) =
      cartPoint x (-y) := by
  apply Complex.ext <;> simp

theorem phase_height_reflection
    {a b u h R lam ε x y : ℝ}
    (hu : 0 < u)
    (hb : 0 < b)
    (hy : y ∈ Ioo 0 b) :
    (rightLocalPhase a b u h R lam ε
      (cartPoint x (-y))).re =
    (rightLocalPhase a b u h R lam ε
      (cartPoint x y)).re := by

  have hs :
      (cartPoint x y).im ∈ Ioo (-b) b := by
    simp only [cartPoint_im]
    exact ⟨by linarith [hy.1], hy.2⟩

  have hn : (cartPoint x y).im ≠ 0 := by
    simpa only [cartPoint_im] using hy.1.ne'

  rw [← conj_cartPoint,
    rightLocalPhase_conj hu hb hs hn,
    Complex.conj_re]

/-- The reflected upper ray is a lower ray. -/
def reflectedRay (a b : ℝ)
    (Z : ℂ → ℂ) (t : ℝ) : ℂ :=
  conj (negativeRay (endpointPoint a b 1) Z t)

theorem reflectedRay_coordinates
    (a b : ℝ) (Z : ℂ → ℂ) (t : ℝ) :
    (reflectedRay a b Z t).re =
      (negativeRay
        (endpointPoint a b 1) Z t).re ∧
    (reflectedRay a b Z t).im =
      -(negativeRay
        (endpointPoint a b 1) Z t).im := by
  simp [reflectedRay]

/-- Transfer the complete local upper zero graph
to the lower endpoint. No new IVT or phase
monotonicity argument is necessary. -/
theorem endpoint_lower_ray_eq_phase_graph
    {a b u h R lam ε : ℝ}
    (ha0 : 0 ≤ a)
    (hb : 0 < b)
    (hu : 0 < u)
    (hh : 0 ≤ h)
    (hR : 0 < R)
    (he : 0 ≤ ε)
    (ha : a = u-h)
    (hb2 : b^2 = 4*u*h)
    (hRsum : R = u+h)
    (hlam : lam = h*(2/R+ε)) :

    ∃ δ > 0, δ ≤ b ∧
    ∃ Z : ℂ → ℂ,
      AnalyticAt ℂ Z 0 ∧ Z 0 = 0 ∧
      ∃ T > 0,

        let γ := reflectedRay a b Z

        let F := fun w =>
          (rightLocalPhase
            a b u h R lam ε w).re

        γ 0 = endpointPoint a b (-1) ∧

        (γ T).im ∈ Ioo (-b) (-b+δ) ∧

        (∀ y ∈ Ioo (-b) (γ T).im,
          ∃! x : ℝ,
            x ∈ Ioo a (a+δ) ∧
            F (cartPoint x y) = 0) ∧

        (∀ t ∈ Ioc 0 T,
          (γ t).re ∈ Ioo a (a+δ) ∧
          (γ t).im ∈ Ioo (-b) (-b+δ) ∧
          F (γ t) = 0) ∧

        (∀ t ∈ Ioc 0 T,
          ∀ x ∈ Ioo a (a+δ),
            F (cartPoint x (γ t).im) = 0 ↔
              x = (γ t).re) := by

  obtain ⟨δ,hδ,hδb,Z,hZa,hZ0,
    T,hT,hY,hunique,hγ,hident⟩ :=
    endpoint_negative_ray_eq_phase_graph
      ha0 hb hu hh hR he
      ha hb2 hRsum hlam

  let Γ := negativeRay
    (endpointPoint a b 1) Z

  let γ := reflectedRay a b Z

  let F : ℂ → ℝ :=
    fun w => (rightLocalPhase
      a b u h R lam ε w).re

  have hcoord (t : ℝ) :
      (γ t).re = (Γ t).re ∧
      (γ t).im = -(Γ t).im :=
    reflectedRay_coordinates a b Z t

  have hF (x y : ℝ)
      (hy : y ∈ Ioo 0 b) :
      F (cartPoint x (-y)) =
        F (cartPoint x y) :=
    phase_height_reflection hu hb hy

  refine ⟨δ,hδ,hδb,Z,hZa,hZ0,
    T,hT,?_,?_,?_,?_,?_⟩

  · apply Complex.ext <;>
      simp [reflectedRay, negativeRay,
        endpointPoint, hZ0]

  · change (γ T).im ∈ Ioo (-b) (-b+δ)
    rw [(hcoord T).2]
    exact ⟨by linarith [hY.2],
      by linarith [hY.1]⟩

  · intro y hy

    change y ∈ Ioo (-b) (γ T).im at hy
    rw [(hcoord T).2] at hy

    have hy' : -y ∈ Ioo (Γ T).im b :=
      ⟨by linarith [hy.2],
        by linarith [hy.1]⟩

    have hp : -y ∈ Ioo 0 b :=
      ⟨by linarith [hy'.1,hY.1,hδb],
        hy'.2⟩

    obtain ⟨x,hx,huniq⟩ :=
      hunique (-y) hy'

    have heq (z : ℝ) :
        F (cartPoint z y) =
          F (cartPoint z (-y)) := by
      simpa only [neg_neg] using hF z (-y) hp

    refine ⟨x,⟨hx.1,
      (heq x).trans hx.2⟩,?_⟩

    intro z hz

    exact huniq z ⟨hz.1,
      (heq z).symm.trans hz.2⟩

  · intro t ht

    obtain ⟨hx,hy,hzero⟩ := hγ t ht

    have hp : 0 < (Γ t).im := by
      linarith [hy.1,hδb]

    have hs : (Γ t).im ∈ Ioo (-b) b :=
      ⟨by linarith,hy.2⟩

    have hz :
        F (γ t) = F (Γ t) := by
      change
        (rightLocalPhase a b u h R lam ε
          (conj (Γ t))).re = _
      rw [rightLocalPhase_conj
        hu hb hs hp.ne',
        Complex.conj_re]

    change
      (γ t).re ∈ Ioo a (a+δ) ∧
      (γ t).im ∈ Ioo (-b) (-b+δ) ∧
      F (γ t) = 0

    rw [(hcoord t).1,(hcoord t).2,hz]

    exact ⟨hx,
      ⟨by linarith [hy.2],
        by linarith [hy.1]⟩,
      hzero⟩

  · intro t ht x hx

    obtain ⟨_,hy,_⟩ := hγ t ht

    have hp : (Γ t).im ∈ Ioo 0 b :=
      ⟨by linarith [hy.1,hδb],hy.2⟩

    change
      F (cartPoint x (γ t).im) = 0 ↔
        x = (γ t).re

    rw [(hcoord t).1,(hcoord t).2,
      hF x (Γ t).im hp]

    exact hident t ht x hx

/-! Orientation and branch-period bookkeeping. -/

def sideDet (τ n : ℂ) : ℝ :=
  τ.re*n.im-τ.im*n.re

/-- Reflection reverses left and right when
the original parameter orientation is kept. -/
theorem reflected_side (τ n : ℂ) :
    sideDet (conj τ) (conj n) =
      -sideDet τ n := by
  simp [sideDet] <;> ring

/-- Restoring the upward orientation
reverses the side labels a second time. -/
theorem reflected_reoriented_side (τ n : ℂ) :
    sideDet (-conj τ) (conj n) =
      sideDet τ n := by
  simp [sideDet] <;> ring

/-- Conditional global phase normalization.
The two local/global identifications are
the only additional inputs. -/
theorem global_phase_conj_of_period
    {φ F : ℂ → ℂ} {w C : ℂ}
    (href : F (conj w) = conj (F w))
    (hC : conj C = -C)
    (hupper : φ w = F w+C)
    (hlower : φ (conj w) = F (conj w)) :
    φ (conj w) = conj (φ w)+C := by
  rw [hlower,href,hupper,map_add,hC]
  ring

#print axioms stripRoot_conj
#print axioms rootSheet_im_ne_zero
#print axioms localG_conj
#print axioms phaseWithRoot_neg
#print axioms rightLocalPhase_conj
#print axioms endpoint_lower_ray_eq_phase_graph
#print axioms reflected_side
#print axioms reflected_reoriented_side
#print axioms global_phase_conj_of_period

end

end Nuttall.DeficitI.LowerEndpointGraph

