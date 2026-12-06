import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Order
import Mathlib.Topology.Algebra.InfiniteSum.Group

namespace Nuttall

open Complex Filter Set
open scoped BigOperators Topology

/-- The absolutely summable linear product is entire, using the
locally uniform limit over the directed system of all finite subsets. -/
theorem differentiable_tprod_linear_of_summable_norm {ι : Type*}
    (c : ι → ℂ) (hc : Summable (fun i => ‖c i‖)) :
    Differentiable ℂ (fun z : ℂ => ∏' i,(1+c i*z)) := by
  classical
  have H : TendstoLocallyUniformlyOn (fun s : Finset ι => fun z : ℂ => ∏ i ∈ s,(1+c i*z))
      (fun z : ℂ => ∏' i,(1+c i*z)) atTop univ := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn (id : ℂ → ℂ) K)
    have hu : Summable (fun i => ‖c i‖*R) := hc.mul_right R
    have hb : ∀ᶠ i in cofinite, ∀ z ∈ K, ‖c i*z‖≤‖c i‖*R :=
      Eventually.of_forall (fun i z hz => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hR z hz) (norm_nonneg _))
    exact (hu.hasProdUniformlyOn_one_add hK hb (fun _ => by fun_prop)).tendstoUniformlyOn
  rw [← differentiableOn_univ]
  exact H.differentiableOn (Eventually.of_forall (fun _ => by fun_prop)) isOpen_univ

private theorem summable_norm_div_of_summable_inv {ι : Type*} (w : ι → ℂ)
    (hs : Summable (fun i => ‖(w i)⁻¹‖)) (z : ℂ) :
    Summable (fun i => ‖z/w i‖) := by
  have he (i : ι) : ‖z/w i‖ = ‖z‖*‖(w i)⁻¹‖ := by rw [div_eq_mul_inv,norm_mul]
  simpa only [he] using hs.mul_left ‖z‖

/-- At any proposed root, a finite family of matching factors
contributes one vanishing order per tag. The complementary product
is analytic and does not vanish there, by absolute summability. -/
theorem analyticOrderAt_tprod_linear_eq_tagCard {ι : Type*}
    (w : ι → ℂ) (hw : ∀ i, w i≠0) (hs : Summable (fun i => ‖(w i)⁻¹‖))
    (a : ℂ) (S : Finset ι) (hS : ∀ i, i∈S ↔ w i=a) :
    analyticOrderAt (fun z : ℂ => ∏' i,(1-z/w i)) a = S.card := by
  classical
  let P : ℂ → ℂ := fun z => ∏' i,(1-z/w i)
  let Q : ℂ → ℂ := fun z => ∏' i : {i // i∉S},(1-z/w i.val)
  have hInv : Summable (fun i : {i // i∉S} => ‖(w i.val)⁻¹‖) :=
    hs.subtype (fun i => i∉S)
  have hFarS (z : ℂ) : Summable (fun i : {i // i∉S} => ‖z/w i.val‖) :=
    (summable_norm_div_of_summable_inv w hs z).subtype (fun i => i∉S)
  have hsc : Summable (fun i : {i // i∉S} => ‖(-(w i.val)⁻¹:ℂ)‖) := by
    simpa only [norm_neg] using hInv
  have hQD : Differentiable ℂ Q := by
    have H : Q = fun z : ℂ => ∏' i : {i // i∉S}, (1+(-(w i.val)⁻¹)*z) := by
      funext z
      dsimp only [Q]
      apply tprod_congr
      intro i
      rw [div_eq_mul_inv]
      ring
    rw [H]
    exact differentiable_tprod_linear_of_summable_norm
      (fun i : {i // i∉S} => -(w i.val)⁻¹) hsc
  have hQN : Q a≠0 := by
    have H := tprod_one_add_ne_zero_of_summable
      (f:=fun i : {i // i∉S} => -(a/w i.val)) (fun i => by
        rw [← sub_eq_add_neg]
        intro hi
        have h := (sub_eq_zero.mp hi).symm
        have H := (div_eq_iff (hw i.val)).mp h
        exact i.property ((hS i.val).mpr (by simpa only [one_mul] using H.symm)))
      (by simpa only [norm_neg] using hFarS a)
    simpa only [Q,sub_eq_add_neg] using H
  have hP : P = fun z => (1-z/a)^S.card*Q z := by
    funext z
    have hNear : HasProd (fun i : (S : Set ι) => 1-z/w i.val)
        (∏ i ∈ S,(1-z/w i)) := by
      rw [← S.tprod_subtype' (fun i => 1-z/w i)]
      exact (hasProd_fintype (fun i : (S : Set ι) => 1-z/w i.val)).multipliable.hasProd
    have hFar : Multipliable (fun i : {i // i∉S} => 1-z/w i.val) := by
      simpa only [sub_eq_add_neg] using
        (multipliable_one_add_of_summable
          (f:=fun i : {i // i∉S} => -(z/w i.val)) (by simpa only [norm_neg] using hFarS z))
    have hFar' : HasProd (fun i : ((S : Set ι)ᶜ : Set ι) => 1-z/w i.val) (Q z) :=
      hFar.hasProd
    have hAll : HasProd (fun i : ι => 1-z/w i) ((∏ i ∈ S,(1-z/w i))*Q z) :=
      HasProd.mul_compl (s:=(S : Set ι)) hNear hFar'
    rw [show P z = (∏ i ∈ S,(1-z/w i))*Q z from hAll.tprod_eq]
    congr 1
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    rw [(hS i).mp hi]
  change analyticOrderAt P a = _
  rw [hP]
  have hL : AnalyticAt ℂ (fun z : ℂ => 1-z/a) a := by fun_prop
  have hQzero := (hQD.analyticAt a).analyticOrderAt_eq_zero.mpr hQN
  have hm := analyticOrderAt_mul (hL.pow S.card) (hQD.analyticAt a)
  change analyticOrderAt (fun z => (1-z/a)^S.card * Q z) a = _ at hm
  rw [hm,hQzero,add_zero,analyticOrderAt_pow hL]
  by_cases ha : a=0
  · have hEmpty : S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hw i (((hS i).mp hi).trans ha)
    simp [hEmpty]
  · have hd : HasDerivAt (fun z : ℂ => 1-z/a) (-(1/a)) a := by
      simpa using ((hasDerivAt_id a).div_const a).const_sub (1:ℂ)
    have h₁ := hL.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (by simp [div_self ha]) (by rw [hd.deriv]; simp [ha])
    rw [h₁]
    simp

#print axioms differentiable_tprod_linear_of_summable_norm
#print axioms analyticOrderAt_tprod_linear_eq_tagCard

end Nuttall
