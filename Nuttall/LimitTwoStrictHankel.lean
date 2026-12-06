import Nuttall.LimitTwoStrictWitnesses
import Nuttall.LimitTwoCrossDetIdentity
import Nuttall.LimitTwoHankelConfluence

/-! Strictness of lower Hankel jets under weak signed sample regularity. -/
namespace Nuttall.LimitTwo

open Set Matrix

theorem signed_hankel_psi_step {N m : ℕ} (hm : N ≤ m) {a : ℝ} (ha : 0 < a)
    (hA : 0 < triangularSign N * (hankelJet N (psi m) a).det)
    (hN₁ : weakSampleSign (psi m) (triangularSign (N+1)) (N+1))
    (hN₂ : weakSampleSign (psi m) (triangularSign (N+2)) (N+2)) :
    0 < triangularSign (N+1) * (hankelJet (N+1) (psi m) a).det := by
  let f := psi m
  have hf (k : ℕ) : ContDiff ℝ k f :=
    contDiff_iff_contDiffAt.mpr fun t => (analyticAt_psi m t).contDiffAt
  have hE : 0 ≤ triangularSign (N+1) * (hankelJet (N+1) f a).det :=
    signed_hankel_nonneg_of_ordered_nodes (N+1) ha _ hf
      (fun x hx hxp => hN₁ x x hx hx hxp hxp)
  have he : 0 < a/4 := by positivity
  have hea : a/4 < a := by linarith
  refine signed_central_pos_of_monic_borders
    (hankelJet N f a) (hankelJetNext N f a) hm he hea
    (fun x y => crossPointMinor N f a (x-a) (y-a))
    (fun x y => (schurCrossJet N f a (x-a) (y-a)).det)
    hA hE ?_ ?_ ?_ ?_
  · intro x hx
    have hxl : x-a < 0 := sub_neg.mpr hx.2
    have hxp : -a/2 < x-a := by linarith [hx.1]
    simpa [show a+(x-a) = x by ring] using signed_monicJetBorder_left N hf ha hxl hxp hN₁
  · intro y hy
    have hyp : 0 < y-a := sub_pos.mpr hy.1
    simpa [show a+(y-a) = y by ring] using signed_monicJetBorder_right N hf ha hyp hN₁
  · intro x hx y hy
    exact signed_schurCrossJet N hf ha (sub_neg.mpr hx.2) (by linarith [hx.1])
      (sub_pos.mpr hy.1) hN₂
  · intro x _ y _
    have hAx := right_ne_zero_of_mul (ne_of_gt hA)
    simpa [show a+(x-a) = x by ring, show a+(y-a) = y by ring] using
      hankel_cross_det_identity N f a (x-a) (y-a) hAx

/-- All rank-p Hankel jets with p ≤ m+1 and p < r have strict sign if
the weak sign condition holds on positive increasing samples through r. -/
theorem signed_hankel_psi_of_weak_samples {m r p : ℕ} (hp : p ≤ m+1) (hpr : p < r)
    {a : ℝ} (ha : 0 < a)
    (hs : ∀ q : ℕ, 1 ≤ q → q ≤ r → weakSampleSign (psi m) (triangularSign q) q) :
    0 < triangularSign p * (hankelJet p (psi m) a).det := by
  induction p with
  | zero => simp [triangularSign]
  | succ p ih =>
    exact signed_hankel_psi_step (Nat.le_of_succ_le_succ hp) ha
      (ih (by omega) (by omega)) (hs (p+1) (by omega) (by omega))
      (hs (p+2) (by omega) (by omega))

#print axioms signed_hankel_psi_of_weak_samples

end Nuttall.LimitTwo
