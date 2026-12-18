import Nuttall.DeficitICauchyPhysicalClosedBandFaceWeightedFlux
import Mathlib.Topology.ExtendFrom

namespace Nuttall.DeficitI
open Complex Set Filter TruncatedDeformation
open scoped Topology
noncomputable section

/-- The true closed strip is approached from its own open interior,
even at the four corners of a strictly trimmed band. The coordinates
are the original neighboring graph functions. -/
theorem physical_closed_band_face_subset_closure
    {n : ℕ} (x : Fin (n+1)→ℝ→ℝ) {a b : ℝ} (hab : a<b) (i : Fin n)
    (hL : ContinuousOn (x i.castSucc) (Icc a b))
    (hR : ContinuousOn (x i.succ) (Icc a b))
    (hWidth : ∀ y∈Icc a b, x i.castSucc y < x i.succ y) :
    physicalClosedHorizontalStripFace x a b i ⊆ closure (physicalHorizontalStripFace x a b i) := by
  let L := x i.castSucc
  let R := x i.succ
  let J : Set (ℝ×ℝ) := Icc (0:ℝ) 1 ×ˢ Icc a b
  let U : Set (ℝ×ℝ) := Ioo (0:ℝ) 1 ×ˢ Ioo a b
  let X : (ℝ×ℝ)→ℝ := fun q => L q.2+q.1*(R q.2-L q.2)
  let Z : (ℝ×ℝ)→ℂ := fun q => cartPoint (X q) q.2
  have hLU : ContinuousOn (fun q : ℝ×ℝ => L q.2) J :=
    hL.comp continuous_snd.continuousOn (fun _ h => h.2)
  have hRU : ContinuousOn (fun q : ℝ×ℝ => R q.2) J :=
    hR.comp continuous_snd.continuousOn (fun _ h => h.2)
  have hX : ContinuousOn X J := hLU.add (continuous_fst.continuousOn.mul (hRU.sub hLU))
  have hZ : ContinuousOn Z J := by
    unfold Z cartPoint
    have hSnd : ContinuousOn (fun q : ℝ×ℝ => (q.2:ℂ)) J :=
      (Complex.continuous_ofReal.comp continuous_snd).continuousOn
    exact (Complex.continuous_ofReal.comp_continuousOn hX).add
      ((continuousOn_const (c:=I)).mul hSnd)
  have hUJ : U⊆J := fun _ h => ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩
  have hCl : closure U=J := by
    unfold U J
    rw [closure_prod_eq,closure_Ioo (by norm_num : (0:ℝ)≠1),closure_Ioo hab.ne]
  have hm : MapsTo Z U (physicalHorizontalStripFace x a b i) := by
    intro q hq
    have hd : 0<R q.2-L q.2 := sub_pos.mpr (hWidth q.2 (Ioo_subset_Icc_self hq.2))
    have hLeft := mul_pos hq.1.1 hd
    have hRight := mul_lt_mul_of_pos_right hq.1.2 hd
    have hXr : L q.2<X q ∧ X q<R q.2 := by
      change L q.2<L q.2+q.1*(R q.2-L q.2) ∧ L q.2+q.1*(R q.2-L q.2)<R q.2
      rw [one_mul] at hRight
      exact ⟨by linarith only [hLeft],by linarith only [hRight]⟩
    change (Z q).im ∈ Ioo a b ∧ L (Z q).im < (Z q).re ∧ (Z q).re < R (Z q).im
    simpa only [Z,cartPoint_re,cartPoint_im] using And.intro hq.2 hXr
  intro z hz
  let t := (z.re-L z.im)/(R z.im-L z.im)
  have hd : 0<R z.im-L z.im := sub_pos.mpr (hWidth z.im hz.1)
  have ht : t∈Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hz.2.1) hd.le,(div_le_iff₀ hd).mpr ?_⟩
    rw [one_mul]
    exact sub_le_sub_right hz.2.2 _
  have hu : (t,z.im)∈J := ⟨ht,hz.1⟩
  have huc : (t,z.im)∈closure U := hCl.symm ▸ hu
  have hface := ((hZ _ hu).mono hUJ).mem_closure huc hm
  have hEq : Z (t,z.im)=z := by
    apply Complex.ext
    · rw [show (Z (t,z.im)).re=X (t,z.im) from cartPoint_re _ _]
      change L z.im + t*(R z.im-L z.im)=z.re
      rw [show t*(R z.im-L z.im)=z.re-L z.im from div_mul_cancel₀ _ hd.ne']
      ring
    · exact cartPoint_im _ _
  simpa only [hEq] using hface

/-- Bank receipts are full filters from the same strict face,
including its interior at ordinary points. Once supplied, the
literal H branch has a continuous extension across its own four
trimmed banks. Distinct true neighboring faces may have different
extensions; this lemma does not erase any physical jump. -/
theorem physical_closed_band_face_continuous_completion
    {n : ℕ} (x : Fin (n+1)→ℝ→ℝ) {a b : ℝ} (hab : a<b) (i : Fin n)
    (hL : ContinuousOn (x i.castSucc) (Icc a b))
    (hR : ContinuousOn (x i.succ) (Icc a b))
    (hWidth : ∀ y∈Icc a b, x i.castSucc y < x i.succ y)
    (H : ℂ→ℂ) (hH : ContinuousOn H (physicalHorizontalStripFace x a b i))
    (hTrace : ∀ z∈physicalClosedHorizontalStripFace x a b i,
      ∃ v, Tendsto H (𝓝[physicalHorizontalStripFace x a b i] z) (𝓝 v)) :
    ContinuousOn (extendFrom (physicalHorizontalStripFace x a b i) H)
      (physicalClosedHorizontalStripFace x a b i) ∧
      EqOn (extendFrom (physicalHorizontalStripFace x a b i) H) H
        (physicalHorizontalStripFace x a b i) := by
  have hCl := physical_closed_band_face_subset_closure x hab i hL hR hWidth
  refine ⟨continuousOn_extendFrom hCl hTrace,?_⟩
  exact extendFrom_extends hH

end
end Nuttall.DeficitI

#print axioms Nuttall.DeficitI.physical_closed_band_face_subset_closure
#print axioms Nuttall.DeficitI.physical_closed_band_face_continuous_completion
