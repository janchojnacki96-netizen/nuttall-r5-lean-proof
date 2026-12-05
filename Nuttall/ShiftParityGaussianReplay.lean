import Nuttall.ShiftGaussianBin
import Nuttall.ShiftParityGaussian
import Nuttall.FiniteScalarNormGeometry

namespace Nuttall

/-- Twice the clipped central size for a layer whose upper distance
from the diagonal center is `t2/2`. -/
def parityLayerSizeTwice (M t2 : ℕ) : ℕ := 2*M-2*t2-t2^2

/-- Round down the product of two certified lower bounds to a Gaussian bin. -/
def parityLayerBinIndex (H j M t2 : ℕ) : ℕ :=
  (64*parityLayerSizeTwice M t2*scalarNormBinProduct H j)/(2*H^4)

/-- The layer Gaussian bin can be picked entirely in integer arithmetic.
Using a smaller dimension and a larger distance preserves the bound. -/
theorem parityLayerGaussianBin_sound {H j L T M h p a : ℕ} {d : ℝ}
    (hH : 0 < H) (hj : j < H)
    (hlo : (j:ℝ)/(H:ℝ) ≤ d) (hhi : d ≤ ((j:ℝ)+1)/(H:ℝ))
    (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hL : L ≤ M) (hT : h+2*p+4*a ≤ T) :
    shiftAngularGaussianMean (parityLayerGaussianParameter M h p a d) ≤
      parityGaussianBinUpper (parityLayerBinIndex H j L T) := by
  apply shiftAngularGaussianMean_le_binUpper
  let t : ℝ := (h:ℝ)/2+p+2*a
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hTR : 2*t ≤ (T:ℝ) := by
    have HTR : (h:ℝ)+2*p+4*a ≤ T := by exact_mod_cast hT
    dsimp [t]
    linarith only [HTR]
  have hdim : (L:ℝ) ≤ M := by exact_mod_cast hL
  have hv : (parityLayerSizeTwice L T:ℝ) / 2 ≤ max 0 ((M:ℝ)-2*t-2*t^2) := by
    by_cases hz : 2*T+T^2 ≤ 2*L
    · have h' : (parityLayerSizeTwice L T:ℝ) = 2*(L:ℝ)-2*T-(T:ℝ)^2 := by
        unfold parityLayerSizeTwice
        rw [← Nat.sub_add_eq, Nat.cast_sub hz]
        push_cast
        ring
      rw [h']
      apply le_trans _ (le_max_right _ _)
      nlinarith only [hTR, hdim, pow_le_pow_left₀ (by positivity : 0 ≤ 2*t) hTR 2]
    · have hz' : parityLayerSizeTwice L T = 0 := by
        unfold parityLayerSizeTwice
        omega
      simp only [hz', Nat.cast_zero, zero_div]
      exact le_max_left _ _
  have hprod := scalarNormBinProduct_bound hH hj hlo hhi
  rw [← scalarCosineProduct_sq_eq hd hd₁] at hprod
  have hround : parityLayerBinIndex H j L T * (2*H^4) ≤
      64*parityLayerSizeTwice L T*scalarNormBinProduct H j :=
    Nat.div_mul_le_self _ _
  have hroundR : (parityLayerBinIndex H j L T:ℝ) * (2*(H:ℝ)^4) ≤
      64*(parityLayerSizeTwice L T:ℝ)*(scalarNormBinProduct H j:ℝ) := by
    exact_mod_cast hround
  have hpos : 0 < (H:ℝ) := by exact_mod_cast hH
  change _ ≤ max 0 ((M:ℝ)-2*t-2*t^2) * (shiftCosine d*d)^2
  calc
    _ ≤ ((parityLayerSizeTwice L T:ℝ)/2) * ((scalarNormBinProduct H j:ℝ)/(H:ℝ)^4) := by
      have HR := (le_div_iff₀ (by positivity : 0 < 2*(H:ℝ)^4)).2 hroundR
      refine (div_le_div_of_nonneg_right HR (by norm_num : (0:ℝ) ≤ 64)).trans_eq ?_
      field_simp [hpos.ne']
    _ ≤ _ := mul_le_mul hv hprod (by positivity) (le_max_left _ _)

/-- Within a deficit bucket, each parity can be reindexed by at most
four starting distances. The difference is an exact layer offset. -/
theorem parityLayer_exists_bucket_offset {start lower : ℕ} (h : lower ≤ start) :
    ∃ r e : ℕ, lower ≤ r ∧ r < lower+4 ∧ start = r+4*e := by
  refine ⟨lower+(start-lower)%4,(start-lower)/4,by omega,by omega,?_⟩
  omega

#print axioms parityLayerGaussianBin_sound
#print axioms parityLayer_exists_bucket_offset

end Nuttall
