import Nuttall.DeficitIICDPhysicalSzegoLittleO
import Nuttall.DeficitIICDPhysicalSaddleRootCap
import Nuttall.DeficitIIPhysicalJointNeighborhood

namespace Nuttall.DeficitII
open Complex Set Filter Metric Nuttall.DeficitI TruncatedDeformation CurvedRoot
open SzegoLocalTubeBound SzegoRegularizedTrace
open scoped Topology ComplexConjugate
noncomputable section
set_option autoImplicit false

/-- Derive the root cap for the value replacement at the actual pair
from the same stationary point and uniform physical chart. No
additional bound on either curved-root value is assumed. -/
theorem eventually_c216_physical_szego_pair_littleO_of_stationarity
    (t₀ M B δ Lχ η : ℝ)
    (hM : 0 ≤ M) (hB : 0 < B) (hδ : 0 < δ)
    (hLχ : 0 ≤ Lχ) (hη : 0 < η) :
    ∀ᶠ q : ℕ in atTop,
      ∀ (hq : 0 < q) (e lam : ℝ),
      let e₀ := tempoPhysicalEps q hq t₀
      let d := 4*(q:ℝ)*e
      |e-e₀| ≤ (M+1)*e₀^3 →
      |lam-(1+e₀*tempoA16CentralU e₀)| ≤ 10/(q:ℝ) →
      ∀ (S : TempoA16Saddle e lam) (z : ℂ),
        (7/16:ℝ)*‖z‖ ≤ ‖((B*e:ℝ):ℂ)‖ →
        z*tempoSaddleH S.a S.b S.u S.h S.R e (z^2) = ((B*e:ℝ):ℂ) →
        ∀ {χ χ' : ℝ → ℝ},
          144 ≤ d*δ →
          ContinuousOn χ (Icc (-S.b) S.b) →
          (∀ y ∈ Ioo (-S.b) S.b, S.a < χ y) →
          ContinuousOn χ' (Ioo (-S.b) S.b) →
          (∀ y ∈ Ioo (-S.b) S.b, |χ' y| ≤ Lχ) →
          (∀ y ∈ Icc (-S.b) S.b, δ ≤ ‖cartPoint (χ y) y‖ ∧
            -‖cartPoint (χ y) y‖/2 ≤ χ y) →
          let w := c18W S.a S.b z
          let E := szegoExponent S.a S.b χ χ' (firstModeLog d)
          let E₀ := szegoExponent S.a S.b χ χ' (fun v => (7/4:ℂ)*Complex.log v)
          ∀ x : ℂ, x=w ∨ x=conj w →
            ‖E x-E₀ x‖ < η*e₀^2 := by
  let K := 16*B/7
  let J := K*(11+K^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  filter_upwards [
    eventually_c215_physical_szego_pair_littleO t₀ M B δ Lχ J η hM hB hδ hLχ hJ hη,
    eventually_d25_physical_joint_ball t₀ M B 1 hM hB zero_lt_one,
    eventually_c211_physical_saddle_height_pair t₀ M B hM hB] with q H₁ H₂ H₃
  intro hq e lam e₀ d hWin hRank S z hz hstat χ χ' hLarge hcont hχ hc hder hsource w E E₀ x hx
  obtain ⟨he,he₁,_,hAll⟩ := H₂ hq e lam hWin hRank
  obtain ⟨_,hball,_⟩ := hAll S z hz
  change (c18Params S.a S.b S.u S.h S.R e,z) ∈ ball tempoJointBase (1:ℝ) at hball
  rw [mem_ball,Prod.dist_eq] at hball
  have hparam : dist (c18Params S.a S.b S.u S.h S.R e) tempoJointBase.1 < 1 :=
    (le_max_left _ _).trans_lt hball
  have hcoord := (dist_pi_lt_iff (zero_lt_one : (0:ℝ)<1)).mp hparam (6:Fin 7)
  have hsqrt : |Real.sqrt (2*S.b)-2| < 1 := by
    change dist ((Real.sqrt (2*S.b):ℝ):ℂ) (2:ℂ) < 1 at hcoord
    have H : dist ((Real.sqrt (2*S.b):ℝ):ℂ) ((2:ℝ):ℂ) < 1 := hcoord
    rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq] at H
    exact H
  have hsq := Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) S.b_pos.le)
  have hb : S.b ≤ 5 := by
    have hu : Real.sqrt (2*S.b) ≤ 3 := by linarith only [(abs_lt.mp hsqrt).2]
    have hn := Real.sqrt_nonneg (2*S.b)
    have hh := pow_le_pow_left₀ hn hu 2
    nlinarith only [hsq,hh]
  have hSize : ‖z‖ ≤ K*e := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hB he)] at hz
    dsimp [K]
    linarith only [hz]
  obtain ⟨hr,hw,_⟩ := H₃ hq e lam hWin hRank S z hz hstat
  have hg : S.b < |(c18W S.a S.b z).im| := by linarith only [hr,hw]
  have hroot := c214_physical_saddle_root_cap (χ:=χ) z S.b_pos hb he.le he₁ hK hSize hg x hx
  have hroot' : ‖curvedRoot S.a S.b χ x‖ ≤ J := by
    apply hroot.trans
    have hk : K*e ≤ K := by nlinarith only [mul_nonneg hK (sub_nonneg.mpr he₁)]
    dsimp [J]
    calc
      _ ≤ K*(2*(5:ℝ)+K^2+1) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      _ = _ := by ring
  exact H₁ hq e lam hWin hRank S z hz hstat hLarge hcont hχ hc hder hsource x hx hroot'

end
end Nuttall.DeficitII
