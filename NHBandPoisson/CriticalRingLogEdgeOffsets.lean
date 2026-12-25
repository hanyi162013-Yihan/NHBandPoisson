module

public import NHBandPoisson.CriticalRingEigenlineLogEdgeVector

/-! Fixed offsets along the ring have the Gaussian covariance
`(3 sqrt(3)/2) (sqrt(3)-2)^distance`. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

def nearOriginRingMicroscopicCovariance {ι : Type*} (d : ι → ℕ) : Matrix ι ι ℝ :=
  fun i j ↦ nearOriginRingMicroscopicVariance*
    quadraticRingZeroGreenRoot^(d i-d j+(d j-d i))

theorem quadraticRingZeroCoordinateDirection_eq_of_complement
    {k : ℕ} (hk : 1 ≤ k) (a b : Fin (k+1)) (h : a.val = k+1-b.val) :
    (quadraticRingZeroCoordinateDirection k hk).val a =
      (quadraticRingZeroCoordinateDirection k hk).val b := by
  have h' : k+1-a.val = b.val := by have := b.isLt; omega
  unfold quadraticRingZeroCoordinateDirection
  simp only [quadraticRingZeroGreen,quadraticRingZeroGreenSum]
  rw [h',h,add_comm (quadraticRingZeroGreenRoot^(k+1-b.val)) (quadraticRingZeroGreenRoot^b.val)]

set_option maxHeartbeats 6500000 in
theorem tendsto_quadraticRingZeroCoordinateDirection_between_fixed_offsets
    {k : ℕ → ℕ} (hk : ∀ n, 1 ≤ k n) (hK : Tendsto k atTop atTop)
    (b : ∀ n, Fin (k n+1)) (a c : ℕ) :
    Tendsto (fun n ↦ (quadraticRingZeroCoordinateDirection (k n) (hk n)).val
      ((b n+(Fin.ofNat (k n+1) (c)))-(b n+(Fin.ofNat (k n+1) (a))))) atTop
      (𝓝 (nearOriginRingMicroscopicVariance*quadraticRingZeroGreenRoot^(a-c+(c-a)))) := by
  have hLen : Tendsto (fun n ↦ k n+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK
  have hLarge : ∀ᶠ n in atTop, max a c < k n+1 :=
    hLen.eventually_gt_atTop _
  have hCast (n : ℕ) (h : max a c < k n+1) :
      (Fin.ofNat (k n+1) (a)).val = a ∧ (Fin.ofNat (k n+1) (c)).val = c :=
    ⟨Nat.mod_eq_of_lt ((le_max_left _ _).trans_lt h),Nat.mod_eq_of_lt ((le_max_right _ _).trans_lt h)⟩
  have hDif (n : ℕ) : (b n+(Fin.ofNat (k n+1) (c)))-(b n+(Fin.ofNat (k n+1) (a))) =
      (Fin.ofNat (k n+1) (c))-(Fin.ofNat (k n+1) (a)) := by abel
  by_cases hac : a ≤ c
  · let j (n : ℕ) : Fin (k n+1) := (Fin.ofNat (k n+1) (c))-(Fin.ofNat (k n+1) (a))
    have hj : ∀ᶠ n in atTop, (j n).val = c-a := by
      filter_upwards [hLarge] with n hn
      obtain ⟨ha,hc⟩ := hCast n hn
      have hle : (Fin.ofNat (k n+1) (a)) ≤ (Fin.ofNat (k n+1) (c)) := by
        change (Fin.ofNat (k n+1) (a)).val ≤ (Fin.ofNat (k n+1) (c)).val
        rwa [ha,hc]
      simp only [j,Fin.sub_val_of_le hle,ha,hc]
    have h := tendsto_quadraticRingZeroCoordinateDirection_at_offset hk hK j (c-a) hj
    rw [Nat.sub_eq_zero_of_le hac,zero_add]
    exact h.congr fun n ↦ by rw [hDif]
  · have hca : c < a := Nat.lt_of_not_ge hac
    let j (n : ℕ) : Fin (k n+1) := Fin.ofNat (k n+1) (a-c)
    have hj : ∀ᶠ n in atTop, (j n).val = a-c := by
      filter_upwards [hLarge] with n hn
      exact Nat.mod_eq_of_lt ((Nat.sub_le a c).trans_lt ((le_max_left _ _).trans_lt hn))
    have h := tendsto_quadraticRingZeroCoordinateDirection_at_offset hk hK j (a-c) hj
    rw [Nat.sub_eq_zero_of_le hca.le,add_zero]
    refine h.congr' ?_
    filter_upwards [hLarge,hj] with n hn hjn
    obtain ⟨ha,hc⟩ := hCast n hn
    have hle : ¬ (Fin.ofNat (k n+1) (a)) ≤ (Fin.ofNat (k n+1) (c)) := by
      change ¬ (Fin.ofNat (k n+1) (a)).val ≤ (Fin.ofNat (k n+1) (c)).val
      rwa [ha,hc]
    rw [hDif]
    symm
    apply quadraticRingZeroCoordinateDirection_eq_of_complement
    rw [hjn]
    have hx := Fin.intCast_val_sub_eq_sub_add_ite (Fin.ofNat (k n+1) (c)) (Fin.ofNat (k n+1) (a))
    rw [ha,hc,ite_eq_right hle] at hx
    have hA := (le_max_left a c).trans_lt hn
    omega

theorem tendsto_rightEigenlineScaledLogEdgeVector_near_origin
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m k : ℕ → ℕ) (z : ℕ → ℂ) (hk : ∀ n, 4 ≤ k n+1)
    (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    (hBulk : ∀ n, ‖z n‖^2 ≤ 1-(1/2:ℝ))
    {A₀ A : ℝ} (hA₀ : 0 < A₀)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (hEnergy : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*‖z n‖^2) atTop (𝓝 0))
    (b : ∀ n, Fin (k n+1)) (d : ι → ℕ) :
    (nearOriginRingMicroscopicCovariance d).PosSemidef ∧
    Tendsto (fun n ↦ (rightEigenlineIncrementLaw (m n) (k n) (hk n) (z n)).map
      (ringScaledLogIncrementVector ((m n+2:ℕ):ℝ) (fun i ↦ b n+(Fin.ofNat (k n+1) (d i))))) atTop
        (𝓝 (centeredMultivariateGaussianProbability (nearOriginRingMicroscopicCovariance d))) :=
  tendsto_rightEigenlineScaledLogEdgeVector_near_origin_of_referenceLimit
    m k z hk hK hWidth hBulk hA₀ hLower hUpper hEnergy _ _ (fun i j ↦
      tendsto_quadraticRingZeroCoordinateDirection_between_fixed_offsets
        (fun n ↦ by have := hk n; omega) hK b (d i) (d j))

end NHBandPoisson
