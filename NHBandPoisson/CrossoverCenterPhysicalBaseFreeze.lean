module

public import NHBandPoisson.CrossoverPhysicalBaseLimit
public import NHBandPoisson.CrossoverCenterAngularConjugationError

/-! The actual centered inverse freezes to the flat inverse on charts
with shrinking positive, radial and compact steps. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "J[" l "]" => Fin (l+1)
local notation "X[" l "]" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

set_option maxHeartbeats 4300000 in
theorem exists_crossoverCenterPhysicalBase_entry_envelope_of_small_steps
    (l : ℕ→ℕ) (x : ∀ n,X[l n]) (y : ∀ n,J[l n]→U) (R : ∀ n,J[l n]→M)
    (s : ℕ→ℝ) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ n,0≤s n)
    (hSmall : ∀ᶠ n in atTop,∀ i,
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n) i)≤s n ∧
      ‖R n i-1‖≤s n ∧ ‖(y n (finRotate (l n+1) i)).val-(y n i).val‖≤s n) :
    let G n := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward (x n))
      (ginibrePhysicalFrameForward (x n)) (R n) (y n) 0
    let F₀ n := ginibreRingGaugedAugmentedFlat (l n) (k+1) 0
    ∃ η : ℕ→ℝ,Tendsto η atTop (𝓝 0) ∧
      ∀ n,0≤η n ∧ ∀ i j,‖(G n-F₀ n) i j‖≤η n := by
  intro G F₀
  let g n := ginibrePhysicalFrameBackward (x n)
  let h n := ginibrePhysicalFrameForward (x n)
  let η n := @norm _ Matrix.seminormedAddCommGroup.toNorm (G n-F₀ n)
  have hη (n : ℕ) (i j : (J[l n]×P)⊕(J[l n]×P)) : ‖(G n-F₀ n) i j‖≤η n :=
    Matrix.norm_entry_le_entrywise_sup_norm (G n-F₀ n)
  have hnonneg (n : ℕ) : 0≤η n :=
    (norm_nonneg _).trans (hη n (.inl (0,0,0)) (.inl (0,0,0)))
  have hlim : Tendsto η atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨d,hd,hEntry⟩ := exists_ginibreRingGaugedAugmented_entry_near (k+1) (Nat.succ_pos k)
      (half_pos hε)
    have hCut : 0<min (1/8) (d/8) := lt_min (by norm_num) (by positivity)
    filter_upwards [hSmall,hs.eventually_le_const hCut] with n hn hsn
    have hd₁ : s n≤1/8 := hsn.trans (min_le_left _ _)
    have hd₂ : s n≤d/8 := hsn.trans (min_le_right _ _)
    have hNorm (i : J[l n]) := ginibreRingClosedFrame_local_size (x n)
      (fun j ↦ (hn j).1.trans hd₁) i
    have hg (i : J[l n]) : ‖g n i-1‖≤d := by
      have hB := (hNorm i).1.trans (mul_le_mul_of_nonneg_left
        (hn ((finRotate (l n+1)).symm i)).1 (by norm_num))
      exact hB.trans (by linarith only [hd₂])
    have hh (i : J[l n]) : ‖h n i-1‖≤d := by
      have hF := (hNorm i).2.trans (mul_le_mul_of_nonneg_left (hn i).1 (by norm_num))
      exact hF.trans (by linarith only [hd₂,hd])
    have hr (i : J[l n]) : ‖R n i-((1-‖(0:ℂ)‖^2:ℝ):ℂ) • 1‖≤d := by
      simpa only [norm_zero,zero_pow (by decide : 2≠0),sub_zero,Complex.ofReal_one,one_smul] using
        (hn i).2.1.trans (show s n≤d by linarith only [hd₂,hd])
    have hy (i j : J[l n]) (hij : cyclicBlockDistance i j≤1) :
        ‖ginibreRingRelativeUnitary (y n) i j-1‖≤d := by
      have hEq : ‖ginibreRingRelativeUnitary (y n) i j-1‖=‖(y n i).val-(y n j).val‖ := by
        change ‖(y n i).val*(y n j).valᴴ-1‖=_
        rw [← complexUnitary_mul_conjTranspose (y n j),← Matrix.sub_mul]
        exact CStarRing.norm_mul_coe_unitary ((y n i).val-(y n j).val) ((y n j)⁻¹)
      rw [hEq]
      have hStep := norm_sub_le_cyclicBlockDistance_mul_of_neighbor (fun i ↦ (y n i).val)
        (s n) (fun i ↦ (hn i).2.2) i j
      have hLag : (cyclicBlockDistance i j:ℝ)≤1 := by exact_mod_cast hij
      have hB : s n*(cyclicBlockDistance i j:ℝ)≤s n :=
        (mul_le_mul_of_nonneg_left hLag (hs₀ n)).trans_eq (mul_one _)
      exact hStep.trans (hB.trans (by linarith only [hd₂,hd]))
    have hD := hEntry (l n) 0 (by simp) (g n) (h n) (R n) (y n) hg hh hr hy
    have hη' : η n≤ε/2 := (Matrix.norm_le_iff (half_pos hε).le).mpr hD
    rw [dist_zero_right,Real.norm_of_nonneg (hnonneg n)]
    exact hη'.trans_lt (half_lt_self hε)
  exact ⟨η,hlim,fun n ↦ ⟨hnonneg n,hη n⟩⟩

set_option maxHeartbeats 4300000 in
theorem exists_crossoverCenterPhysicalBase_inverse_freeze_of_small_steps
    (l : ℕ→ℕ) (x : ∀ n,X[l n]) (y : ∀ n,J[l n]→U) (R : ∀ n,J[l n]→M)
    (s : ℕ→ℝ) (hs : Tendsto s atTop (𝓝 0)) (hs₀ : ∀ n,0≤s n)
    (hSmall : ∀ᶠ n in atTop,∀ i,
      ginibreFrameCoordinateSize (ginibreFrameClosedTangentField (x n) i)≤s n ∧
      ‖R n i-1‖≤s n ∧ ‖(y n (finRotate (l n+1) i)).val-(y n i).val‖≤s n) :
    let G n := ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward (x n))
      (ginibrePhysicalFrameForward (x n)) (R n) (y n) 0
    let F₀ n := ginibreRingGaugedAugmentedFlat (l n) (k+1) 0
    ∃ K>0,(∀ᶠ n in atTop,IsUnit (G n).det ∧ ‖(G n)⁻¹‖≤K) ∧
      Tendsto (fun n ↦ ‖(G n)⁻¹-(F₀ n)⁻¹‖) atTop (𝓝 0) := by
  intro G F₀
  obtain ⟨η,hη,hBounds⟩ := exists_crossoverCenterPhysicalBase_entry_envelope_of_small_steps l x y R s hs hs₀ hSmall
  exact exists_crossoverPhysicalBase_inverse_freeze l (fun _ ↦ 0) zero_lt_one
    (fun _ ↦ by simp) (fun n ↦ ginibrePhysicalFrameBackward (x n)) (fun n ↦ ginibrePhysicalFrameForward (x n))
    R y η hη (.of_forall fun n ↦ (hBounds n).1) (.of_forall fun n ↦ (hBounds n).2)

end NHBandPoisson
