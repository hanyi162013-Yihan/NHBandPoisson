module

public import NHBandPoisson.PartitionDiskRate
public import NHBandPoisson.PoissonDensityDiskCounts
public import NHBandPoisson.UnfoldedDiskGeometry
public import NHBandPoisson.LengthControlledPartition
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Apply the disk comparison at the microscopic scale. A uniform upper
bound on the collar density makes the cut error proportional to the
ratio of collar length to ordinary path length. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 950000 in
theorem exists_unfoldedDisk_cut_comparison
    {δ D R₀ c C : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hD : 0≤D) (hR₀ : 0<R₀)
    (hc : 0<c) (hC : 0≤C) :
    ∃ a>0, ∃ b>0, ∀ {W m k h : ℕ} (P : OpenPathPartition (m+3)),
      0<W → 0<k → 0<h → 2*h+2*h<m+3 →
      P.minimumLength k → 2*h≤k →
      a*(W:ℝ)*Real.log (((m+3)*W:ℕ):ℝ)≤((h-1:ℕ):ℝ) →
      ∀ {s : ℝ}, 0<s → c*(((m+3)*W:ℕ):ℝ) ≤ s^2 →
      ∀ {z : ℂ}, z∈bulk δ → ∀ (u : ℂ) (r : ℝ), 0≤r → r/s≤R₀ → (‖u‖+r)/s≤δ/8 →
      (∀ w∈bulk (δ/2), finiteOpenDensity W (2*h+2*h) w≤ENNReal.ofReal C) →
      (∀ w∈bulk (δ/2), finiteOpenDensity W (2*h) w≤ENNReal.ofReal C) →
      (∫ A : BandMatrix W (m+3),
        |configurationDiskCount (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) u r -
          configurationDiskCount (P.unfoldedRingLeafEigenvalues s z A) u r| ∂matrixLaw W (m+3)) ≤
        (8*C*Real.pi*r^2/c)*((h:ℝ)/(k:ℝ)) + b*(((m+3)*W:ℕ):ℝ)^(-D) := by
  obtain ⟨a,ha,b,hb,hCut⟩ := exists_ringPartition_diskCount_comparison
    (δ := δ/2) (by positivity) (by linarith) hD hR₀
  refine ⟨a,ha,b,hb,?_⟩
  intro W m k h P hW hk hh hh' hP hMin hScale s hs hsN z hz u r hr hr₀ hSmall hC₁ hC₂
  let ℓ := m+3
  let N : ℝ := ((ℓ*W:ℕ):ℝ)
  let q : ℝ := ((P.cutCount+1:ℕ):ℝ)
  let v := z+u/(s:ℂ)
  let R := r/s
  have hScaleDisk : closedBall v R ⊆ bulk (δ/2) :=
    unfolded_closedBall_subset_bulk hδ hδ' hs hz hSmall
  have hSphere : sphere v R ⊆ {w : ℂ | ‖w‖^2≤1-δ/2} :=
    sphere_subset_closedBall.trans hScaleDisk
  have hR : 0≤R := div_nonneg hr hs.le
  have hOpen := cutCollarExpectedDiskCount_le_of_pointwise_density hW hh v R
    (ENNReal.ofReal C) (fun w hw ↦ hC₁ w (hScaleDisk (ball_subset_closedBall hw)))
    (fun w hw ↦ hC₂ w (hScaleDisk (ball_subset_closedBall hw)))
  have hCutBound := hCut P (P.minimumLength_mono hMin hP) hW hh hh'
    hScale v R hR hr₀ hSphere
  let X (A : BandMatrix W (m+3)) := fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)
  let Y (A : BandMatrix W (m+3)) := P.unfoldedRingLeafEigenvalues s z A
  let F (A : BandMatrix W (m+3)) :=
    |configurationDiskCount (X A) u r-configurationDiskCount (Y A) u r|
  have hX : Measurable X := measurable_unfoldedRingEigenvalues s z
  have hY : Measurable Y := P.measurable_unfoldedRingLeafEigenvalues s z
  have hF : Integrable F (matrixLaw W (m+3)) :=
    ((integrable_configurationDiskCount (matrixLaw W (m+3)) hX u r).sub
      (integrable_configurationDiskCount (matrixLaw W (m+3)) hY u r)).abs
  have hF₀ : 0≤ᵐ[matrixLaw W (m+3)] F := Filter.Eventually.of_forall fun _ ↦ abs_nonneg _
  have hCounts (A : BandMatrix W (m+3)) :
      F A = |(eigenvalueCountIn A (ball v R):ℝ) -
        (P.eigenvalueCount (ball v R) (cutPeriodicWrap A):ℝ)| := by
    unfold F X Y
    rw [configurationDiskCount_unfolded_eq_eigenvalueCountIn A hs,
      P.configurationDiskCount_unfoldedRingLeaves_eq A hs]
  simp_rw [← hCounts] at hCutBound
  rw [← ofReal_integral_eq_lintegral_ofReal hF hF₀] at hCutBound
  have hVolume : volume (ball v R) = ENNReal.ofReal (Real.pi*R^2) := by
    rw [Complex.volume_ball, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hR,
      ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  let T : ℝ := q*((8*W*h:ℕ):ℝ)*C*(Real.pi*R^2)
  have hBound : ((P.cutCount+1:ℕ):ℝ≥0∞)*cutCollarExpectedDiskCount W h v R≤
      ENNReal.ofReal T := by
    refine (mul_le_mul_of_nonneg_left hOpen zero_le).trans_eq ?_
    rw [hVolume, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold T q
    ring
  have hL : 0<(ℓ:ℝ) := by unfold ℓ; positivity
  have hNR : 0<N := by unfold N; exact_mod_cast Nat.mul_pos (by unfold ℓ; omega) hW
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hqk : q*(k:ℝ)≤ℓ := by
    unfold q ℓ
    exact_mod_cast P.cutCount_mul_le_of_minimumLength hP
  have hqW : q*W≤N/k := by
    apply (le_div_iff₀ hkR).mpr
    calc
      _ = (q*k)*W := by ring
      _ ≤ (ℓ:ℝ)*W := mul_le_mul_of_nonneg_right hqk (by positivity)
      _ = N := by unfold N; push_cast; rfl
  have hRSq : R^2≤r^2/(c*N) := by
    unfold R
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hsN
  have hT : T≤(8*C*Real.pi*r^2/c)*((h:ℝ)/(k:ℝ)) := by
    calc
      T = (8*C*Real.pi*(h:ℝ))*(q*W)*R^2 := by unfold T; push_cast; ring
      _ ≤ (8*C*Real.pi*(h:ℝ))*(N/k)*(r^2/(c*N)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hqW (by positivity)) hRSq
          (sq_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hT₀ : 0≤T := by unfold T q; positivity
  have hTail₀ : 0≤b*N^(-D) := by positivity
  have hUpper :
      ENNReal.ofReal (∫ A : BandMatrix W (m+3), F A ∂matrixLaw W (m+3)) ≤
        ENNReal.ofReal (T+b*N^(-D)) := by
    refine hCutBound.trans ?_
    rw [ENNReal.ofReal_add hT₀ hTail₀]
    exact add_le_add hBound le_rfl
  have hReal : (∫ A : BandMatrix W (m+3), F A ∂matrixLaw W (m+3)) ≤ T+b*N^(-D) :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg hT₀ hTail₀)).mp hUpper
  exact hReal.trans (add_le_add hT le_rfl)


/-- Reindex the microscopic cut estimate by the full ring length. -/
theorem exists_unfoldedDisk_cut_comparison_length
    {δ D R₀ c C : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (hD : 0≤D) (hR₀ : 0<R₀)
    (hc : 0<c) (hC : 0≤C) :
    ∃ a>0, ∃ b>0, ∀ {W ℓ k h : ℕ} (P : OpenPathPartition ℓ),
      3≤ℓ → 0<W → 0<k → 0<h → 2*h+2*h<ℓ →
      P.minimumLength k → 2*h≤k →
      a*(W:ℝ)*Real.log ((ℓ*W:ℕ):ℝ)≤((h-1:ℕ):ℝ) →
      ∀ {s : ℝ}, 0<s → c*((ℓ*W:ℕ):ℝ) ≤ s^2 →
      ∀ {z : ℂ}, z∈bulk δ → ∀ (u : ℂ) (r : ℝ), 0≤r → r/s≤R₀ → (‖u‖+r)/s≤δ/8 →
      (∀ w∈bulk (δ/2), finiteOpenDensity W (2*h+2*h) w≤ENNReal.ofReal C) →
      (∀ w∈bulk (δ/2), finiteOpenDensity W (2*h) w≤ENNReal.ofReal C) →
      (∫ A : BandMatrix W ℓ,
        |configurationDiskCount (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) u r -
          configurationDiskCount (P.unfoldedRingLeafEigenvalues s z A) u r| ∂matrixLaw W ℓ) ≤
        (8*C*Real.pi*r^2/c)*((h:ℝ)/(k:ℝ)) + b*((ℓ*W:ℕ):ℝ)^(-D) := by
  obtain ⟨a,ha,b,hb,hBound⟩ := exists_unfoldedDisk_cut_comparison hδ hδ' hD hR₀ hc hC
  refine ⟨a,ha,b,hb,?_⟩
  intro W ℓ k h P hℓ
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hℓ
  rw [Nat.add_comm] at hm
  subst ℓ
  exact hBound P

end NHBandPoisson
