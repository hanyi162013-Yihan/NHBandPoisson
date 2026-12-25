module

public import NHBandPoisson.PoissonResidueMatching
public import NHBandPoisson.PoissonResidueLimit

/-! Section 7.3, Step 7. Only one direction of matching is needed.
Shrinking the inner disk accounts for the boundary term through the
difference of the first moments. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem configurationDiskCount_eq_finitePointWindowCount {I : Type*} [Fintype I]
    (x : I→ℂ) (u : ℂ) (r : ℝ) :
    configurationDiskCount x u r=(finitePointWindowCount x (ball u r):ℝ) := by
  classical
  simp only [configurationDiskCount,finitePointWindowCount,Finset.card_filter,
    Nat.cast_sum,indicator_apply,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

/-- Z counts the path points in the smaller disk. H covers discarded
points and M covers misses. H can be any nonnegative measurable upper
bound for the discard count. -/
theorem integral_abs_sub_le_of_inner_count {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X Y Z : Ω→ℝ} (hX : Integrable X μ)
    (hY : Integrable Y μ) (hZ : Integrable Z μ) (hZY : ∀ a,Z a≤Y a)
    (hX₀ : ∀ a,0≤X a) {H M : Ω→ℝ≥0∞} (hM : Measurable M)
    {ε η : ℝ} (hε : 0≤ε) (hη : 0≤η)
    (hH : (∫⁻ a,H a ∂μ)≤ENNReal.ofReal ε)
    (hMiss : (∫⁻ a,M a ∂μ)≤ENNReal.ofReal η)
    (hMatch : ∀ᵐ a ∂μ,ENNReal.ofReal (Z a) ≤ ENNReal.ofReal (X a)+H a+M a) :
    (∫ a,|X a-Y a| ∂μ) ≤
      (∫ a,X a ∂μ)+(∫ a,Y a ∂μ)-2*(∫ a,Z a ∂μ)+2*(ε+η) := by
  let D a := max (Z a-X a) 0
  have hD : Integrable D μ := (hZ.sub hX).pos_part
  have hd : (∫ a,D a ∂μ)≤ε+η := by
    apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hε hη)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hD (ae_of_all _ fun _ ↦ le_max_right _ _),
      ENNReal.ofReal_add hε hη]
    refine le_trans ?_ (add_le_add hH hMiss)
    rw [← lintegral_add_right _ hM]
    apply lintegral_mono_ae
    filter_upwards [hMatch] with a ha
    rw [add_assoc,add_comm (ENNReal.ofReal (X a))] at ha
    by_cases hp : 0≤Z a-X a
    · dsimp only [D]
      rw [max_eq_left hp,ENNReal.ofReal_sub _ (hX₀ a)]
      exact tsub_le_iff_right.mpr ha
    · simp [D,max_eq_right (le_of_not_ge hp)]
  have hle (a : Ω) : |X a-Y a| ≤ X a+Y a-2*Z a+2*D a := by
    have h₁ : Z a-X a≤D a := le_max_left _ _
    have h₂ : 0≤D a := le_max_right _ _
    exact abs_le.mpr ⟨by linarith,by linarith [hZY a]⟩
  refine (integral_mono (hX.sub hY).abs
    (((hX.add hY).sub (hZ.const_mul 2)).add (hD.const_mul 2)) hle).trans ?_
  simp only [Pi.add_apply,Pi.sub_apply]
  have hxy : Integrable (fun a ↦ X a+Y a) μ := hX.add hY
  have hxyz : Integrable (fun a ↦ X a+Y a-2*Z a) μ := hxy.sub (hZ.const_mul 2)
  rw [integral_add hxyz (hD.const_mul 2),
    integral_sub hxy (hZ.const_mul 2), integral_add hX hY,
    integral_const_mul,integral_const_mul]
  linarith

namespace OpenPathPartition

variable {W L : ℕ}

/-- All local restrictions on the retained path points, in the unfolded coordinate. -/
def PoissonRetained (P : OpenPathPartition L)
    (core : ∀ j : P.Leaf,Finset (Site W (P.leafLength j))) (X : BandMatrix W L)
    (z u : ℂ) (t R ρ c r : ℝ) (S : Finset (P.LeafEigenvalue W)) : Prop :=
  let Y := P.unfoldedRingLeafEigenvalues t z X
  (∀ j∈S,PoissonGoodRoot (P.leafMatrix (cutPeriodicWrap X) j.1) (core j.1)
    (orderedEigenvalues (P.leafMatrix (cutPeriodicWrap X) j.1) j.2) c) ∧
  (∀ j∈S,‖Y j‖≤R) ∧
  (∀ j∈S,∀ k : P.LeafEigenvalue W,k.1=j.1 → ‖Y k‖<R+1 → k=j) ∧
  (∀ j∈S,Y j∈ball u (r-ρ)) ∧
  (∀ j∈S,∀ k∈S,j≠k → 2*ρ≤dist (Y j) (Y k))

set_option maxHeartbeats 1400000 in
theorem poisson_disk_L1_le_of_retained (P : OpenPathPartition L)
    (core : ∀ j : P.Leaf,Finset (Site W (P.leafLength j)))
    {z u : ℂ} {t R ρ c r : ℝ} (hW : 0<W) (ht : 0<t) (hρ : 0<ρ) (hρ' : ρ≤1) (hc : 0<c)
    {H : BandMatrix W L→ℝ≥0∞} {ε η : ℝ} (hε : 0≤ε) (hη : 0≤η)
    (hH : (∫⁻ A,H A ∂matrixLaw W L)≤ENNReal.ofReal ε)
    (hMiss : (∫⁻ A,P.poissonMissBound core z t R ρ c A ∂matrixLaw W L)≤ENNReal.ofReal η)
    (hKeep : ∀ᵐ A ∂matrixLaw W L,∃ S,P.PoissonRetained core A z u t R ρ c r S ∧
      ENNReal.ofReal (configurationDiskCount (P.unfoldedRingLeafEigenvalues t z A) u (r-ρ))≤
        (S.card:ℝ≥0∞)+H A) :
    let x (A : BandMatrix W L) := configurationDiskCount (fun i ↦ (t:ℂ)*(orderedEigenvalues A i-z)) u r
    let y (b : ℝ) (A : BandMatrix W L) := configurationDiskCount (P.unfoldedRingLeafEigenvalues t z A) u b
    (∫ A,|x A-y r A| ∂matrixLaw W L)≤
      (∫ A,x A ∂matrixLaw W L)+(∫ A,y r A ∂matrixLaw W L)-
      2*(∫ A,y (r-ρ) A ∂matrixLaw W L)+2*(ε+η) := by
  intro x y
  have hx : Integrable x (matrixLaw W L) :=
    integrable_configurationDiskCount _ (measurable_unfoldedRingEigenvalues t z) u r
  have hy b : Integrable (y b) (matrixLaw W L) :=
    integrable_configurationDiskCount _ (P.measurable_unfoldedRingLeafEigenvalues t z) u b
  refine integral_abs_sub_le_of_inner_count hx (hy r) (hy (r-ρ))
    (fun A ↦ configurationDiskCount_mono_radius _ _ (sub_le_self r hρ.le))
    (fun _ ↦ configurationDiskCount_nonneg _ _ _)
    (P.measurable_poissonMissBound core z t R ρ c) hε hη hH hMiss ?_
  filter_upwards [hKeep] with A hA
  obtain ⟨S,⟨hG,hR,hAlone,hIn,hSep⟩,hS⟩ := hA
  have hm := P.poisson_separated_good_count_le core A hW ht hρ hρ' hc S hG hR hAlone hIn hSep
  refine (hS.trans (add_le_add hm (le_refl (H A)))).trans_eq ?_
  unfold x
  rw [configurationDiskCount_eq_finitePointWindowCount,ENNReal.ofReal_natCast,add_right_comm]

end OpenPathPartition

end NHBandPoisson
