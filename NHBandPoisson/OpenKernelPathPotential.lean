module

public import NHBandPoisson.OpenKernelEnergy
public import NHBandPoisson.PathPrefactorSlopes
public import NHBandPoisson.KernelPathMass

/-! Identification of the open-chain Gaussian potential with the path
potential in successive log-mass ratios. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

noncomputable def pathLogMassIncrements {n : ℕ} (μ : Fin (n+1) → ℝ) (i : Fin n) : ℝ :=
  Real.log (μ i.succ) - Real.log (μ i.castSucc)

private theorem exp_pathLogMassIncrements {n : ℕ} {μ : Fin (n+1) → ℝ}
    (hμ : ∀ b, 0 < μ b) (i : Fin n) :
    Real.exp (pathLogMassIncrements μ i) = μ i.succ / μ i.castSucc := by
  rw [pathLogMassIncrements, Real.exp_sub, Real.exp_log (hμ _), Real.exp_log (hμ _)]

private theorem exp_neg_pathLogMassIncrements {n : ℕ} {μ : Fin (n+1) → ℝ}
    (hμ : ∀ b, 0 < μ b) (i : Fin n) :
    Real.exp (-pathLogMassIncrements μ i) = μ i.castSucc / μ i.succ := by
  rw [pathLogMassIncrements, neg_sub, Real.exp_sub, Real.exp_log (hμ _), Real.exp_log (hμ _)]

theorem openKernelNeighborMass_div_eq_openPathVertexRatio {n W : ℕ}
    (v : BandVector W (n+1)) (hμ : ∀ b, 0 < blockMass v b) (b : Fin (n+1)) :
    openKernelNeighborMass v b / blockMass v b =
      openPathVertexRatio (pathLogMassIncrements (blockMass v)) b := by
  let μ := blockMass v
  let P (c : Fin (n+1)) := if c.val+1 = b.val then μ c/μ b else 0
  let S (c : Fin (n+1)) := if b.val+1 = c.val then μ c/μ b else 0
  have hsplit (c : Fin (n+1)) :
      (if OpenAdjacent b c then μ c / μ b else 0) =
        (if c = b then 1 else 0) + P c + S c := by
    by_cases h₀ : c = b
    · subst c
      have hne : μ b ≠ 0 := (hμ b).ne'
      simp [OpenAdjacent, P, S, hne]
    · have h₁ : b ≠ c := Ne.symm h₀
      by_cases h₂ : c.val+1 = b.val
      · have h₃ : b.val+1 ≠ c.val := by omega
        simp [OpenAdjacent, P, S, h₀, h₁, h₂, h₃]
      · by_cases h₃ : b.val+1 = c.val <;> simp [OpenAdjacent, P, S, h₀, h₁, h₂, h₃]
  have hf : openKernelNeighborMass v b / μ b =
      ∑ c : Fin (n+1), if OpenAdjacent b c then μ c / μ b else 0 := by
    unfold openKernelNeighborMass
    rw [Finset.sum_div]
    have h := Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := OpenAdjacent b)
      (fun c ↦ μ c / μ b)
    simpa only [Finset.subtype_univ, Finset.sum_filter] using h
  have hP : (∑ c, P c) = openPathVertexLeft (pathLogMassIncrements μ) b := by
    rw [Fin.sum_univ_castSucc]
    have hlast : P (Fin.last n) = 0 := by
      have hne : n+1 ≠ b.val := by have := b.isLt; omega
      simp [P, hne]
    rw [hlast, add_zero]
    unfold openPathVertexLeft
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.succ = b
    · subst b
      simpa only [P, Fin.val_castSucc, Fin.val_succ, ite_true] using
        (exp_neg_pathLogMassIncrements (μ := μ) hμ i).symm
    · have hne : i.val+1 ≠ b.val := fun he ↦ h (Fin.ext he)
      simp [P, h, hne]
  have hS : (∑ c, S c) = openPathVertexRight (pathLogMassIncrements μ) b := by
    rw [Fin.sum_univ_succ]
    have hzero : S 0 = 0 := by simp [S]
    rw [hzero, zero_add]
    unfold openPathVertexRight
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i.castSucc = b
    · subst b
      simpa only [S, Fin.val_castSucc, Fin.val_succ, ite_true] using
        (exp_pathLogMassIncrements (μ := μ) hμ i).symm
    · have hne : b.val ≠ i.val := fun he ↦ h (Fin.ext he.symm)
      simp [S, h, hne]
  rw [hf]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hP, hS]
  simp [openPathVertexRatio, Finset.sum_ite_eq', μ]

theorem openKernelEnergy_eq_openPathPotential {n W : ℕ}
    (q : ℝ) (i : Site W (n+1)) (v : BandVector W (n+1)) (hμ : ∀ b, 0 < blockMass v b) :
    openKernelEnergy q i v =
      openPathPotential (openKernelEnergyCoefficient q (openKernelOmissionShare v i) i)
        (pathLogMassIncrements (blockMass v)) := by
  unfold openKernelEnergy openKernelEnergyWithOmission openPathPotential
  apply Finset.sum_congr rfl
  intro b _
  rw [openKernelNeighborMass_div_eq_openPathVertexRatio v hμ b]

theorem openKernelOmissionShare_bounds {W ℓ : ℕ}
    (v : BandVector W ℓ) (i : Site W ℓ) (hμ : 0 < blockMass v i.1) :
    0 ≤ openKernelOmissionShare v i ∧ openKernelOmissionShare v i ≤ 1 := by
  unfold openKernelOmissionShare
  refine ⟨by positivity, (div_le_one hμ).mpr ?_⟩
  exact Finset.single_le_sum (f := fun j : Fin W ↦ ‖v (i.1,j)‖^2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i.2)

theorem sum_pathLogMassIncrements {n : ℕ} (μ : Fin (n+1) → ℝ) :
    (∑ i, pathLogMassIncrements μ i) = Real.log (μ (Fin.last n)) - Real.log (μ 0) := by
  let L (b : Fin (n+1)) := Real.log (μ b)
  change (∑ i : Fin n, (L i.succ - L i.castSucc)) = L (Fin.last n) - L 0
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_castSucc L, Fin.sum_univ_succ L]

/-- In free log increments the extracted path mass factor is a terminal
neighborhood ratio times the exponential of half the total increment. -/
theorem openKernelMassFactor_eq_openPathPrefactorMass {n W : ℕ}
    (v : BandVector W (n+1)) (hμ : ∀ b, 0 < blockMass v b) :
    (openKernelNeighborMass v (Fin.last n) / ∏ b, blockMass v b) *
      (∏ e : Fin n, Real.sqrt (blockMass v e.castSucc * blockMass v e.succ)) =
        openPathPrefactorMass (pathLogMassIncrements (blockMass v)) := by
  rw [kernelPathMassFactor_eq_endpointTilt n (blockMass v) hμ,
    openKernelNeighborMass_div_eq_openPathVertexRatio v hμ,
    openPathPrefactorMass, sum_pathLogMassIncrements,
    Real.log_div (hμ _).ne' (hμ _).ne']

theorem openKernelEnergyCoefficient_bounds {W ℓ : ℕ}
    {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (i : Site W ℓ) (v : BandVector W ℓ) (hμ : 0 < blockMass v i.1) (b : Fin ℓ) :
    0 ≤ openKernelEnergyCoefficient q (openKernelOmissionShare v i) i b ∧
      openKernelEnergyCoefficient q (openKernelOmissionShare v i) i b ≤ 1 := by
  obtain ⟨h₀,h₁⟩ := openKernelOmissionShare_bounds v i hμ
  unfold openKernelEnergyCoefficient
  split
  · exact ⟨mul_nonneg (sub_nonneg.mpr h₁) hq₀,
      (mul_le_of_le_one_left hq₀ (by linarith)).trans hq₁⟩
  · exact ⟨hq₀,hq₁⟩

end NHBandPoisson
