module

public import NHBandPoisson.OpenKernelPathLocalAlgebra

/-! Identify each local amplitude block with the Appendix D bond form. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {W n : ℕ} {a : Fin W}

def kernelSurvivingRowCount (s : Finset (KernelRetainedSites a n)) (b : Fin (n+1)) : ℕ :=
  (Finset.univ.filter fun i : KernelUnforcedSites s ↦ kernelUnforcedBlock i=b).card

noncomputable def kernelLocalAmplitudeTilt (d : Fin W) (z : ℂ) (μ : Fin (n+1) → ℝ)
    (s : Finset (KernelRetainedSites a n)) (b : Fin (n+1)) : ℝ :=
  if (b,a)=(Fin.last n,d) then 0 else 3 * W * ‖z‖^2 * μ b /
    openKernelNeighborMass (alignedVector a μ) b * (kernelSurvivingRowCount s b : ℝ)⁻¹

theorem pathBondLocalSign_sq (b : Fin (n+1)) (e : Fin n) : pathBondLocalSign b e ^ 2 = 1 := by
  unfold pathBondLocalSign
  split <;> norm_num

private theorem mul_bondLocalMoment_apply {I : Type*} [DecidableEq I] (x s : I → ℝ)
    (hs : ∀ i, s i ^ 2=1) (S τ : ℝ) (hS : S≠0) (i j : I) :
    (S : ℂ) * bondLocalMoment (fun k ↦ x k/S) (fun k ↦ (s k : ℂ)) τ i j =
      (s i : ℂ)*(s j : ℂ)*((if i=j then (x i : ℂ) else 0) +
        ((τ-1 : ℝ) : ℂ)*(x i : ℂ)*(x j : ℂ)/(S : ℂ)) := by
  have hSc : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS
  simp only [bondLocalMoment,Matrix.add_apply,Matrix.diagonal_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,map_mul,Complex.conj_ofReal,Complex.real_smul]
  push_cast only [Complex.ofReal_div]
  rw [mul_add,mul_add]
  apply congrArg₂ (· + ·)
  · by_cases h : i=j
    · subst j
      have hv : (s i : ℂ)*(s i : ℂ)=1 := by exact_mod_cast (by simpa [pow_two] using hs i)
      rw [ite_eq_left rfl,ite_eq_left rfl,mul_div_cancel₀ _ hSc,hv,one_mul]
    · simp [h]
  · field_simp [hSc]

/-- The spread row at a given vertex has the exact covariance and mean
of the signed bond matrix on its two incident columns. -/
theorem kernelUnforcedSpreadMoment_eq_localBond (hW : 0 < W) (d : Fin W) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0 < μ b) (s : Finset (KernelRetainedSites a n))
    (hs : s ⊆ kernelForcedCoordinates a d n) (r : KernelUnforcedSites s) (e f : Fin n)
    (he : PathIncident (kernelUnforcedBlock r) e) (hf : PathIncident (kernelUnforcedBlock r) f) :
    let b := kernelUnforcedBlock r
    let S := openKernelNeighborMass (alignedVector a μ) b
    kernelUnforcedSpreadMoment d z μ s r (kernelUnforcedBondColumn d s hs e) (kernelUnforcedBondColumn d s hs f) =
      (S : ℂ) * bondLocalMoment (fun i ↦ μ (pathBondOutwardVertex b i) / S)
        (fun i ↦ (pathBondLocalSign b i : ℂ)) (kernelLocalAmplitudeTilt d z μ s b) e f := by
  let b := kernelUnforcedBlock r
  let S := openKernelNeighborMass (alignedVector a μ) b
  let t := kernelRetainedOutput a d r.val
  let j := pathBondOutwardVertex b e
  let l := pathBondOutwardVertex b f
  let se := pathBondLocalSign b e
  let sf := pathBondLocalSign b f
  let α := (kernelSurvivingRowCount s b : ℂ)⁻¹
  let x (i : Fin n) := μ (pathBondOutwardVertex b i)
  let sign (i : Fin n) := pathBondLocalSign b i
  have ht : t.1=b := kernelRetainedOutput_block a d r.val
  have hS : 0 < S := openKernelNeighborMass_aligned_pos a μ hμ b
  have hSc : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.ne'
  have hSrc (i : Fin n) (hi : PathIncident b i) : openPathColumnSource a μ t (i.castSucc,a) =
      some ((pathBondOutwardVertex b i,a),sign i * Real.sqrt (3*W) * Real.sqrt (x i)) := by
    simpa only [ht,sign,x] using openPathColumnSource_bond_of_incident a μ t i (ht.symm ▸ hi)
  have hjs : j=l ↔ e=f := ⟨fun h ↦ pathBondOutwardVertex_injective_of_incident b e f he hf h,
    fun h ↦ congrArg (pathBondOutwardVertex b) h⟩
  have hC : kernelUnforcedCenteredMoment d μ s r (kernelUnforcedBondColumn d s hs e)
      (kernelUnforcedBondColumn d s hs f) =
      (se : ℂ)*(sf : ℂ)*((if e=f then (μ j : ℂ) else 0) - (μ j : ℂ)*(μ l : ℂ)/(S : ℂ)) := by
    change kernelNormalizedCenteredMoment a d μ t (e.castSucc,a) (f.castSucc,a) = _
    have h := kernelNormalizedCenteredMoment_outward hW a d z μ (fun v ↦ (hμ v).le) t _ _
      (kernelRetainedOutput_ne_dropped a d r.val) j l se sf (hSrc e he) (hSrc f hf)
      (ht.symm ▸ pathBondOutwardVertex_adjacent b e he) (ht.symm ▸ pathBondOutwardVertex_adjacent b f hf)
      (ht.symm ▸ pathBondOutwardVertex_ne b e) (ht.symm ▸ pathBondOutwardVertex_ne b f) (ht.symm ▸ hS)
    rw [h,ht]
    simp only [hjs,S]
  have hP := mul_bondLocalMoment_apply x sign (pathBondLocalSign_sq b) S
    (kernelLocalAmplitudeTilt d z μ s b) hS.ne' e f
  change kernelUnforcedSpreadMoment d z μ s r _ _ = _
  rw [hP]
  unfold kernelUnforcedSpreadMoment
  simp only [Matrix.add_apply,hC]
  by_cases hd : (b,a)=(Fin.last n,d)
  · have hdist : ¬(kernelUnforcedDistinguished d s b).isSome := fun h ↦
      (kernelUnforcedDistinguished_isSome_iff d s hs b).mp h hd
    simp only [show kernelUnforcedBlock r=b from rfl,ite_eq_right hdist,Matrix.zero_apply,add_zero,
      kernelLocalAmplitudeTilt,ite_eq_left hd]
    push_cast
    change (se : ℂ)*(sf : ℂ)*_ = (se : ℂ)*(sf : ℂ)*_
    ring
  · have hdist : (kernelUnforcedDistinguished d s b).isSome :=
      (kernelUnforcedDistinguished_isSome_iff d s hs b).mpr hd
    have hMean := kernelNormalizedRowMean_outer_outward a d z μ (fun v ↦ (hμ v).le) (b,a)
      (e.castSucc,a) (f.castSucc,a) hd j l se sf
      (openPathColumnSource_bond_of_incident a μ (b,a) e he)
      (openPathColumnSource_bond_of_incident a μ (b,a) f hf)
      (pathBondOutwardVertex_adjacent b e he) (pathBondOutwardVertex_adjacent b f hf)
      (pathBondOutwardVertex_ne b e) (pathBondOutwardVertex_ne b f)
    simp only [show kernelUnforcedBlock r=b from rfl, ite_eq_left hdist,Matrix.smul_apply,
      Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,kernelUnforcedBlockMean,kernelUnforcedBondColumn_site]
    rw [hMean]
    simp only [ite_true,kernelLocalAmplitudeTilt,ite_eq_right hd,smul_eq_mul]
    push_cast
    let X : ℂ := μ j
    let Y : ℂ := μ l
    let Q : ℂ := (3*(W : ℂ))*(‖z‖ : ℂ)^2*(μ b : ℂ)
    let P : ℂ := if e=f then X else 0
    change (se : ℂ)*(sf : ℂ)*(P-X*Y/(S : ℂ)) +
        α*((se : ℂ)*(sf : ℂ)*(Q*X*Y/(S : ℂ)^2)) =
      (se : ℂ)*(sf : ℂ)*(P+(Q/(S : ℂ)*α-1)*X*Y/(S : ℂ))
    field_simp [hSc]
    ring

end NHBandPoisson
