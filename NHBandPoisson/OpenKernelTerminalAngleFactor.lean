module

public import NHBandPoisson.KernelTransmissionAngleMix
public import NHBandPoisson.KernelTerminalAngularRate

/-! Separate the terminal-angle factor in the exact kernel density from
the homogeneous open-chain potential. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem sum_kernelTransmissionCoefficient_eq (k n : ℕ) (z : ℂ) (θ : ℝ) :
    (∑ b, kernelTransmissionCoefficient k n z θ b) =
      ((n + 1 : ℕ) : ℝ) * ‖z‖ ^ 2 - θ * ‖z‖ ^ 2 := by
  rw [Fin.sum_univ_castSucc]
  have h (i : Fin n) : kernelTransmissionCoefficient k n z θ i.castSucc = ‖z‖ ^ 2 :=
    kernelTransmissionCoefficient_interior k z θ i.castSucc (Fin.castSucc_ne_last i)
  have hLast : kernelTransmissionCoefficient k n z θ (Fin.last n) = (1 - θ) * ‖z‖ ^ 2 := by
    simp only [kernelTransmissionCoefficient, openKernelEnergyCoefficient, ite_true]
  simp only [h, hLast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem openPathPotential_kernelTransmissionCoefficient_eq (k : ℕ) {n : ℕ} (z : ℂ) (θ : ℝ)
    (y : Fin (n + 1) → ℝ) :
    openPathPotential (kernelTransmissionCoefficient k (n + 1) z θ) y =
      openPathPotential (fun _ ↦ ‖z‖ ^ 2) y -
        θ * (kernelTerminalAngularRate (‖z‖ ^ 2) (y (Fin.last n)) - ‖z‖ ^ 2) := by
  unfold openPathPotential
  rw [Fin.sum_univ_castSucc (fun b ↦ ratioEnergy (kernelTransmissionCoefficient k (n + 1) z θ b)
    (openPathVertexRatio y b)),
    Fin.sum_univ_castSucc (fun b ↦ ratioEnergy (‖z‖ ^ 2) (openPathVertexRatio y b))]
  have h (i : Fin (n + 1)) : kernelTransmissionCoefficient k (n + 1) z θ i.castSucc = ‖z‖ ^ 2 :=
    kernelTransmissionCoefficient_interior k z θ i.castSucc (Fin.castSucc_ne_last i)
  have hLast : kernelTransmissionCoefficient k (n + 1) z θ (Fin.last (n + 1)) = (1 - θ) * ‖z‖ ^ 2 := by
    simp only [kernelTransmissionCoefficient, openKernelEnergyCoefficient, ite_true]
  simp only [h, hLast, openPathVertexRatio_end, ratioEnergy, kernelTerminalAngularRate]
  ring

theorem openKernelThetaConstant_pathKernelAnchor_eq (k n : ℕ) (z : ℂ) (θ : ℝ) :
    openKernelThetaConstant z (pathKernelAnchor k n) θ =
      openKernelThetaConstant z (pathKernelAnchor k n) 0 *
        Real.exp (((k + 1 : ℕ) : ℝ) * θ * ‖z‖ ^ 2) := by
  unfold openKernelThetaConstant
  dsimp only
  change _ * Real.exp (-((k + 1 : ℕ) : ℝ) * ∑ b, kernelTransmissionCoefficient k n z θ b) =
    _ * Real.exp (-((k + 1 : ℕ) : ℝ) * ∑ b, kernelTransmissionCoefficient k n z 0 b) *
      Real.exp (((k + 1 : ℕ) : ℝ) * θ * ‖z‖ ^ 2)
  rw [sum_kernelTransmissionCoefficient_eq, sum_kernelTransmissionCoefficient_eq]
  simp only [mul_assoc, ← Real.exp_add]
  congr 3
  ring

theorem alignedPathAngleFactor_eq_terminalAngularRate (k : ℕ) {n : ℕ} (z : ℂ)
    (y : Fin (n + 1) → ℝ) (θ : ℝ) :
    alignedPathAngleFactor k z y θ =
      ENNReal.ofReal (openKernelThetaConstant z (pathKernelAnchor k (n + 1)) 0 *
        Real.exp (-((k + 1 : ℕ) : ℝ) * openPathPotential (fun _ ↦ ‖z‖ ^ 2) y) *
        Real.exp (((k + 1 : ℕ) : ℝ) * θ * kernelTerminalAngularRate (‖z‖ ^ 2) (y (Fin.last n)))) := by
  unfold alignedPathAngleFactor
  dsimp only
  change ENNReal.ofReal (openKernelThetaConstant z (pathKernelAnchor k (n + 1)) θ *
    Real.exp (-((k + 1 : ℕ) : ℝ) * openPathPotential (kernelTransmissionCoefficient k (n + 1) z θ) y)) = _
  rw [openKernelThetaConstant_pathKernelAnchor_eq, openPathPotential_kernelTransmissionCoefficient_eq]
  simp only [mul_assoc, ← Real.exp_add]
  congr 3
  ring

end NHBandPoisson
