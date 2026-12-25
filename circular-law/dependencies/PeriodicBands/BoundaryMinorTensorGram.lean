module

public import PeriodicBands.NormalizedPanelMinorMoments
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The two independent physical boundary panels have an actual diagonal minor-tensor covariance -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

def boundaryMinorCovarianceConstant (m r d : ℕ) : ℝ :=
  (m.factorial : ℝ) / (d : ℝ) ^ m * ((r.factorial : ℝ) / (d : ℝ) ^ r)

def boundaryMinorTensor {m r d : ℕ} (I : Set.powersetCard (Fin d) m) (J : Set.powersetCard (Fin d) r)
    (p : (Fin m → Fin d → ℝ) × (Fin r → Fin d → ℝ)) : ℂ :=
  originalNormalizedPanelMinor p.1 I * originalNormalizedPanelMinor p.2 J

theorem boundary_minor_covariance_constant_pos {m r d : ℕ} (hd : 0 < d) :
    0 < boundaryMinorCovarianceConstant m r d := by
  unfold boundaryMinorCovarianceConstant
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hr : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  exact mul_pos (div_pos hm (pow_pos hdR _)) (div_pos hr (pow_pos hdR _))

theorem boundary_minor_covariance_constant_formula (m r d : ℕ) :
    boundaryMinorCovarianceConstant m r d = ((m.factorial * r.factorial : ℕ) : ℝ) / (d : ℝ) ^ (m + r) := by
  unfold boundaryMinorCovarianceConstant
  rw [div_mul_div_comm, ← pow_add, Nat.cast_mul]

theorem boundary_minor_tensor_gram_integrable {m r d : ℕ}
    (lawsX : Fin m → Fin d → RealEntryLaw) (lawsY : Fin r → Fin d → RealEntryLaw)
    (I I' : Set.powersetCard (Fin d) m) (J J' : Set.powersetCard (Fin d) r) :
    Integrable (fun p => boundaryMinorTensor I J p * conj (boundaryMinorTensor I' J' p))
      ((Measure.pi (fun i => Measure.pi (fun k => (lawsX i k).law))).prod
        (Measure.pi (fun j => Measure.pi (fun k => (lawsY j k).law)))) := by
  have h := (original_normalized_panel_minor_gram_integrable lawsX I I').mul_prod
    (original_normalized_panel_minor_gram_integrable lawsY J J')
  apply h.congr
  apply ae_of_all
  intro p
  simp only [boundaryMinorTensor, map_mul]
  ring

theorem boundary_minor_tensor_gram {m r d : ℕ}
    (lawsX : Fin m → Fin d → RealEntryLaw) (lawsY : Fin r → Fin d → RealEntryLaw)
    (I I' : Set.powersetCard (Fin d) m) (J J' : Set.powersetCard (Fin d) r) :
    (∫ p, boundaryMinorTensor I J p * conj (boundaryMinorTensor I' J' p)
      ∂(Measure.pi (fun i => Measure.pi (fun k => (lawsX i k).law))).prod
        (Measure.pi (fun j => Measure.pi (fun k => (lawsY j k).law)))) =
      if I = I' ∧ J = J' then (boundaryMinorCovarianceConstant m r d : ℂ) else 0 := by
  have hPoint (p : (Fin m → Fin d → ℝ) × (Fin r → Fin d → ℝ)) :
      boundaryMinorTensor I J p * conj (boundaryMinorTensor I' J' p) =
      (originalNormalizedPanelMinor p.1 I * conj (originalNormalizedPanelMinor p.1 I')) *
        (originalNormalizedPanelMinor p.2 J * conj (originalNormalizedPanelMinor p.2 J')) := by
    simp only [boundaryMinorTensor, map_mul]
    ring
  simp_rw [hPoint]
  rw [integral_prod_mul
    (fun x : Fin m → Fin d → ℝ => originalNormalizedPanelMinor x I * conj (originalNormalizedPanelMinor x I'))
    (fun y : Fin r → Fin d → ℝ => originalNormalizedPanelMinor y J * conj (originalNormalizedPanelMinor y J')),
    original_normalized_panel_minor_gram lawsX I I', original_normalized_panel_minor_gram lawsY J J']
  by_cases hI : I = I' <;> by_cases hJ : J = J' <;>
    simp only [hI, hJ, true_and, false_and, and_false, ite_true, ite_false, mul_zero, zero_mul,
      boundaryMinorCovarianceConstant, Complex.ofReal_mul]

end PeriodicBands
