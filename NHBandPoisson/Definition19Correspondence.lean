module

public import NHBandPoisson.Definition19Fubini
public import NHBandPoisson.Definition19Integrand
public import NHBandPoisson.Definition19Constants

/-! The paper's iterated expectation is the same complex number as
the canonical joint integral used to prove convergence. The identity
holds for any solution of the stated ODE and every tuple, including
coincidences. The probability law is the product in Definition 1.9. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Filter
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {j : ℕ}
local notation "I" => Fin (j+1)
local notation "G" => ComplexUnitary I
local notation "P" => C(unitInterval,EuclideanSpace ℂ (I × I))
local notation "X" => (C(unitInterval,I → ℝ) × C(unitInterval,I → I → ℂ))
local notation "V" => (FlagLowerEntry (j+1) → ℂ)
local notation "B" => ((I × I) ⊕ (I × I))
local notation "Response" => (ℝ → Matrix B B ℂ)
local notation "Ω" => Definition19Sample j

/-- Haar anchor, pinned compact bridge and pinned cone bridge in independent coordinates. -/
def definition19Law (j : ℕ) {T : ℝ} (hT : 0 < T) : Measure (Definition19Sample j) :=
  (complexUnitaryHaar (Fin (j+1))).prod
    ((crossoverCenterCompactBridge j hT : Measure _).prod
      (crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) j (crossoverCholeskyEndpointZero j) : Measure _))

instance definition19Law_probability {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (definition19Law j hT) := by
  unfold definition19Law
  infer_instance

theorem definition19Law_support {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂definition19Law j hT, ω.2.1 ∈ crossoverSourceCompactBasedLoopSet (j+1) := by
  unfold definition19Law
  exact Measure.quasiMeasurePreserving_snd.ae
    (Measure.quasiMeasurePreserving_fst.ae (definition19_loop_ae j hT))

/-- The correlation function in Definition 1.9 with the stated time,
Frobenius volume constant and Lebesgue measure on the strict entries. -/
def definition19Correlation (j : ℕ) {τ : ℝ} (hτ : 0 < τ) (d : Fin (j+1) → ℂ) : ℂ :=
  crossoverBridgeIntegral τ (definition19VolumeConstant (j+1))
    (definition19Law j (show 0 < 3*τ/2 by positivity))
    definition19Y definition19U definition19m d (definition19Phi τ d)

private theorem definition19Law_time (j : ℕ) {T S : ℝ} (ht : 0 < T) (hs : 0 < S)
    (h : T = S) : definition19Law j ht = definition19Law j hs := by
  subst S
  rfl

set_option maxHeartbeats 850000 in
theorem definition19_integral {τ : ℝ} (hτ : 0 < τ) (d : I → ℂ)
    (Φ : V → Ω → Response) (hΦ : ∀ t ω, Definition19Solves τ d t ω (Φ t ω)) :
    let μ := definition19Law j (show 0 < 3*τ/2 by positivity)
    Integrable (fun z : V × Ω ↦ definition19Weight d z.1 z.2 (Φ z.1 z.2)) (volume.prod μ) ∧
    crossoverCenterCanonicalLimit j hτ d =
      crossoverBridgeIntegral τ (definition19VolumeConstant (j+1)) μ
        definition19Y definition19U definition19m d Φ := by
  intro μ
  let hT : 0 < τ/(2/3) := div_pos hτ (by norm_num)
  let H := complexUnitaryHaar I
  let ν := (crossoverCenterCompactBridge j hT : Measure P).prod
    (crossoverCholeskyEndpointBridge hT (fun _ ↦ 0) j (crossoverCholeskyEndpointZero j) : Measure X)
  let f (z : (G × V) × (P × X)) := crossoverCenterContinuumWindingSource d z *
    crossoverCenterContinuumBorderAt τ d z
  let g (t : V) (ω : Ω) := definition19Weight d t ω (Φ t ω)
  have he : μ = H.prod ν :=
    definition19Law_time j (show 0 < 3*τ/2 by positivity) hT (definition19_time τ).symm
  have hs : ∀ᵐ z ∂(volume : Measure V).prod (H.prod ν),
      z.2.2.1 ∈ crossoverSourceCompactBasedLoopSet (j+1) :=
    (Measure.quasiMeasurePreserving_snd (μ:=(volume : Measure V)) (ν:=H.prod ν)).ae
      (definition19Law_support (j:=j) hT)
  obtain ⟨L,hL,hR⟩ := crossoverCenterCanonicalLimit_aspectSchedule j hτ
  have hi := (crossoverCenterCanonicalLimit_convergence j L id hL tendsto_id hτ hR).1 d
  have hw : ∀ᵐ z ∂(volume : Measure V).prod (H.prod ν),
      f ((z.2.1,z.1),z.2.2) = g z.1 z.2 :=
    hs.mono fun z hz ↦ definition19_integrand (ω:=z.2) (t:=z.1) (τ:=τ) (d:=d) (Φ:=Φ z.1 z.2) hz (hΦ z.1 z.2)
  obtain ⟨hg,hg'⟩ := definition19_fubini H volume ν (Fintype.card (FlagLowerEntry (j+1))) f g hi hw
  rw [he]
  refine ⟨hg,?_⟩
  let η := (ENNReal.ofReal Real.pi⁻¹)^Fintype.card (FlagLowerEntry (j+1)) • (volume : Measure V)
  change crossoverCompactPrefactor (j+1) τ (ginibreFlatCompactVolumeConstant (j+1)) *
      (∫ z, f z ∂(H.prod η).prod ν) = _
  unfold η crossoverBridgeIntegral
  rw [definition19_volume, hg', mul_div_assoc]
  rfl

theorem definition19_correspondence (j : ℕ) {τ : ℝ} (hτ : 0 < τ) (d : Fin (j+1) → ℂ) :
    crossoverCenterCanonicalLimit j hτ d = definition19Correlation j hτ d :=
  (definition19_integral hτ d (definition19Phi τ d) (definition19Phi_solves τ d)).2

theorem definition19_real (j : ℕ) {τ : ℝ} (hτ : 0 < τ) (d : Fin (j+1) → ℂ) :
    ((definition19Correlation j hτ d).re : ℂ) = definition19Correlation j hτ d := by
  rw [← definition19_correspondence]
  obtain ⟨L,hL,hR⟩ := crossoverCenterCanonicalLimit_aspectSchedule j hτ
  exact (crossoverCenterCanonicalLimit_convergence j L id hL tendsto_id hτ hR).2.1 d

end NHBandPoisson
