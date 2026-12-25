module

public import NHBandPoisson.CrossoverPinnedReferenceCovariance
public import NHBandPoisson.CrossoverScalarMaskedTilt
public import NHBandPoisson.CrossoverScalarClippedDefectAction

/-! Uniform exponential moments for clipped interactions under the
pinned scalar reference. The same estimate applies to the positive
action and to quartic majorants for the real angular action. -/

@[expose] public noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace NHBandPoisson

local notation "E" => EuclideanSpace ℝ (Fin 2 × Unit)

def crossoverPinnedAdjacentClippedSum {l : ℕ} (f : E → ℝ) (q W r : ℝ)
    (x : Fin (l+1) → ℝ) : ℝ :=
  ginibreAdjacentSumOn Finset.univ (finRotate (l+1)) (f ∘ ginibreEuclideanClip r)
    (crossoverScalarWithUnit (crossoverRankOneScalarReference q W x))

set_option maxHeartbeats 1300000 in
theorem exists_crossoverPinnedAffineClippedTilt_bounds {δ P : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hP : 0<P)
    (f : ℝ → E → ℝ) (hAffine : ∀ q x, f q x=(1-q)*f 0 x+q*f 1 x)
    (hDiff₀ : ContDiffAt ℝ ⊤ (f 0) 0) (hDiff₁ : ContDiffAt ℝ ⊤ (f 1) 0)
    (hO₀ : f 0 =O[𝓝 (0:E)] (fun x ↦ ‖x‖^3))
    (hO₁ : f 1 =O[𝓝 (0:E)] (fun x ↦ ‖x‖^3)) :
    ∃ r C : ℝ, 0<r ∧ 0<C ∧ ∀ (l : ℕ), 3≤l+1 →
      ∀ {q W ρ : ℝ}, 0≤q → q≤1-δ → 0<W → 0<ρ → ρ≤r →
      ∀ s : ℝ, |s|≤P*W →
      let ν := crossoverGaussianBlockLaw (l+1)
      let F := crossoverPinnedAdjacentClippedSum (l:=l) (f q) q W ρ
      Integrable (fun x ↦ Real.exp (s*F x)) ν ∧
        (∫ x, Real.exp (s*F x) ∂ν)≤Real.exp (C*((l+1:ℕ):ℝ)/W) := by
  let A := (24/δ^2)^2
  have hA : 0<A := by unfold A; positivity
  obtain ⟨r,D,hr,hD,H⟩ := exists_ginibreAffineAdjacentClippedCubicTiltOn_bounds
    f hAffine hDiff₀ hDiff₁ hO₀ hO₁ (A*P)
  let C := D*P*A^2
  refine ⟨r,C,hr,by unfold C; positivity,?_⟩
  intro l hL q W ρ hq hBulk hW hρ hCut s hs ν F
  obtain ⟨S,hS,hCov,hLaw⟩ := exists_crossoverPinnedReferenceCovariance hδ hδ₁ hq hBulk hW l
  let v : ℝ≥0 := ⟨A/W,div_nonneg hA.le hW.le⟩
  have hv : 0<v := div_pos hA hW
  let e := finRotate (l+1)
  have he (i : Fin (l+1)) : e.symm i≠i := by
    intro h
    have h' := congrArg e h
    rw [e.apply_symm_apply] at h'
    exact finRotate_ne_self hL i h'.symm
  have hB : (v:ℝ)*|s|≤A*P := (mul_le_mul_of_nonneg_left hs v.coe_nonneg).trans_eq (by
    change A/W*(P*W)=A*P
    field_simp)
  have hE := H hv hS hCov Finset.univ e he hρ hCut hq
    (hBulk.trans (sub_le_self _ hδ.le)) s hB
  let T (x : Fin (l+1) → ℝ) := crossoverScalarWithUnit (crossoverRankOneScalarReference q W x)
  let U (z : EuclideanSpace ℝ (Fin (l+1) × Unit)) :=
    Real.exp (s*ginibreAdjacentSumOn Finset.univ e (f q ∘ ginibreEuclideanClip ρ) z)
  have hT : Measurable T := by
    unfold T crossoverScalarWithUnit
    exact (MeasurableEquiv.toLp 2 _).measurable.comp (Measurable.of_eval fun i ↦
      (continuous_apply i.1).measurable.comp (continuous_crossoverRankOneScalarReference q W).measurable)
  change ν.map T=multivariateGaussian 0 S at hLaw
  have hI : Integrable U (ν.map T) := hLaw ▸ hE.1
  refine ⟨(integrable_map_measure hI.aestronglyMeasurable hT.aemeasurable).mp hI,?_⟩
  have hBound : D*|s| *(v:ℝ)^2*(Fintype.card (Fin (l+1)):ℝ)≤C*((l+1:ℕ):ℝ)/W := by
    rw [Fintype.card_fin]
    calc
      _ ≤ D*(P*W)*(v:ℝ)^2*((l+1:ℕ):ℝ) := by gcongr
      _ = _ := by
        change D*(P*W)*(A/W)^2*((l+1:ℕ):ℝ) = D*P*A^2*((l+1:ℕ):ℝ)/W
        field_simp
  change (∫ x, U (T x) ∂ν)≤_
  rw [← integral_map hT.aemeasurable hI.aestronglyMeasurable,hLaw]
  exact hE.2.2.trans (Real.exp_le_exp.mpr hBound)

theorem crossoverPinnedAdjacentClippedSum_eq {l : ℕ} (f : E → ℝ) {q W r : ℝ}
    (x : Fin (l+1) → ℝ) (hCut : ∀ i, |crossoverRankOneScalarReference q W x i|≤r) :
    crossoverPinnedAdjacentClippedSum f q W r x =
      ∑ i, f (ginibreAdjacentCoordinateMap (finRotate (l+1)) i
        (crossoverScalarWithUnit (crossoverRankOneScalarReference q W x))) := by
  unfold crossoverPinnedAdjacentClippedSum ginibreAdjacentSumOn
  exact Finset.sum_congr rfl fun i _ ↦ congrArg f
    (crossoverScalarAdjacentClipped_eq _ _ i (hCut i) (hCut _))

end NHBandPoisson
