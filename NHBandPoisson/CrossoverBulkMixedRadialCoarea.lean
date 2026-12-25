module

public import NHBandPoisson.CrossoverBulkSpatialRadialSectors

/-! Each term of the contour expansion integrates the original spatial
mark against one product law. Angularly damaged pairs keep their native
radial law, and radial contour defects are fixed evaluations. -/

@[expose] public noncomputable section

open MeasureTheory Matrix
open scoped BigOperators NNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "V" => Matrix (J×F) F ℂ
local notation "N" => Matrix (J×F) (Fin ((k+1)*l)) ℂ
local notation "S" => (J×(F×F)→Option (F×F))
local notation "Node" => (F×F→Fin ((k+1)*(k+1)+1))

def crossoverBulkMixedRadialLaw (w : ℝ) (n : ℕ) (G : Finset J) (i : J) : Measure M :=
  if i∈G then ginibreScaledWishartLaw w (k+1+n) (k+1) else ginibreScaledWishartLaw w (k+1) (k+1)

instance isProbabilityMeasure_crossoverBulkMixedRadialLaw (w : ℝ) (n : ℕ) (G : Finset J) (i : J) :
    IsProbabilityMeasure (crossoverBulkMixedRadialLaw (k:=k) w n G i) := by
  unfold crossoverBulkMixedRadialLaw
  split_ifs
  all_goals
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff (measurable_const_smul w⁻¹).aemeasurable).mpr inferInstance

def crossoverBulkMixedRadialReadout (G D : Finset J) (Ξ : J→M) (t : D→Node) (R : J→M) (i : J) : M :=
  if hi : i∈D then crossoverRadialGridNode (t ⟨i,hi⟩) else if i∈G then R i-Ξ i else R i

set_option maxHeartbeats 5100000 in
theorem integral_crossoverBulkMixedRadial_eq_marked_sector (hL : 3≤l+1)
    (w : ℝ≥0) (hw : 0<w) (n : ℕ) (z : F→ℂ) (T : J→M) (a : J→ℂ) (ε : ℝ)
    (Q : V) (V₀ : N) (Y : J→U) {e : ℝ} (he : 0≤e) (hz : ∀ j,‖z j‖≤e)
    (G D : Finset J) (hD : D⊆G) (Ξ : J→M) (t : D→Node) :
    let c := crossoverBulkSpatialRadialCoefficients z T a ε Q V₀ Y
    let b := ginibreSpecialRadialMonomialSlots (L:=l+1) (k:=k+1)
    (∫ R : J→M,
        ginibreRingSpatialSpecialRadialFactor z T a ε Q V₀ (crossoverBulkMixedRadialReadout G D Ξ t R) Y *
          ∏ i∈Finset.univ \ G,(ginibreRingOrdinaryRedistributedFactor z R Y i)^n
      ∂Measure.pi (crossoverBulkMixedRadialLaw (w:ℝ) n G)) =
      ∑ θ,(c θ * (∏ i∈Finset.univ \ G,crossoverBulkOrdinaryRadialSiteTest (w:ℝ) n z Y i (b θ i)) *
        ∏ i∈G \ D, ∫ R,ginibreRadialMonomial (b θ i) (R-Ξ i)
          ∂ginibreScaledWishartLaw (w:ℝ) (k+1+n) (k+1)) *
        ∏ i : D,ginibreRadialMonomial (b θ i.val) (crossoverRadialGridNode (t i)) := by
  classical
  intro c b
  let μ := crossoverBulkMixedRadialLaw (k:=k) (w:ℝ) n G
  let f (θ : S) (i : J) (A : M) :=
    if hi : i∈D then ginibreRadialMonomial (b θ i) (crossoverRadialGridNode (t ⟨i,hi⟩)) else
    if i∈G then ginibreRadialMonomial (b θ i) (A-Ξ i)
    else (ginibreRingOrdinaryRedistributedFactor z (fun _ ↦ A) Y i)^n * ginibreRadialMonomial (b θ i) A
  have hI (θ : S) (i : J) : Integrable (f θ i) (μ i) := by
    by_cases hi : i∈D
    · simp only [f,dite_eq_left hi]
      exact integrable_const _
    · by_cases hG : i∈G
      · simp only [f,dite_eq_right hi,ite_eq_left hG,μ,crossoverBulkMixedRadialLaw]
        exact integrable_ginibreWishart_shifted_monomial (Nat.succ_pos k) (by omega) w hw (Ξ i) (b θ i)
      · simp only [f,dite_eq_right hi,ite_eq_right hG,μ,crossoverBulkMixedRadialLaw]
        exact integrable_crossoverBulkOrdinaryRadialSiteTest hL w hw n z Y i _ he hz
  have hPoint (R : J→M) :
      ginibreRingSpatialSpecialRadialFactor z T a ε Q V₀ (crossoverBulkMixedRadialReadout G D Ξ t R) Y *
        (∏ i∈Finset.univ \ G,(ginibreRingOrdinaryRedistributedFactor z R Y i)^n) =
      ∑ θ,c θ*∏ i,f θ i (R i) := by
    rw [ginibreRingSpatialSpecialRadialFactor_eq_radial_monomials,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro θ _
    let g (i : J) := ginibreRadialMonomial (b θ i) (crossoverBulkMixedRadialReadout G D Ξ t R i)
    let h (i : J) := if i∈G then 1 else (ginibreRingOrdinaryRedistributedFactor z R Y i)^n
    change (c θ*(∏ i,g i))*(∏ i∈Finset.univ \ G,(ginibreRingOrdinaryRedistributedFactor z R Y i)^n)=_
    have hProd : (∏ i∈Finset.univ \ G,(ginibreRingOrdinaryRedistributedFactor z R Y i)^n)=∏ i,h i := by
      rw [Finset.sdiff_eq_filter,Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i∈G <;> simp [h,hi]
    rw [hProd,mul_assoc,← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i∈D
    · simp only [f,g,h,crossoverBulkMixedRadialReadout,hi,hD hi,dite_true,ite_true,mul_one]
    · by_cases hG : i∈G
      · simp only [f,g,h,crossoverBulkMixedRadialReadout,hi,hG,dite_false,ite_true,mul_one]
      · simp only [f,g,h,crossoverBulkMixedRadialReadout,hi,hG,dite_false,ite_false,
          ginibreRingOrdinaryRedistributedFactor_eq_const_radial z R Y i]
        exact mul_comm _ _
  change (∫ R : J→M,_ ∂Measure.pi μ)=_
  simp_rw [hPoint]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul,integral_fintype_prod_eq_prod]
    apply Finset.sum_congr rfl
    intro θ _
    let g (i : J) := ∫ R,f θ i R ∂μ i
    change c θ*(∏ i,g i)=_
    rw [← Finset.prod_sdiff (f:=g) (Finset.subset_univ G),← Finset.prod_sdiff (f:=g) hD]
    have hG₁ : (∏ i∈Finset.univ \ G,g i) =
        ∏ i∈Finset.univ \ G,crossoverBulkOrdinaryRadialSiteTest (w:ℝ) n z Y i (b θ i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have h := (Finset.mem_sdiff.mp hi).2
      simp only [g,f,μ,crossoverBulkMixedRadialLaw,dite_eq_right (fun hi ↦ h (hD hi)),ite_eq_right h,
        crossoverBulkOrdinaryRadialSiteTest]
    have hG₂ : (∏ i∈G \ D,g i) = ∏ i∈G \ D,∫ R,ginibreRadialMonomial (b θ i) (R-Ξ i)
        ∂ginibreScaledWishartLaw (w:ℝ) (k+1+n) (k+1) := by
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨hG,hi⟩ := Finset.mem_sdiff.mp hi
      simp only [g,f,μ,crossoverBulkMixedRadialLaw,dite_eq_right hi,ite_eq_left hG]
    have hG₃ : (∏ i∈D,g i)=∏ i : D,ginibreRadialMonomial (b θ i.val) (crossoverRadialGridNode (t i)) := by
      rw [← Finset.prod_coe_sort D g]
      apply Finset.prod_congr rfl
      intro i _
      simp [g,f,i.property,integral_const,Measure.real_def]
    rw [hG₁,hG₂,hG₃]
    ring
  · intro θ _
    exact (Integrable.fintype_prod (hI θ)).const_mul _

set_option maxHeartbeats 4500000 in
theorem integral_crossoverBulkSpatialRadial_eq_mixed_polar (hL : 3≤l+1)
    (w : ℝ≥0) (hw : 0<w) (n : ℕ) (z : F→ℂ) (T : J→M) (a : J→ℂ) (ε : ℝ)
    (Q : V) (V₀ : N) (Y : J→U) {e : ℝ} (he : 0≤e) (hz : ∀ j,‖z j‖≤e)
    (G : Finset J) (hG : ∀ i∈G,IsUnit (ginibreRingAngularLower Y i).det) :
    let Ξ := ginibreRingRadialShift z Y
    (∫ R : J→M, ginibreRingSpatialSpecialRadialFactor z T a ε Q V₀ R Y *
        ∏ i,(ginibreRingOrdinaryRedistributedFactor z R Y i)^n
      ∂Measure.pi (fun _ ↦ ginibreScaledWishartLaw (w:ℝ) (k+1) (k+1))) =
      (∏ i∈G,crossoverBulkRegularRadialSitePrefactor (w:ℝ) n z Y i) *
        ∑ D ∈ G.powerset,∑ t : D→Node,
          (∏ i : D,crossoverRadialContourGridWeight (w:ℝ) n (Ξ i.val) (t i)) *
            ∫ R : J→M,
              ginibreRingSpatialSpecialRadialFactor z T a ε Q V₀ (crossoverBulkMixedRadialReadout G D Ξ t R) Y *
                ∏ i∈Finset.univ \ G,(ginibreRingOrdinaryRedistributedFactor z R Y i)^n
              ∂Measure.pi (crossoverBulkMixedRadialLaw (w:ℝ) n G) := by
  classical
  intro Ξ
  rw [integral_crossoverBulkSpatialRadial_eq_contour_sectors hL w hw n z T a ε Q V₀ Y he hz G hG]
  apply congrArg (fun x : ℂ ↦ (∏ i∈G,crossoverBulkRegularRadialSitePrefactor (w:ℝ) n z Y i)*x)
  apply Finset.sum_congr rfl
  intro D hD
  let b := ginibreSpecialRadialMonomialSlots (L:=l+1) (k:=k+1)
  let C (θ : S) := (crossoverBulkSpatialRadialCoefficients z T a ε Q V₀ Y θ *
    (∏ i∈Finset.univ \ G,crossoverBulkOrdinaryRadialSiteTest (w:ℝ) n z Y i (b θ i)) *
    ∏ i∈G \ D, ∫ R,ginibreRadialMonomial (b θ i) (R-Ξ i) ∂ginibreScaledWishartLaw (w:ℝ) (k+1+n) (k+1))
  have h (θ : S) :
      (∏ i∈D,crossoverRadialContourDifference (w:ℝ) n (Ξ i) (b θ i)) =
        ∏ i : D,crossoverRadialContourDifference (w:ℝ) n (Ξ i.val) (b θ i.val) :=
    (Finset.prod_coe_sort _ _).symm
  change (∑ θ,C θ*∏ i∈D,crossoverRadialContourDifference (w:ℝ) n (Ξ i) (b θ i))=_
  simp_rw [h]
  rw [sum_prod_crossoverRadialContourDifference_sector D (Nat.succ_pos k) w hw n Ξ b C]
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg ((∏ i : D,crossoverRadialContourGridWeight (w:ℝ) n (Ξ i.val) (t i))*·)
  exact (integral_crossoverBulkMixedRadial_eq_marked_sector hL w hw n z T a ε Q V₀ Y he hz
    G D (Finset.mem_powerset.mp hD) Ξ t).symm

end NHBandPoisson
