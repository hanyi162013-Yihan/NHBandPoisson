module

public import NHBandPoisson.CrossoverPinnedScalarReferenceLaw
public import NHBandPoisson.CrossoverRankOneAdmissibleWindings

/-! The paired pinned reference has the product quadratic density
on the free scalar coordinates, before applying the winding translation. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {l : ℕ}
local notation "Ω" => (Fin (l+1) → ℝ) × (Fin (l+1) → ℝ)
local notation "V" => (Fin l → ℝ) × (Fin l → ℝ)

def crossoverRankOneFreeReferenceCoordinates (q W : ℝ) (x : Ω) : V :=
  (fun i ↦ crossoverRankOneScalarReference q W x.1 i.castSucc,
   fun i ↦ crossoverRankOneScalarReference q W x.2 i.castSucc)

theorem continuous_crossoverRankOneFreeReferenceCoordinates (q W : ℝ) :
    Continuous (crossoverRankOneFreeReferenceCoordinates (l:=l) q W) := by
  have h : Continuous (fun x : Fin (l+1) → ℝ ↦
      fun i : Fin l ↦ crossoverRankOneScalarReference q W x i.castSucc) :=
    continuous_pi fun i ↦ (continuous_apply i.castSucc).comp (continuous_crossoverRankOneScalarReference _ _)
  exact (h.comp continuous_fst).prodMk (h.comp continuous_snd)

def crossoverRankOneMixedFreeReferenceCoordinates (q q' W : ℝ) (x : Ω) : V :=
  (fun i ↦ crossoverRankOneScalarReference q W x.1 i.castSucc,
   fun i ↦ crossoverRankOneScalarReference q' W x.2 i.castSucc)

theorem continuous_crossoverRankOneMixedFreeReferenceCoordinates (q q' W : ℝ) :
    Continuous (crossoverRankOneMixedFreeReferenceCoordinates (l:=l) q q' W) := by
  have h (u : ℝ) : Continuous (fun x : Fin (l+1) → ℝ ↦
      fun i : Fin l ↦ crossoverRankOneScalarReference u W x i.castSucc) :=
    continuous_pi fun i ↦ (continuous_apply i.castSucc).comp (continuous_crossoverRankOneScalarReference _ _)
  exact ((h q).comp continuous_fst).prodMk ((h q').comp continuous_snd)

set_option maxHeartbeats 1800000 in
theorem map_crossoverRankOneMixedFreeReferenceCoordinates_eq_density
    {q q' δ W : ℝ} (hq : 0≤q) (hq' : 0≤q') (hδ : 0<δ) (hδ₁ : δ≤1)
    (hBulk : q≤1-δ) (hBulk' : q'≤1-δ) (hW : 0<W) (hL : 2≤l+1) :
    let Z := ginibreScalarTangentPartition l q W
    let Z' := ginibreScalarTangentPartition l q' W
    let ν := crossoverGaussianBlockLaw (l+1)
    let α := (volume : Measure (Fin l → ℝ))
    let f := ginibreScalarTangentFreeWeight (n:=l) q W
    let f' := ginibreScalarTangentFreeWeight (n:=l) q' W
    Z≠0 ∧ Z≠⊤ ∧ Z'≠0 ∧ Z'≠⊤ ∧
      (ν.prod ν).map (crossoverRankOneMixedFreeReferenceCoordinates q q' W) =
        (Z⁻¹*(Z')⁻¹) • (α.prod α).withDensity (fun x : V ↦ f x.1*f' x.2) := by
  intro Z Z' ν α f f'
  obtain ⟨h₀,hTop,h⟩ := map_crossoverPinnedScalarReference_free_eq_density hq hδ hδ₁ hBulk hW hL
  obtain ⟨h₀',hTop',h'⟩ := map_crossoverPinnedScalarReference_free_eq_density hq' hδ hδ₁ hBulk' hW hL
  let T (u : ℝ) (x : Fin (l+1) → ℝ) (i : Fin l) :=
    crossoverRankOneScalarReference u W x i.castSucc
  have hT (u : ℝ) : Measurable (T u) := (continuous_pi fun i : Fin l ↦
    (continuous_apply i.castSucc).comp (continuous_crossoverRankOneScalarReference u W)).measurable
  have hf : Measurable f := measurable_ginibreScalarTangentFreeWeight _ _
  have hf' : Measurable f' := measurable_ginibreScalarTangentFreeWeight _ _
  refine ⟨h₀,hTop,h₀',hTop',?_⟩
  change (ν.prod ν).map (Prod.map (T q) (T q')) = _
  have hqT : ν.map (T q)=Z⁻¹ • α.withDensity f := h
  have hqT' : ν.map (T q')=(Z')⁻¹ • α.withDensity f' := h'
  rw [← Measure.map_prod_map _ _ (hT q) (hT q'),hqT,hqT',
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,prod_withDensity hf hf']

set_option maxHeartbeats 1800000 in
theorem map_crossoverRankOneFreeReferenceCoordinates_eq_density
    {q δ W : ℝ} (hq : 0≤q) (hδ : 0<δ) (hδ₁ : δ≤1) (hBulk : q≤1-δ) (hW : 0<W)
    (hL : 2≤l+1) :
    let Z := ginibreScalarTangentPartition l q W
    let ν := crossoverGaussianBlockLaw (l+1)
    let α := (volume : Measure (Fin l → ℝ))
    let f := ginibreScalarTangentFreeWeight (n:=l) q W
    Z≠0 ∧ Z≠⊤ ∧
      (ν.prod ν).map (crossoverRankOneFreeReferenceCoordinates q W) =
        (Z⁻¹)^2 • (α.prod α).withDensity (fun x : V ↦ f x.1*f x.2) := by
  intro Z ν α f
  obtain ⟨h₀,hTop,_,_,h⟩ :=
    map_crossoverRankOneMixedFreeReferenceCoordinates_eq_density hq hq hδ hδ₁ hBulk hBulk hW hL
  refine ⟨h₀,hTop,?_⟩
  change (ν.prod ν).map (crossoverRankOneMixedFreeReferenceCoordinates q q W)=_
  rw [pow_two]
  exact h

theorem fin_snoc_free_eq_of_zero_sum (a : Fin (l+1) → ℝ) (h : (∑ i, a i)=0) :
    Fin.snoc (fun i : Fin l ↦ a i.castSucc) (-(∑ i : Fin l, a i.castSucc))=a := by
  rw [Fin.sum_univ_castSucc] at h
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · rw [Fin.snoc_last]
    linarith only [h]
  · rw [Fin.snoc_castSucc]

theorem crossoverPinnedScalarPair_free_of_sums (b y : Fin (l+1) → ℝ) (s : ℝ)
    (hb : (∑ i, b i)=0) (hy : (∑ i, y i)=s) :
    crossoverPinnedScalarPair s (fun i : Fin l ↦ (b i.castSucc,y i.castSucc))=fun i ↦ (b i,y i) := by
  rw [Fin.sum_univ_castSucc] at hb hy
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · unfold crossoverPinnedScalarPair crossoverPinnedLastPair
    rw [Fin.lastCases_last]
    apply Prod.ext <;> dsimp only <;> linarith only [hb,hy]
  · unfold crossoverPinnedScalarPair
    rw [Fin.lastCases_castSucc]

theorem crossoverRankOneWindingMean_mul_length (m : ℤ) :
    ((l+1:ℕ):ℝ)*crossoverRankOneWindingMean (l+1) m=2*Real.pi*(m:ℝ) := by
  unfold crossoverRankOneWindingMean
  field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)]

end NHBandPoisson
