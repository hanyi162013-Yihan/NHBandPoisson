module

public import NHBandPoisson.CrossoverBulkIntactAngularMass

/-! The relative angular sector bounds apply to the full cyclic Haar
heights that occur in the spatial determinant. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "U[" k "]" => ComplexUnitary (Fin (k+1))
local notation "K[" k "]" => GinibreHermitianComponent (k+1)

theorem crossoverCompactAngularDefectSector_eq_cutIncrementSet {k l : ℕ} (q : ℝ) (D : Finset J[l]) :
    {Y : J[l]→U[k] | crossoverCompactAngularDefectSet q (ginibreRingAngularIncrement Y)=D} =
      ginibreRingAngularIncrement ⁻¹' crossoverBulkAngularCutIncrementSet D q (fun _ ↦ q) := by
  classical
  ext Y
  change crossoverCompactAngularDefectSet q (ginibreRingAngularIncrement Y)=D ↔
    (∀ i∉D,ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)<q) ∧
    (∀ i∈D,q≤ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i))
  have hMem (i : J[l]) :
      i∈crossoverCompactAngularDefectSet q (ginibreRingAngularIncrement Y) ↔
      q≤ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i) := by
    simp [crossoverCompactAngularDefectSet]
  constructor
  · intro h
    rw [h] at hMem
    exact ⟨fun i hi ↦ lt_of_not_ge (fun hh ↦ hi ((hMem i).mpr hh)),
      fun i hi ↦ (hMem i).mp hi⟩
  · rintro ⟨hg,hb⟩
    ext i
    rw [hMem]
    exact ⟨fun hi ↦ Classical.byContradiction (fun hn ↦ (not_le_of_gt (hg i hn)) hi), hb i⟩

theorem measurableSet_crossoverBulkAngularHeightSector {k l : ℕ} (D : Finset J[l]) (q' : ℝ) :
    MeasurableSet {Y : J[l]→U[k] | crossoverCompactAngularDefectSet q' (ginibreRingAngularIncrement Y)=D} := by
  classical
  have hS : MeasurableSet (crossoverBulkAngularCutIncrementSet (k:=k) D q' (fun _ ↦ q')) := by
    unfold crossoverBulkAngularCutIncrementSet
    have hStep (i : J[l]) : Measurable (fun y : J[l]→U[k] ↦ ginibreAngularStepEnergy (y i)) :=
      measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)
    have hs : {y : J[l]→U[k] | (∀ i∉D,ginibreAngularStepEnergy (y i)<q') ∧
        (∀ i∈D,q'≤ginibreAngularStepEnergy (y i))} =
        ⋂ i : J[l], {y | if i∈D then q'≤ginibreAngularStepEnergy (y i) else ginibreAngularStepEnergy (y i)<q'} := by
      ext y
      simp only [mem_iInter,mem_ofPred_eq]
      constructor
      · intro h i
        split_ifs with hi
        · exact h.2 i hi
        · exact h.1 i hi
      · intro h
        exact ⟨fun i hi ↦ by simpa only [ite_eq_right hi] using h i,
          fun i hi ↦ by simpa only [ite_eq_left hi] using h i⟩
    rw [hs]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i∈D
    · simpa only [ite_eq_left hi] using measurableSet_le measurable_const (hStep i)
    · simpa only [ite_eq_right hi] using measurableSet_lt (hStep i) measurable_const
  rw [crossoverCompactAngularDefectSector_eq_cutIncrementSet q' D]
  exact measurable_ginibreCyclicHeightIncrements hS

set_option maxHeartbeats 4500000 in
theorem crossoverBulkAngularCutIncrementsWeight_eq_heightSector {k l : ℕ} (hL : 3≤l+1)
    (D : Finset J[l]) (n : ℕ) (q c q' G : ℝ) (Y : J[l]→U[k]) :
    crossoverBulkAngularCutIncrementsWeight D n q c q' G (fun _ ↦ q') (ginibreRingAngularIncrement Y) =
      ({Y : J[l]→U[k] | crossoverCompactAngularDefectSet q' (ginibreRingAngularIncrement Y)=D}).indicator
        (fun Y ↦ ENNReal.ofReal (crossoverBulkOrdinaryIntactAngularWeight
          (crossoverCompactDamagedPairSet D) n q c Y*Real.exp (G*∑ i,ginibreRingAngularGap Y i))) Y := by
  classical
  let γ := ginibreRingAngularIncrement Y
  let a := crossoverCompactDamagedPairSet D
  let S := {Y : J[l]→U[k] | crossoverCompactAngularDefectSet q' (ginibreRingAngularIncrement Y)=D}
  have hs : S=ginibreRingAngularIncrement ⁻¹' crossoverBulkAngularCutIncrementSet D q' (fun _ ↦ q') :=
    crossoverCompactAngularDefectSector_eq_cutIncrementSet q' D
  have hmem : γ∈crossoverBulkAngularCutIncrementSet D q' (fun _ ↦ q') ↔ Y∈S := by
    rw [hs]
    rfl
  let f (i : J[l]) :=
    if i∈a then Real.exp (-c*(n:ℝ)*(ginibreAngularStepEnergy (γ ((finRotate (l+1)).symm i))+
      ginibreAngularStepEnergy (γ i)))
    else crossoverBulkOrdinaryAngularSiteWeight q n (crossoverCompactAngularSiteOfIncrements γ i)
  unfold crossoverBulkAngularCutIncrementsWeight
  by_cases h : Y∈S
  · rw [indicator_of_mem (hmem.mpr h),indicator_of_mem h]
    have hG : G*(∑ i,ginibreRingAngularGap Y i)=2*G*(∑ i,ginibreAngularStepEnergy (γ i)) := by
      rw [sum_ginibreRingAngularGap]
      unfold γ
      ring
    change ENNReal.ofReal ((∏ i,f i)*Real.exp (2*G*∑ i,ginibreAngularStepEnergy (γ i))) =
      ENNReal.ofReal (crossoverBulkOrdinaryIntactAngularWeight a n q c Y*
        Real.exp (G*∑ i,ginibreRingAngularGap Y i))
    rw [hG]
    apply congrArg (fun u : ℝ ↦ ENNReal.ofReal (u*Real.exp (2*G*∑ i,ginibreAngularStepEnergy (γ i))))
    rw [← Finset.prod_sdiff (f:=f) (Finset.subset_univ a)]
    unfold crossoverBulkOrdinaryIntactAngularWeight
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      unfold f
      rw [ite_eq_right (Finset.mem_sdiff.mp hi).2,← ginibreRingRadialAngularFactor_eq_crossoverCompactIncrements hL]
    · rw [Finset.mul_sum,Real.exp_sum]
      apply Finset.prod_congr rfl
      intro i hi
      unfold f
      rw [ite_eq_left hi,ginibreRingAngularGap_eq_energies]
  · rw [indicator_of_notMem (fun hx ↦ h (hmem.mp hx)),indicator_of_notMem h]

theorem exists_crossoverBulkAngularHeightSector_relative_le (k : ℕ) {δ c G H : ℝ}
    (hδ : 0<δ) (hδ₁ : δ≤1) (hc : 0<c) (hcδ : c≤δ/36) (hG : 0≤G) (hH : 0<H) :
    ∃ q A B W₀ : ℝ,0<q ∧ 0<A ∧ 0<B ∧ 1≤W₀ ∧
      ∀ (l n : ℕ) (q₀ : ℝ),0≤q₀ → q₀≤1-δ → 3≤l+1 → W₀≤(n:ℝ) → (l+1:ℝ)≤H*n →
      ∀ (D : Finset J[l]) (q' : ℝ),0<q' → q'≤q →
      (∫⁻ Y : J[l]→U[k] in {Y | crossoverCompactAngularDefectSet q' (ginibreRingAngularIncrement Y)=D},
        ENNReal.ofReal (crossoverBulkOrdinaryIntactAngularWeight (crossoverCompactDamagedPairSet D)
          n q₀ c Y*Real.exp (G*∑ i,ginibreRingAngularGap Y i))
        ∂Measure.pi (fun _ ↦ complexUnitaryHaar (Fin (k+1)))) ≤
        ENNReal.ofReal (A*(n:ℝ)^Fintype.card K[k]*(B*Real.exp (-(c*q'/4)*(n:ℝ)))^D.card)*
          ENNReal.ofReal (ginibreAngularGaussianVolume (k+1) l q₀ (n:ℝ)) := by
  obtain ⟨q,A,B,W₀,hq,hA,hB,hW₀,HS⟩ := exists_crossoverBulkAngularSector_relative_le k hδ hδ₁ hc hcδ hG hH
  refine ⟨q,A,B,W₀,hq,hA,hB,hW₀,?_⟩
  intro l n q₀ hq₀ hb hL hW hAsp D q' hq' hq'q
  let f := crossoverBulkAngularCutIncrementsWeight (k:=k) D n q₀ c q' G (fun _ ↦ q')
  let S := {Y : J[l]→U[k] | crossoverCompactAngularDefectSet q' (ginibreRingAngularIncrement Y)=D}
  let μ := Measure.pi (fun _ : J[l] ↦ complexUnitaryHaar (Fin (k+1)))
  have hF : Measurable f := measurable_crossoverBulkAngularCutIncrementsWeight _ _ _ _ _ _ _
  have hMeas : MeasurableSet S := measurableSet_crossoverBulkAngularHeightSector D q'
  rw [← lintegral_indicator hMeas]
  refine (lintegral_congr (μ:=μ) fun Y ↦
    (crossoverBulkAngularCutIncrementsWeight_eq_heightSector hL D n q₀ c q' G Y).symm).le.trans ?_
  change (∫⁻ Y : J[l]→U[k], f (ginibreCyclicHeightIncrements Y) ∂μ)≤_
  rw [lintegral_crossoverCompactHaar_height_eq_closedIncrements (k+1) l f hF]
  refine (lintegral_congr fun x ↦ (crossoverBulkClosedAngularCutWeight_eq_increments
    hL D n q₀ c q' G (fun _ ↦ q') x).symm).le.trans ?_
  exact HS l n q₀ hq₀ hb hL hW hAsp D q' hq' hq'q

end NHBandPoisson
