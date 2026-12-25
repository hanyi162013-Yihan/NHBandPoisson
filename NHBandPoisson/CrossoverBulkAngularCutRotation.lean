module

public import NHBandPoisson.CrossoverBulkClosedAngularIntegral
public import NHBandPoisson.CrossoverCompactAngularSectorRotation

/-! Rotate a chosen damaged step into the closing position while
retaining the complete bulk precision on the open runs. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n+1)
local notation "U[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

def crossoverBulkAngularCutIncrementSet {k n : ℕ} (D : Finset J[n]) (q : ℝ) (d : J[n]→ℝ) :
    Set (J[n]→U[k]) :=
  {x | (∀ i∉D,ginibreAngularStepEnergy (x i)<q) ∧ (∀ i∈D,d i≤ginibreAngularStepEnergy (x i))}

def crossoverBulkAngularCutIncrementsWeight {k n : ℕ}
    (D : Finset J[n]) (W : ℕ) (q₀ c q B : ℝ) (d : J[n]→ℝ) (x : J[n]→U[k]) : ℝ≥0∞ := by
  classical
  exact (crossoverBulkAngularCutIncrementSet D q d).indicator (fun y ↦ ENNReal.ofReal
    ((∏ i,if i∈crossoverCompactDamagedPairSet D then
      Real.exp (-c*(W:ℝ)*(ginibreAngularStepEnergy (y ((finRotate (n+1)).symm i))+
        ginibreAngularStepEnergy (y i)))
      else crossoverBulkOrdinaryAngularSiteWeight q₀ W (crossoverCompactAngularSiteOfIncrements y i))*
      Real.exp (2*B*∑ i,ginibreAngularStepEnergy (y i)))) x

theorem measurable_crossoverBulkOrdinaryAngularSiteWeight {k : ℕ} (q : ℝ) (W : ℕ) :
    Measurable (crossoverBulkOrdinaryAngularSiteWeight (k:=k) q W) := by
  have hInv : Measurable (fun A : Matrix (Fin k) (Fin k) ℂ ↦ A⁻¹) := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv]
    exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable
  exact (continuous_id.matrix_det.measurable.norm.pow_const W).mul
    (((Complex.continuous_re.comp continuous_id.matrix_trace).measurable.comp
      (hInv.sub_const _)).const_mul _).exp

set_option maxHeartbeats 4100000 in
theorem measurable_crossoverBulkAngularCutIncrementsWeight {k n : ℕ}
    (D : Finset J[n]) (W : ℕ) (q₀ c q B : ℝ) (d : J[n]→ℝ) :
    Measurable (crossoverBulkAngularCutIncrementsWeight (k:=k) D W q₀ c q B d) := by
  classical
  have hStep (i : J[n]) : Measurable (fun x : J[n]→U[k] ↦ ginibreAngularStepEnergy (x i)) :=
    measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)
  have hS : MeasurableSet (crossoverBulkAngularCutIncrementSet (k:=k) D q d) := by
    rw [show crossoverBulkAngularCutIncrementSet (k:=k) D q d =
      ⋂ i : J[n], {x | if i∈D then d i≤ginibreAngularStepEnergy (x i)
        else ginibreAngularStepEnergy (x i)<q} by
      ext x
      simp only [crossoverBulkAngularCutIncrementSet,Set.mem_ofPred_eq,Set.mem_iInter]
      constructor
      · intro h i
        split_ifs with hi
        · exact h.2 i hi
        · exact h.1 i hi
      · intro h
        exact ⟨fun i hi ↦ by simpa only [ite_eq_right hi] using h i,
          fun i hi ↦ by simpa only [ite_eq_left hi] using h i⟩]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i∈D
    · simpa only [ite_eq_left hi] using measurableSet_le measurable_const (hStep i)
    · simpa only [ite_eq_right hi] using measurableSet_lt (hStep i) measurable_const
  have hProd : Measurable (fun y : J[n]→U[k] ↦ ∏ i,
      if i∈crossoverCompactDamagedPairSet D then Real.exp (-c*(W:ℝ)*
        (ginibreAngularStepEnergy (y ((finRotate (n+1)).symm i))+ginibreAngularStepEnergy (y i)))
      else crossoverBulkOrdinaryAngularSiteWeight q₀ W (crossoverCompactAngularSiteOfIncrements y i)) := by
    apply Finset.measurable_fun_prod
    intro i _
    by_cases hi : i∈crossoverCompactDamagedPairSet D
    · simp only [ite_eq_left hi]
      exact (((hStep _).add (hStep i)).const_mul _).exp
    · simp only [ite_eq_right hi]
      exact (measurable_crossoverBulkOrdinaryAngularSiteWeight q₀ W).comp
        (continuous_crossoverCompactAngularSiteOfIncrements i).measurable
  exact ((hProd.mul (((Finset.measurable_fun_sum _ fun i _ ↦ hStep i).const_mul _).exp)).ennreal_ofReal).indicator hS

set_option maxHeartbeats 4900000 in
theorem crossoverBulkClosedAngularCutWeight_eq_increments {k n : ℕ}
    (hL : 3≤n+1) (D : Finset J[n]) (W : ℕ) (q₀ c q B : ℝ) (d : J[n]→ℝ) (x : Fin n→U[k]) :
    crossoverBulkClosedAngularCutWeight D W q₀ c q B d x =
      crossoverBulkAngularCutIncrementsWeight D W q₀ c q B d (ginibreClosedIncrements x) := by
  classical
  let γ := ginibreClosedIncrements x
  let Y := ginibreClosedHeightReadout (1:U[k]) γ
  have hγ (i : J[n]) : ginibreRingAngularIncrement Y i=γ i :=
    congrFun (ginibreCyclicHeightIncrements_readout (1:U[k]) γ (ginibreOrderedFinProduct_closedIncrements x)) i
  have hDet (i : J[n]) : ginibreRingRadialAngularFactor Y i=crossoverCompactAngularSiteOfIncrements γ i := by
    rw [ginibreRingRadialAngularFactor_eq_crossoverCompactIncrements hL Y i,show
      ginibreRingAngularIncrement Y=γ from funext hγ]
  have hGap (i : J[n]) : ginibreRingAngularGap Y i =
      ginibreAngularStepEnergy (γ ((finRotate (n+1)).symm i))+ginibreAngularStepEnergy (γ i) := by
    rw [ginibreRingAngularGap_eq_energies,hγ,hγ]
  by_cases hx : x∈crossoverCompactClosedAngularCutSector (k:=k) D q d
  · have hx' : γ∈crossoverBulkAngularCutIncrementSet D q d := hx
    rw [crossoverBulkClosedAngularCutWeight,crossoverBulkAngularCutIncrementsWeight,indicator_of_mem hx,indicator_of_mem hx']
    change ENNReal.ofReal (crossoverBulkOrdinaryIntactAngularWeight _ W q₀ c Y*
      Real.exp (B*∑ i,ginibreRingAngularGap Y i))=_
    have hSum : B*(∑ i,ginibreRingAngularGap Y i)=2*B*(∑ i,ginibreAngularStepEnergy (γ i)) := by
      rw [sum_ginibreRingAngularGap]
      simp_rw [hγ]
      ring
    rw [hSum]
    apply congrArg ENNReal.ofReal
    apply congrArg (fun y : ℝ ↦ y * Real.exp (2*B*∑ i,ginibreAngularStepEnergy (γ i)))
    let E := crossoverCompactDamagedPairSet D
    let f (i : J[n]) := if i∈E then
      Real.exp (-c*(W:ℝ)*(ginibreAngularStepEnergy (γ ((finRotate (n+1)).symm i))+
        ginibreAngularStepEnergy (γ i)))
      else crossoverBulkOrdinaryAngularSiteWeight q₀ W (crossoverCompactAngularSiteOfIncrements γ i)
    change crossoverBulkOrdinaryIntactAngularWeight E W q₀ c Y = ∏ i,f i
    unfold crossoverBulkOrdinaryIntactAngularWeight
    rw [← Finset.prod_sdiff (f:=f) (Finset.subset_univ E)]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      simp only [f,ite_eq_right (Finset.mem_sdiff.mp hi).2,hDet]
    · rw [Finset.mul_sum,Real.exp_sum]
      apply Finset.prod_congr rfl
      intro i hi
      simp only [f,ite_eq_left hi,hGap]
  · have hx' : γ∉crossoverBulkAngularCutIncrementSet D q d := hx
    rw [crossoverBulkClosedAngularCutWeight,crossoverBulkAngularCutIncrementsWeight,indicator_of_notMem hx,indicator_of_notMem hx']

set_option maxHeartbeats 4200000 in
theorem crossoverBulkAngularCutIncrementsWeight_rotate {k n : ℕ}
    (s : J[n]) (D : Finset J[n]) (W : ℕ) (q₀ c q B : ℝ) (d : J[n]→ℝ) (x : J[n]→U[k]) :
    crossoverBulkAngularCutIncrementsWeight (D.map (finCycle s).symm.toEmbedding) W q₀ c q B
      (d ∘ finCycle s) (x ∘ finCycle s) =
      crossoverBulkAngularCutIncrementsWeight D W q₀ c q B d x := by
  classical
  let e := finCycle s
  let D' := D.map e.symm.toEmbedding
  let p := (finRotate (n+1)).symm
  have hMem (i : J[n]) : i∈D' ↔ e i∈D := by simp [D']
  have hComm (i : J[n]) : e (p i)=p (e i) := by
    simp only [p,e,finCycle_apply,finRotate_symm_apply]
    abel
  have hPairs (i : J[n]) : i∈crossoverCompactDamagedPairSet D' ↔ e i∈crossoverCompactDamagedPairSet D := by
    simp only [crossoverCompactDamagedPairSet,crossoverPositiveRegularEdges,Finset.mem_sdiff,
      Finset.mem_univ,true_and,Finset.mem_filter,← hComm i,hMem,p]
  have hSite (i : J[n]) : crossoverCompactAngularSiteOfIncrements (x ∘ e) i =
      crossoverCompactAngularSiteOfIncrements x (e i) := by
    simp only [crossoverCompactAngularSiteOfIncrements,Function.comp_apply,← hComm i,p]
  have hSector : x ∘ e∈crossoverBulkAngularCutIncrementSet D' q (d ∘ e) ↔ x∈crossoverBulkAngularCutIncrementSet D q d := by
    unfold crossoverBulkAngularCutIncrementSet
    simp only [Set.mem_ofPred_eq,Function.comp_apply,hMem]
    exact and_congr (e.forall_congr_right (q:=fun i ↦ i∉D → ginibreAngularStepEnergy (x i)<q))
      (e.forall_congr_right (q:=fun i ↦ i∈D → d i≤ginibreAngularStepEnergy (x i)))
  unfold crossoverBulkAngularCutIncrementsWeight
  by_cases hx : x∈crossoverBulkAngularCutIncrementSet D q d
  · rw [indicator_of_mem (hSector.mpr hx),indicator_of_mem hx]
    congr 2
    · refine (Finset.prod_congr rfl (fun i _ ↦ ?_)).trans (Equiv.prod_comp e _)
      change (if i∈crossoverCompactDamagedPairSet D' then _ else _) =
        (if e i∈crossoverCompactDamagedPairSet D then _ else _)
      simp only [Function.comp_apply,← hComm i,hSite i,hPairs i,p]
    · exact congrArg (fun y : ℝ ↦ Real.exp (2*B*y))
        (Equiv.sum_comp e (fun i ↦ ginibreAngularStepEnergy (x i)))
  · rw [indicator_of_notMem (fun h ↦ hx (hSector.mp h)),indicator_of_notMem hx]

set_option maxHeartbeats 5200000 in
theorem exists_crossoverBulkAngularCutSectorIntegral_le (k : ℕ) {δ₀ c p G : ℝ}
    (hδ₀ : 0<δ₀) (hδ₁ : δ₀≤1) (hc : 0<c) (hp : 0<p) (hG : 0≤G) :
    ∃ q C C₀ W₀ a : ℝ, 0<q ∧ 0<C ∧ 0<C₀ ∧ 0<W₀ ∧ 0<a ∧
      ∀ (n W : ℕ) (q₀ : ℝ),0≤q₀ → q₀≤1-δ₀ → 3≤n+1 → W₀≤(W:ℝ) → p*W+2*G≤c*W →
      ∀ (D : Finset J[n]) (j : J[n]),j∈D → ∀ q'≤q, ∀ δ : J[n]→ℝ,
      let d := Fintype.card (GinibreHermitianComponent (k+1))
      let θ := ENNReal.ofReal (ginibreFlatCompactVolumeConstant (k+1))
      let V := ENNReal.ofReal (Real.sqrt (Real.pi/W))^d
      let Z := (∫⁻ y : Fin n→ℝ,ginibreScalarTangentFreeWeight q₀ (W:ℝ) y)^d
      let P := ENNReal.ofReal (Real.sqrt ((min (δ₀/9) a)⁻¹ ^ (3*D.card)))^d
      let R := ENNReal.ofReal (Real.sqrt (3*Real.pi*(n+1:ℝ)/(W*(1-q₀))))^d
      (∫⁻ x : Fin n→U[k],crossoverBulkClosedAngularCutWeight D W q₀ c q' G δ x
        ∂Measure.pi (fun _ ↦ complexUnitaryHaar (Fin (k+1)))) ≤
      ENNReal.ofReal (Real.exp (-(p*W)*δ j)) *
        (V⁻¹ * (∏ i ∈ D.erase j, ENNReal.ofReal (C₀*Real.exp (-(p/2)*(W:ℝ)*δ i))*θ⁻¹) *
          ENNReal.ofReal (Real.exp (C*((n+1:ℝ)/W))) * P * R * (θ^n*Z)) := by
  classical
  obtain ⟨q,C,C₀,W₀,a,hq,hC,hC₀,hW₀,ha,H⟩ :=
    exists_crossoverBulkClosedAngularCutIntegral_le k hδ₀ hδ₁ hc hp hG
  refine ⟨q,C,C₀,W₀,a,hq,hC,hC₀,hW₀,ha,?_⟩
  intro n W q₀ hq₀ hBulk hL hW hRate D j hj q' hq' δ d θ V Z P R
  let s := j-Fin.last n
  let e := finCycle s
  let D' := D.map e.symm.toEmbedding
  have hLast : e (Fin.last n)=j := by simp only [e,s,finCycle_apply]; abel
  have hD' : Fin.last n∈D' := by simpa [D',hLast] using hj
  let μ := Measure.pi (fun _ : Fin n ↦ complexUnitaryHaar (Fin (k+1)))
  let f := crossoverBulkAngularCutIncrementsWeight (k:=k) D' W q₀ c q' G (δ ∘ e)
  have hRot : (∫⁻ x : Fin n→U[k],crossoverBulkClosedAngularCutWeight D W q₀ c q' G δ x ∂μ) =
      ∫⁻ x : Fin n→U[k],crossoverBulkClosedAngularCutWeight D' W q₀ c q' G (δ ∘ e) x ∂μ := by
    simp_rw [crossoverBulkClosedAngularCutWeight_eq_increments hL]
    calc
      _ = ∫⁻ x : Fin n→U[k], f (ginibreClosedIncrements x ∘ e) ∂μ :=
        lintegral_congr fun x ↦ (crossoverBulkAngularCutIncrementsWeight_rotate
          s D W q₀ c q' G δ (ginibreClosedIncrements x)).symm
      _ = _ := lintegral_crossoverCompactClosedIncrements_cycle (k+1) n s f
        (measurable_crossoverBulkAngularCutIncrementsWeight D' W q₀ c q' G (δ ∘ e))
  rw [hRot]
  have hErase : (D'.erase (Fin.last n)).map e.toEmbedding = D.erase j := by
    ext i
    simp [D',Finset.mem_erase, ← hLast]
  have hProduct :
      (∏ i : D'.erase (Fin.last n), ENNReal.ofReal (C₀*Real.exp (-(p/2)*(W:ℝ)*(δ ∘ e) i.val))*θ⁻¹) =
        ∏ i ∈ D.erase j, ENNReal.ofReal (C₀*Real.exp (-(p/2)*(W:ℝ)*δ i))*θ⁻¹ := by
    let F i := ENNReal.ofReal (C₀*Real.exp (-(p/2)*(W:ℝ)*δ i))*θ⁻¹
    change (∏ i : D'.erase (Fin.last n), F (e i.val)) = ∏ i ∈ D.erase j,F i
    calc
      _ = ∏ i ∈ D'.erase (Fin.last n),F (e i) :=
        Finset.prod_coe_sort _ (fun i : J[n] ↦ F (e i))
      _ = _ := by rw [← hErase,Finset.prod_map]; rfl
  have h := H n W q₀ hq₀ hBulk hL hW hRate D' hD' q' hq' (δ ∘ e)
  dsimp only at h
  rw [Function.comp_apply, hLast, hProduct, show D'.card = D.card from Finset.card_map _] at h
  exact h

end NHBandPoisson
