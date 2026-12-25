module

public import NHBandPoisson.GinibreApproximateIdentity
public import NHBandPoisson.GinibreLocalAngularAlgebra
public import NHBandPoisson.GinibreCyclicAngularPenalty
public import NHBandPoisson.UnitaryHaarSymmetries
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Hilbert–Schmidt neighborhoods give a central approximate identity for probability Haar. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

theorem continuous_ginibreAngularStepEnergy : Continuous (ginibreAngularStepEnergy (k:=k)) := by
  have h : Continuous (fun u : U ↦ u.val-(1:M)) := continuous_subtype_val.sub continuous_const
  unfold ginibreAngularStepEnergy
  simp only [ginibreHilbertSchmidtSq_eq_sum]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (((continuous_apply j).comp ((continuous_apply i).comp h)).norm.pow 2)

theorem ginibreAngularStepEnergy_conj (a u : U) :
    ginibreAngularStepEnergy (a*u*a⁻¹)=ginibreAngularStepEnergy u := by
  have ha : a.val*a.valᴴ=1 := Unitary.mul_star_self_of_mem a.property
  have hb : a.valᴴ*a.val=1 := Unitary.star_mul_self_of_mem a.property
  let X : M := u.val-1
  have h : (a*u*a⁻¹ : U).val-1=a.val*X*a.valᴴ := by
    change (a.val*u.val)*a.valᴴ-1=a.val*(u.val-1)*a.valᴴ
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,ha]
  unfold ginibreAngularStepEnergy
  rw [h]
  change ginibreHilbertSchmidtSq (a.val*X*a.valᴴ)=ginibreHilbertSchmidtSq X
  unfold ginibreHilbertSchmidtSq
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hh : a.val*(Xᴴ*a.valᴴ)*(a.val*X*a.valᴴ)=a.val*(Xᴴ*X)*a.valᴴ := by
    calc
      _ = a.val*Xᴴ*(a.valᴴ*a.val)*X*a.valᴴ := by noncomm_ring
      _ = _ := by rw [hb,Matrix.mul_one,Matrix.mul_assoc a.val Xᴴ X]
  rw [hh,Matrix.trace_mul_comm,← Matrix.mul_assoc,hb,Matrix.one_mul]

def ginibreUnitaryCentralNeighborhood (j : ℕ) : Set U :=
  {u | ginibreAngularStepEnergy u<1/((j:ℝ)+1)}

def ginibreUnitaryCentralKernel (j : ℕ) : U → ℝ≥0∞ :=
  ginibreRestrictionDensity (complexUnitaryHaar F) (ginibreUnitaryCentralNeighborhood j)

private theorem isOpen_ginibreUnitaryCentralNeighborhood (j : ℕ) :
    IsOpen (ginibreUnitaryCentralNeighborhood (k:=k) j) :=
  continuous_ginibreAngularStepEnergy.isOpen_preimage _ isOpen_Iio

private theorem one_mem_ginibreUnitaryCentralNeighborhood (j : ℕ) :
    (1:U) ∈ ginibreUnitaryCentralNeighborhood j := by
  change ginibreHilbertSchmidtSq ((1:M)-1)<1/((j:ℝ)+1)
  have h : ginibreHilbertSchmidtSq (0:M)=0 := by simp [ginibreHilbertSchmidtSq_eq_sum]
  rw [sub_self,h]
  positivity

private theorem eventually_ginibreUnitaryCentralNeighborhood_subset
    (s : Set U) (hs : s ∈ 𝓝 (1:U)) :
    ∀ᶠ j in atTop, ginibreUnitaryCentralNeighborhood j ⊆ s := by
  rw [show 𝓝 (1:U)=comap (Subtype.val : U → M) (𝓝 (1:M)) from nhds_subtype_eq_comap] at hs
  obtain ⟨A,hA,hSub⟩ := mem_comap.mp hs
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp hA
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually
    (Iio_mem_nhds (sq_pos_of_pos hr))
  filter_upwards [h] with j hj
  intro u hu
  apply hSub
  apply hB
  rw [Metric.mem_ball,dist_eq_norm]
  have hU : ginibreAngularStepEnergy u<1/((j:ℝ)+1) := hu
  have hNorm : ‖u.val-1‖^2≤ginibreAngularStepEnergy u :=
    sq_norm_le_ginibreHilbertSchmidtSq (u.val-1)
  have ht : ginibreAngularStepEnergy u<r^2 := hU.trans hj
  exact (sq_lt_sq₀ (norm_nonneg _) hr.le).mp (hNorm.trans_lt ht)

theorem measurable_ginibreUnitaryCentralKernel (j : ℕ) :
    Measurable (ginibreUnitaryCentralKernel (k:=k) j) :=
  measurable_ginibreRestrictionDensity _ (isOpen_ginibreUnitaryCentralNeighborhood j).measurableSet

theorem ginibreUnitaryCentralKernel_conj (j : ℕ) (a u : U) :
    ginibreUnitaryCentralKernel j (a*u*a⁻¹)=ginibreUnitaryCentralKernel j u := by
  classical
  have h : a*u*a⁻¹ ∈ ginibreUnitaryCentralNeighborhood j ↔
      u ∈ ginibreUnitaryCentralNeighborhood j := by
    change (ginibreAngularStepEnergy (a*u*a⁻¹)<_) ↔ _
    rw [ginibreAngularStepEnergy_conj]
    rfl
  simp only [ginibreUnitaryCentralKernel,ginibreRestrictionDensity,Set.indicator,h]

private theorem volume_ginibreUnitaryCentralNeighborhood_ne_zero (j : ℕ) :
    complexUnitaryHaar F (ginibreUnitaryCentralNeighborhood j)≠0 := by
  let μ := complexUnitaryHaar F
  let : IsOpenPosMeasure μ := by
    dsimp only [μ]
    rw [complexUnitaryHaar_eq_haarMeasure]
    infer_instance
  exact ((isOpen_ginibreUnitaryCentralNeighborhood j).measure_pos μ
    ⟨1,one_mem_ginibreUnitaryCentralNeighborhood j⟩).ne'

theorem isProbabilityMeasure_ginibreUnitaryCentralKernel (j : ℕ) :
    IsProbabilityMeasure ((complexUnitaryHaar F).withDensity (ginibreUnitaryCentralKernel j)) :=
  isProbabilityMeasure_ginibreRestrictionDensity _
    (isOpen_ginibreUnitaryCentralNeighborhood j).measurableSet
    (volume_ginibreUnitaryCentralNeighborhood_ne_zero j) (measure_ne_top _ _)

theorem tendsto_lintegral_ginibreUnitaryCentralKernel (f : U → ℝ≥0∞) (hf : Continuous f) :
    Tendsto (fun j ↦ ∫⁻ u, f u ∂(complexUnitaryHaar F).withDensity (ginibreUnitaryCentralKernel j))
      atTop (𝓝 (f 1)) :=
  tendsto_lintegral_ginibreRestrictionDensity _ ginibreUnitaryCentralNeighborhood 1
    (fun j ↦ (isOpen_ginibreUnitaryCentralNeighborhood j).measurableSet)
    volume_ginibreUnitaryCentralNeighborhood_ne_zero (fun _ ↦ measure_ne_top _ _)
    eventually_ginibreUnitaryCentralNeighborhood_subset f hf

theorem tendsto_lintegral_ginibreUnitaryClosedConstraint (n : ℕ)
    (f : (Fin (n+1) → U) → ℝ≥0∞) (hf : Continuous f) {C : ℝ≥0∞}
    (hC : C≠⊤) (hBound : ∀ x, f x≤C) :
    Tendsto (fun j ↦ ∫⁻ x : Fin (n+1) → U, f x*ginibreUnitaryCentralKernel j (ginibreOrderedFinProduct x)
      ∂Measure.pi (fun _ : Fin (n+1) ↦ complexUnitaryHaar F)) atTop
        (𝓝 (∫⁻ x : Fin n → U, f (ginibreClosedIncrements x)
          ∂Measure.pi (fun _ : Fin n ↦ complexUnitaryHaar F))) := by
  let : ∀ j, IsProbabilityMeasure ((complexUnitaryHaar F).withDensity (ginibreUnitaryCentralKernel j)) :=
    isProbabilityMeasure_ginibreUnitaryCentralKernel
  exact tendsto_lintegral_ginibreClosureSmoothing _ n _ measurable_ginibreUnitaryCentralKernel
    (fun g hg _ ↦ tendsto_lintegral_ginibreUnitaryCentralKernel g hg) f hf hf.measurable hC hBound

end NHBandPoisson
