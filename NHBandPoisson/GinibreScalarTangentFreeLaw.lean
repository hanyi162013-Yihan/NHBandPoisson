module

public import NHBandPoisson.GinibreFrameTangentPartitionProduct
public import NHBandPoisson.GinibreFrameClosingRowWeights

/-! The diagonal bridge has the normalized scalar tangent density in
its free increments, with the last increment given by additive closure. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {n : ℕ}

def ginibreScalarTangentFreeWeight (q W : ℝ) (a : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-W*quadraticRingEnergy q
    (Fin.snoc a (-∑ i, a i))))

theorem ginibreScalarTangentFreeWeight_eq_diagonal (q W : ℝ) (a : Fin n → ℝ) :
    ginibreScalarTangentFreeWeight q W a =
      ENNReal.ofReal (Real.exp (-W*quadraticRingEnergy q (fun j ↦
        2*ginibreFrameClosingRowLogDiagonal a j))) := by
  have he : Fin.snoc a (-∑ i, a i) = fun j ↦ 2*ginibreFrameClosingRowLogDiagonal a j := by
    funext j
    unfold ginibreFrameClosingRowLogDiagonal
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [Fin.snoc_last,Fin.snoc_last,← Finset.sum_div]
      ring
    · rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
      ring
  rw [ginibreScalarTangentFreeWeight,he]

theorem measurable_ginibreScalarTangentFreeWeight (q W : ℝ) :
    Measurable (ginibreScalarTangentFreeWeight (n:=n) q W) := by
  have hC : Continuous (fun a : Fin n → ℝ ↦ Fin.snoc (α:=fun _ ↦ ℝ) a (-∑ i, a i)) := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]
      fun_prop
    · simp only [Fin.snoc_castSucc]
      exact continuous_apply j
  have hE : Continuous (quadraticRingEnergy (ℓ:=n+1) q) := by
    simp only [funext (quadraticRingEnergy_eq q)]
    fun_prop
  exact (Real.continuous_exp.comp ((hE.comp hC).const_mul (-W))).measurable.ennreal_ofReal

private theorem ginibreScalarTangentFreeWeight_readout (q W : ℝ) (x : RingIncrements (n+1)) :
    ginibreScalarTangentFreeWeight q W (ringFreeIncrements x)=quadraticRingIncrementWeight q W x := by
  have he : Fin.snoc (ringFreeIncrements x) (-∑ i, ringFreeIncrements x i) = x.val := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have h := x.property
      change (∑ i, x.val i)=0 at h
      rw [Fin.sum_univ_castSucc] at h
      rw [Fin.snoc_last]
      change -(∑ i : Fin n, x.val i.castSucc)=x.val (Fin.last n)
      linarith only [h]
    · rw [Fin.snoc_castSucc]
      rfl
  rw [ginibreScalarTangentFreeWeight,quadraticRingIncrementWeight,he]

theorem ginibreScalarTangentPartition_eq_lintegral_free (l : ℕ) (q W : ℝ) :
    ginibreScalarTangentPartition l q W =
      ∫⁻ z : Fin l → ℝ, ginibreScalarTangentFreeWeight q W z := by
  have hP : MeasurePreserving (ringFreeIncrements (n:=l)) (pinnedIncrementMeasure l) volume :=
    ⟨continuous_ringFreeIncrements.measurable,map_pinnedIncrementMeasure_ringFreeIncrements l⟩
  unfold ginibreScalarTangentPartition
  rw [← hP.lintegral_comp (measurable_ginibreScalarTangentFreeWeight q W)]
  exact lintegral_congr fun x ↦ (ginibreScalarTangentFreeWeight_readout q W x).symm

theorem ginibreScalarTangentFreeLaw_density {q δ W : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hW : 0<W) (n : ℕ) :
    let Z := ginibreScalarTangentPartition n q W
    Z≠0 ∧ Z≠⊤ ∧
      (quadraticRingGaussianIncrementLaw q W n : Measure (RingIncrements (n+1))).map ringFreeIncrements =
        Z⁻¹ • volume.withDensity (ginibreScalarTangentFreeWeight q W) := by
  intro Z
  let μ := (quadraticRingGaussianIncrementLaw q W n : Measure (RingIncrements (n+1)))
  let g := quadraticRingIncrementWeight (ℓ:=n+1) q W
  let f := ginibreScalarTangentFreeWeight (n:=n) q W
  obtain ⟨c,hc₀,hc₁,hμ⟩ := exists_quadraticRingGaussianIncrementLaw_eq_density hq hδ hδ' hBulk hW n
  have hZ : 1=c*Z := by
    have h := congrArg (fun m : Measure (RingIncrements (n+1)) ↦ m Set.univ) hμ
    rw [measure_univ,Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h
    exact h
  have hInv := congrArg (fun w : ℝ≥0∞ ↦ c⁻¹*w) hZ
  rw [mul_one,← mul_assoc,ENNReal.inv_mul_cancel hc₀ hc₁,one_mul] at hInv
  have hP : MeasurePreserving (ringFreeIncrements (n:=n)) (pinnedIncrementMeasure n) volume :=
    ⟨continuous_ringFreeIncrements.measurable,map_pinnedIncrementMeasure_ringFreeIncrements n⟩
  have hGF : g=f ∘ ringFreeIncrements := funext fun x ↦
    (ginibreScalarTangentFreeWeight_readout q W x).symm
  refine ⟨hInv ▸ ENNReal.inv_ne_zero.mpr hc₁,hInv ▸ ENNReal.inv_ne_top.mpr hc₀,?_⟩
  change μ.map ringFreeIncrements=Z⁻¹ • volume.withDensity f
  rw [show μ=_ from hμ,show quadraticRingIncrementWeight (ℓ:=n+1) q W=g from rfl,hGF,
    Measure.map_smul _ hP.measurable.aemeasurable,
    map_withDensity_comp_of_measurePreserving hP (measurable_ginibreScalarTangentFreeWeight q W),
    ← hInv,inv_inv]

end NHBandPoisson
