module

public import NHBandPoisson.CrossoverArcBridgeMeshBorderZero
public import NHBandPoisson.CrossoverArcPairedBridgeL2

/-! At zero source, each of the two-site summands is one Gaussian
bridge increment with second moment bounded uniformly in both sites. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

theorem variance_crossoverArcBridge_single_increment_le {T : ℝ} (hT : 0≤T)
    (a b : unitInterval) :
    variance (crossoverArcBridgeIncrementSum (fun _ : Unit ↦ a) (fun _ : Unit ↦ b))
      (crossoverBrownianBridgePathLaw T : Measure P)≤T/4 := by
  have hOrdered (x y : unitInterval) (hxy : (x:ℝ)≤y) :=
    variance_crossoverBrownianBridge_disjoint_increment_sum_le hT
      (fun _ : Unit ↦ x) (fun _ : Unit ↦ y) (fun _ ↦ hxy)
      (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
  rcases le_total (a:ℝ) (b:ℝ) with hab | hba
  · exact hOrdered a b hab
  · have hEq : crossoverArcBridgeIncrementSum (fun _ : Unit ↦ a) (fun _ : Unit ↦ b)=
        (fun f ↦ -crossoverArcBridgeIncrementSum (fun _ : Unit ↦ b) (fun _ : Unit ↦ a) f) := by
      funext f
      simp [crossoverArcBridgeIncrementSum,neg_sub]
    rw [hEq,variance_fun_neg]
    exact hOrdered b a hba

set_option maxHeartbeats 1000000 in
theorem memLp_and_lpNorm_crossoverArcBridgeMeshBorder_zero_nat_le {T : ℝ} (hT : 0≤T)
    (d : ℝ) (n : ℕ) (m : ℤ) (k : ℕ) (hk : 1≤k) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    let F (f : P×P) := (crossoverArcBridgeMeshBorder 0 0 d m f n).det
    MemLp F (k:ℝ≥0∞) μ ∧ lpNorm F (k:ℝ≥0∞) μ≤Real.exp (T/8*k) := by
  intro μ F
  let δ : ℂ := ((1/(n+1):ℝ):ℂ)
  let t (j : Fin (n+1)) : unitInterval :=
    ⟨crossoverArcMeshTime n j,crossoverArcMeshTime_mem n j.isLt.le⟩
  let D (i : Fin (n+1)×Fin (n+1)) : P×P→ℂ :=
    crossoverArcPairedBridgeProduct (fun _ : Unit ↦ t i.1) (fun _ : Unit ↦ t i.2)
      (fun u ↦ crossoverArcIntervalMark d u) m
  have hD (i : Fin (n+1)×Fin (n+1)) :
      MemLp (D i) (k:ℝ≥0∞) μ ∧ lpNorm (D i) (k:ℝ≥0∞) μ≤Real.exp (T/8*k) :=
    memLp_and_lpNorm_crossoverArcPairedBridgeProduct_nat_le hT _ _
      (fun u ↦ crossoverArcIntervalMark d u) (fun u ↦ norm_crossoverArcIntervalMark_le_one d u) m
      k hk (variance_crossoverArcBridge_single_increment_le hT (t i.1) (t i.2))
  have hEq : F=δ^2 • (∑ i,D i) := by
    funext f
    simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul]
    let p (j : ℕ) := crossoverArcIntervalMark d (crossoverArcMeshTime n j)*
      Complex.exp (-crossoverArcBridgePhaseOnLine m f (crossoverArcMeshTime n j))
    let q (j : ℕ) := Complex.exp (crossoverArcBridgePhaseOnLine m f (crossoverArcMeshTime n j))
    change (crossoverArcEulerCausalBorder 0 0 δ p q (n+1)).det=δ^2*(∑ i,D i f)
    rw [det_crossoverArcEulerCausalBorder_zero]
    have hDF (i : Fin (n+1)×Fin (n+1)) : D i f=p i.1*q i.2 := by
      simp only [D,crossoverArcPairedBridgeProduct,Fintype.prod_unique]
      have hPhase (j : Fin (n+1)) :
          crossoverArcBridgePhaseOnLine m f (crossoverArcMeshTime n j)=
            crossoverArcBridgePhase m f (t j) := by
        unfold crossoverArcBridgePhaseOnLine
        rw [projIcc_of_mem zero_le_one (t j).property]
      dsimp only [p,q]
      rw [hPhase i.1,hPhase i.2]
    simp_rw [hDF]
    rw [Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
    let a (i : Fin (n+1)) := p i
    let b (i : Fin (n+1)) := q i
    change (δ*∑ i,a i)*(δ*∑ i,b i)=δ^2*(∑ i,∑ j,a i*b j)
    calc
      _ = δ^2*((∑ i,a i)*(∑ i,b i)) := by ring
      _ = _ := congrArg (fun z ↦ δ^2*z) (Finset.sum_mul_sum _ _ a b)
  rw [hEq]
  refine ⟨(memLp_finsetSum' _ (fun i _ ↦ (hD i).1)).const_smul _,?_⟩
  have hk' : (1:ℝ≥0∞)≤k := by exact_mod_cast hk
  have hSum : lpNorm (∑ i,D i) (k:ℝ≥0∞) μ≤(∑ _ : Fin (n+1)×Fin (n+1),Real.exp (T/8*k)) :=
    (lpNorm_sum_le (fun i _ ↦ (hD i).1) hk').trans
      (Finset.sum_le_sum (fun i _ ↦ (hD i).2))
  calc
    _ = ‖δ^2‖*lpNorm (∑ i,D i) (k:ℝ≥0∞) μ :=
      lpNorm_const_smul (p:=(k:ℝ≥0∞)) (δ^2) (∑ i,D i) μ
    _ ≤ _ := (mul_le_mul_of_nonneg_left hSum (norm_nonneg _)).trans_eq ?_
  rw [norm_pow,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_succ]
  dsimp only [δ]
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  field_simp

theorem memLp_and_lpNorm_crossoverArcBridgeMeshBorder_zero_le {T : ℝ} (hT : 0≤T)
    (d : ℝ) (n : ℕ) (m : ℤ) :
    let μ := (crossoverBrownianBridgePathLaw T : Measure P).prod (crossoverBrownianBridgePathLaw T)
    let F (f : P×P) := (crossoverArcBridgeMeshBorder 0 0 d m f n).det
    MemLp F 2 μ ∧ lpNorm F 2 μ≤Real.exp (T/4) := by
  have h := memLp_and_lpNorm_crossoverArcBridgeMeshBorder_zero_nat_le hT d n m 2 (by norm_num)
  simpa only [Nat.cast_ofNat,show T/8*(2:ℝ)=T/4 by ring] using h

end NHBandPoisson
