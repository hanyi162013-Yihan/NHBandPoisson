module

public import NHBandPoisson.CrossoverConeMatrixMeanSquareProduct
public import NHBandPoisson.CrossoverConeCoupledWeakConvergence
public import NHBandPoisson.CrossoverConeWeylIdentityReconstruction
public import NHBandPoisson.ObservationTotalVariationLimit

/-! The finite-time cone identification reduces to drift and second
moment estimates for a coupled free and isotropic increment. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Unitary
open scoped ENNReal Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Z[" k "]" => M[k] × M[k]
local notation "U[" k "]" => ComplexUnitary (Fin k)
local notation "X[" k "]" => Fin k → ℝ

section Frobenius

open scoped Matrix.Norms.Frobenius

@[expose] def crossoverConeMatrixFrobeniusNormSq {k : ℕ} (A : M[k]) : ℝ :=
  ‖A‖^2

theorem crossoverConeMatrixFrobeniusNormSq_eq_sum {k : ℕ} (A : M[k]) :
    crossoverConeMatrixFrobeniusNormSq A = ∑ i, ∑ j, ‖A i j‖^2 := by
  unfold crossoverConeMatrixFrobeniusNormSq
  rw [frobenius_norm_def,← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (‖A i j‖))

/-- The individual displacements have bounded first and second moments,
and the paired displacement has the smaller bounds needed for the mesh. -/
structure CrossoverConeFactorCouplingMoments {k : ℕ} (ν : ProbabilityMeasure Z[k]) (c δ : ℝ) : Prop where
  c_nonneg : 0 ≤ c
  error_nonneg : 0 ≤ δ
  left_memLp : MemLp (fun q : Z[k] ↦ crossoverConeFrobeniusCoordinates k (q.1-1)) 2 (ν : Measure Z[k])
  right_memLp : MemLp (fun q : Z[k] ↦ crossoverConeFrobeniusCoordinates k (q.2-1)) 2 (ν : Measure Z[k])
  difference_memLp : MemLp (fun q : Z[k] ↦ crossoverConeFrobeniusCoordinates k (q.1-q.2)) 2 (ν : Measure Z[k])
  left_mean : ‖∫ q : Z[k], crossoverConeFrobeniusCoordinates k (q.1-1) ∂(ν : Measure Z[k])‖ ≤ c
  right_mean : ‖∫ q : Z[k], crossoverConeFrobeniusCoordinates k (q.2-1) ∂(ν : Measure Z[k])‖ ≤ c
  difference_mean : ‖∫ q : Z[k], crossoverConeFrobeniusCoordinates k (q.1-q.2) ∂(ν : Measure Z[k])‖ ≤ δ
  left_square : (∫ q : Z[k], ‖q.1-1‖^2 ∂(ν : Measure Z[k])) ≤ c
  right_square : (∫ q : Z[k], ‖q.2-1‖^2 ∂(ν : Measure Z[k])) ≤ c
  difference_square : (∫ q : Z[k], ‖q.1-q.2‖^2 ∂(ν : Measure Z[k])) ≤ δ

theorem tendsto_lintegral_crossoverConeCoupledFactorMeshLaw_error_zero {k : ℕ}
    (ν : ℕ → ProbabilityMeasure Z[k]) (c δ : ℕ → ℝ)
    (hMom : ∀ᶠ n in atTop, CrossoverConeFactorCouplingMoments (ν n) (c n) (δ n))
    {B : ℝ} (hC : ∀ᶠ n in atTop, ((n+1:ℕ):ℝ)*c n ≤ B)
    (hδ : Tendsto (fun n ↦ ((n+1:ℕ):ℝ)*δ n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫⁻ p : Z[k], ENNReal.ofReal (crossoverConeMatrixFrobeniusNormSq (p.1-p.2))
        ∂(crossoverConeCoupledFactorProductLaw (ν n) (n+1) : Measure Z[k]))
      atTop (𝓝 0) := by
  let A : ℝ := Real.exp (4*B+1)*3*‖(1:M[k])‖^2
  have hA : 0 ≤ A := by unfold A; positivity
  have hUpper : Tendsto (fun n ↦ ENNReal.ofReal (A*(((n+1:ℕ):ℝ)*δ n))) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hδ.const_mul A)
    simpa only [mul_zero,ENNReal.ofReal_zero,Function.comp_def] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0:ℝ≥0∞))
    tendsto_const_nhds hUpper (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hMom,hC,hδ.eventually (gt_mem_nhds zero_lt_one)] with n hM hn hδn
  have hL : 0 ≤ 1+4*c n+δ n := by linarith only [hM.c_nonneg,hM.error_nonneg]
  have hδ₀ : 0 ≤ δ n := hM.error_nonneg
  have hExp : (1+4*c n+δ n)^(n+1) ≤ Real.exp (4*B+1) := by
    calc
      _ ≤ Real.exp (4*c n+δ n)^(n+1) :=
        pow_le_pow_left₀ hL ((by ring : 1+4*c n+δ n=(4*c n+δ n)+1).le.trans (Real.add_one_le_exp _)) _
      _ = Real.exp (((n+1:ℕ):ℝ)*(4*c n+δ n)) := by rw [← Real.exp_nat_mul]
      _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith only [hn,hδn.le]
  have hP := lintegral_crossoverConeCoupledFactorProductLaw_frobenius_error_le (ν n)
    hM.c_nonneg hM.error_nonneg hM.left_memLp hM.right_memLp hM.difference_memLp
    hM.left_mean hM.right_mean hM.difference_mean hM.left_square hM.right_square hM.difference_square (n+1)
  simp_rw [← ENNReal.ofReal_pow (norm_nonneg _)] at hP
  have hRight : ENNReal.ofReal (1+4*c n+δ n)^(n+1) *
      ((↑(n+1):ℝ≥0∞)*ENNReal.ofReal (3*δ n)*ENNReal.ofReal ‖(1:M[k])‖^2) ≤
      ENNReal.ofReal (A*(((n+1:ℕ):ℝ)*δ n)) := by
    rw [← ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.ofReal_pow hL,← ENNReal.ofReal_natCast (n+1),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (pow_nonneg hL _)]
    apply ENNReal.ofReal_le_ofReal
    unfold A
    calc
      _ ≤ Real.exp (4*B+1)*((((n+1:ℕ):ℝ)*(3*δ n))*‖(1:M[k])‖^2) := by gcongr
      _ = _ := by ring
  exact hP.trans (by simpa only [← ENNReal.ofReal_pow (norm_nonneg _)] using hRight)

end Frobenius

private theorem tendsto_tvDist_crossoverFreeWeylClippedFactors {T r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (k : ℕ) :
    Tendsto (fun n : ℕ ↦ tvDist
      (crossoverConeFactorProductLaw (crossoverFreeWeylClippedFactorLaw k (T/(n+1:ℕ)) r) (n+1) :
        Measure M[k+1])
      (crossoverFreeCholeskyTerminalLaw hT (fun i ↦ ((k:ℝ)-2*i)/4) k : Measure M[k+1]))
      atTop (𝓝 0) := by
  obtain ⟨B,_,hB⟩ := exists_tvDist_crossoverFreeWeylClippedFactorLaw_le k
  have hLim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2*B*T^2/r^4)
  simp only [mul_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_ hLim
  have hEventually : ∀ᶠ n : ℕ in atTop, T ≤ (n:ℝ) := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop T
  filter_upwards [hEventually] with n hn
  let s := T/(n+1:ℕ)
  let v (i : ℕ) := ((k:ℝ)-2*i)/4
  have hN : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hs : 0 < s := div_pos hT hN
  have hs₁ : s ≤ 1 := (div_le_one₀ hN).mpr (by push_cast; linarith only [hn])
  let P := crossoverFreeWeylClippedFactorLaw k s r
  let Q := crossoverFreeCholeskyTerminalLaw hs v k
  have hEq : crossoverConeFactorProductLaw Q (n+1) = crossoverFreeCholeskyTerminalLaw hT v k := by
    rw [crossoverConeFactorProductLaw_freeCholesky hs k v n]
    have h : ((n+1:ℕ):ℝ)*s = T := by unfold s; field_simp [hN.ne']
    congr 1
  rw [← hEq]
  apply (tvDist_crossoverConeFactorProductLaw_le P Q (n+1)).trans
  calc
    _ ≤ ((n+1:ℕ):ℝ)*(2*B*s^2/r^4) := mul_le_mul_of_nonneg_left (hB hs hs₁ hr) hN.le
    _ = _ := by push_cast at *; unfold s; push_cast; field_simp

theorem tendsto_crossoverConeIsotropicMeshGramLaw_of_factor_coupling {T r : ℝ}
    (hT : 0 < T) (hr : 0 < r) (k : ℕ)
    (ν : ℕ → ProbabilityMeasure Z[k+1]) (c δ : ℕ → ℝ)
    (hF : ∀ n, (ν n).map Prod.fst = crossoverFreeWeylClippedFactorLaw k (T/(n+1:ℕ)) r)
    (hS : ∀ n, (ν n).map Prod.snd = crossoverConeIsotropicGaussianFactorLaw k
      (div_pos hT (by positivity : 0 < ((n+1:ℕ):ℝ))))
    (hMom : ∀ᶠ n in atTop, CrossoverConeFactorCouplingMoments (ν n) (c n) (δ n))
    {B : ℝ} (hC : ∀ᶠ n in atTop, ((n+1:ℕ):ℝ)*c n ≤ B)
    (hδ : Tendsto (fun n ↦ ((n+1:ℕ):ℝ)*δ n) atTop (𝓝 0)) :
    Tendsto (crossoverConeIsotropicMeshGramLaw hT k) atTop
      (𝓝 (crossoverFreeWeylConeTerminalLaw hT k)) := by
  let I := Fin (k+1) × Fin (k+1)
  let E := EuclideanSpace ℂ I
  let F (A : M[k+1]) : E := WithLp.toLp 2 fun ij ↦ A ij.1 ij.2
  let back (x : E) : M[k+1] := Matrix.of fun i j ↦ x (i,j)
  let G (x : E) : M[k+1] := crossoverConeGramReadout (back x)
  let P (n : ℕ) := crossoverConeCoupledFactorProductLaw (ν n) (n+1)
  let R (n : ℕ) := (P n).map (Prod.map F F)
  let Q := crossoverFreeCholeskyTerminalLaw hT (fun i ↦ ((k:ℝ)-2*i)/4) k
  have hFm : Measurable F :=
    (MeasurableEquiv.toLp 2 (I → ℂ)).measurable.comp
      (measurable_pi_iff.mpr fun ij ↦ measurable_id.eval_matrix (i := ij.1) (j := ij.2))
  have hb : Continuous back := continuous_matrix fun i j ↦ (EuclideanSpace.proj (i,j)).continuous
  have hbM : Measurable back := by
    apply Measurable.of_eval_matrix
    intro i j
    exact (EuclideanSpace.proj (i,j)).continuous.measurable
  have hG : Continuous G := hb.matrix_mul hb.matrix_conjTranspose
  have hGM : Measurable G := (measurable_crossoverConeGramReadout (k+1)).comp hbM
  have hLeft (n : ℕ) : (R n).map Prod.fst = ((P n).map Prod.fst).map F := by
    apply ProbabilityMeasure.toMeasure_injective
    unfold R
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst (hFm.prodMap hFm),Measure.map_map hFm measurable_fst]
    rfl
  have hRight (n : ℕ) : (R n).map Prod.snd = ((P n).map Prod.snd).map F := by
    apply ProbabilityMeasure.toMeasure_injective
    unfold R
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_snd (hFm.prodMap hFm),Measure.map_map hFm measurable_snd]
    rfl
  have hBack (S : ProbabilityMeasure M[k+1]) : (S.map F).map G = S.map crossoverConeGramReadout := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hGM hFm]
    rfl
  have hClipped : Tendsto (fun n ↦ (R n).map Prod.fst) atTop (𝓝 (Q.map F)) := by
    have h := tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero
      (fun n ↦ crossoverConeFactorProductLaw (crossoverFreeWeylClippedFactorLaw k (T/(n+1:ℕ)) r) (n+1))
      (fun _ ↦ Q) (fun _ ↦ F) (fun _ ↦ hFm)
      (tendsto_tvDist_crossoverFreeWeylClippedFactors hT hr k)
      (tendsto_const_nhds (x := Q.map F))
    simpa only [hLeft,P,map_fst_crossoverConeCoupledFactorProductLaw,hF] using h
  have hError := tendsto_lintegral_crossoverConeCoupledFactorMeshLaw_error_zero ν c δ hMom hC hδ
  have hDistance (p : Z[k+1]) : (dist (F p.1) (F p.2))^2 =
      crossoverConeMatrixFrobeniusNormSq (p.1-p.2) := by
    rw [dist_eq_norm, ← show F (p.1-p.2) = F p.1-F p.2 from rfl,
      PiLp.norm_eq_of_L2,crossoverConeMatrixFrobeniusNormSq_eq_sum]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [← Finset.univ_product_univ,Finset.sum_product]
  have hCost : Tendsto (fun n ↦ ∫⁻ p : E × E, ENNReal.ofReal ((dist p.1 p.2)^2)
      ∂(R n : Measure (E × E))) atTop (𝓝 0) := by
    refine hError.congr (fun n ↦ ?_)
    have hDist : Measurable (fun p : E × E ↦ ENNReal.ofReal ((dist p.1 p.2)^2)) :=
      ((continuous_fst.dist continuous_snd).pow 2).measurable.ennreal_ofReal
    unfold R
    rw [ProbabilityMeasure.toMeasure_map,lintegral_map hDist (hFm.prodMap hFm)]
    simp only [Prod.map_fst,Prod.map_snd,hDistance,P]
  have hLimit := tendsto_probabilityMeasure_map_snd_of_mean_sq_coupling R hClipped hCost
  have h := ((ProbabilityMeasure.continuous_map hG).tendsto (Q.map F)).comp hLimit
  change Tendsto (fun n ↦ ((R n).map Prod.snd).map G) atTop (𝓝 ((Q.map F).map G)) at h
  have hQ : Q.map crossoverConeGramReadout = crossoverFreeWeylConeTerminalLaw hT k :=
    (crossoverFreeWeylConeTerminalLaw_eq_gram_map hT k).symm
  simp only [hRight,hBack,hQ,P,map_snd_crossoverConeCoupledFactorProductLaw,hS] at h
  refine h.congr ?_
  intro n
  unfold crossoverConeIsotropicMeshGramLaw
  rfl

theorem crossoverWeightedCholeskyState_mass_one_of_chamber_and_isotropic_mesh_limit {T : ℝ}
    (hT : 0 < T) (k : ℕ)
    (hChamber : crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState (0 : X[k+1])) =
      (crossoverConeIdentityWeylChamberLaw (k := k+1) hT : Measure (CrossoverWeylChamber (k+1))))
    (hLimit : Tendsto (crossoverConeIsotropicMeshGramLaw hT k) atTop
      (𝓝 (crossoverFreeWeylConeTerminalLaw hT k))) :
    crossoverWeightedCholeskyState hT k Set.univ = 1 :=
  crossoverWeightedCholeskyState_mass_one_of_identity_chamber_and_unitary hT k hChamber
    (fun u ↦ map_crossoverFreeWeylConeTerminalLaw_unitary_of_isotropic_mesh_limit hT k hLimit u)

end NHBandPoisson
