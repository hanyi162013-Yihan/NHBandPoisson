module

public import NHBandPoisson.CrossoverFlatOrderedBlockResponse
public import NHBandPoisson.CrossoverFlatBlockNormalResponse

/-! Fixed-lag uniform continuity is enough for both flat response
limits. The cut and geometric tail errors vanish separately. -/

@[expose] public noncomputable section

open Matrix Filter
open scoped BigOperators Kronecker Topology

namespace NHBandPoisson

theorem tendsto_crossoverFlatLagError {l : ℕ→ℕ} (hL : Tendsto l atTop atTop)
    (f : ℕ→ℝ) (hf : ∀ n,0≤f n) {C A B D q : ℝ}
    (hC : 0≤C) (hA : 0≤A) (hB : 0≤B) (hD : 0≤D) (hq : 0<q) (hq₁ : q<1)
    (h : ∀ m : ℕ,∀ ε>0,∀ᶠ n in atTop,
      f n≤C*((A*ε+B*q^m)^2+D*(2*(m:ℝ)+1)/(l n+1:ℝ))) :
    Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ζ hζ
  let η := Real.sqrt (ζ/(4*(C+1)))
  have hη : 0<η := Real.sqrt_pos.mpr (div_pos hζ (by positivity))
  have hGeom : Tendsto (fun m : ℕ ↦ B*q^m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁).const_mul B
  obtain ⟨m,hm⟩ := (hGeom.eventually (gt_mem_nhds (half_pos hη))).exists
  let ε := η/(2*(A+1))
  have hε : 0<ε := div_pos hη (by positivity)
  have hAE : A*ε≤η/2 := by
    unfold ε
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0<2*(A+1))).mpr
    rw [show η/2*(2*(A+1))=η*A+η by ring,mul_comm A η]
    exact le_add_of_nonneg_right hη.le
  have hBound : C*(A*ε+B*q^m)^2≤ζ/4 := by
    have hSum : A*ε+B*q^m≤η := by linarith only [hAE,hm]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSum 2) hC).trans ?_
    rw [show η^2=ζ/(4*(C+1)) from Real.sq_sqrt (by positivity)]
    have hT : C*(ζ/(4*(C+1)))=C/(C+1)*(ζ/4) := by
      field_simp [show C+1≠0 by positivity]
    rw [hT]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
  have hN : Tendsto (fun n ↦ (l n+1:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right zero_le_one) (tendsto_natCast_atTop_atTop.comp hL)
  have hCut : Tendsto (fun n ↦ C*(D*(2*(m:ℝ)+1)/(l n+1:ℝ))) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using
      ((tendsto_inv_atTop_zero.comp hN).const_mul (D*(2*(m:ℝ)+1))).const_mul C
  filter_upwards [h m ε hε,hCut.eventually (gt_mem_nhds (half_pos hζ))] with n h₀ h₁
  rw [dist_zero_right,Real.norm_of_nonneg (hf n)]
  rw [mul_add] at h₀
  linarith only [h₀,h₁,hBound,hζ]

variable {P : Type*} [Fintype P] [DecidableEq P]
local notation "H" => Matrix P P ℂ
local notation "J[" l "]" => Fin (l+1)

theorem tendsto_crossoverFlatOrderedBlockResponse_error_sq (l : ℕ→ℕ)
    (hL : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1) (a : ℕ→ℂ)
    {δ B : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2) (hB : 0≤B)
    (U V : ∀ n,J[l n]→J[l n]→H) :
    (∀ᶠ n in atTop,∀ i j p q,‖U n i j p q‖≤B ∧ ‖V n i j p q‖≤B) →
    (∀ m,∀ ε>0,∀ᶠ n in atTop,∀ i j s p q,openBlockDistance i s≤m →
      ‖U n s j p q-U n i j p q‖≤ε ∧ ‖V n s j p q-V n i j p q‖≤ε) →
    let G n := (ginibreFlatAugmentedSiteEdge (l n+1) (a n))⁻¹ ⊗ₖ (1:H)
    let E n := crossoverFlatOrderedKernel (U n) (V n)
    let E₀ n := crossoverFlatOrderedKernel
      (fun i j ↦ (((1-‖a n‖^2:ℝ):ℂ)⁻¹) • U n i j)
      (fun i j ↦ (3/2:ℂ) • V n i j)
    Tendsto (fun n ↦ ginibreComplexFrobeniusSq (G n*E n-E₀ n)/(l n+1:ℝ)^2) atTop (𝓝 0) := by
  intro hUV hMod G E E₀
  obtain ⟨K,q,hK,hq,hq₁,HK⟩ := exists_crossoverFlatOrderedBlockResponse_error_sq_le hδ
  refine tendsto_crossoverFlatLagError hL
    (fun n ↦ ginibreComplexFrobeniusSq (G n*E n-E₀ n)/(l n+1:ℝ)^2)
    (fun n ↦ div_nonneg (ginibreComplexFrobeniusSq_nonneg _) (sq_nonneg _))
    (C:=4*(Fintype.card P:ℝ)^2) (A:=K) (B:=2*B*K) (D:=2*(2*B*K)^2)
    (by positivity) hK.le (by positivity) (by positivity) hq hq₁ ?_
  intro m ε hε
  filter_upwards [hUV,hMod m ε hε] with n hUV hMod
  refine (HK (hSize n) (a n) (ha n) (U n) (V n) m hB hε.le hUV hMod).trans_eq ?_
  ring

theorem tendsto_crossoverFlatPairedNormal_error_sq (l : ℕ→ℕ)
    (hL : Tendsto l atTop atTop) (hSize : ∀ n,3≤l n+1) (a : ℕ→ℂ)
    {δ B : ℝ} (hδ : 0<δ) (ha : ∀ n,δ≤1-‖a n‖^2) (hB : 0≤B)
    (U V : ∀ n,J[l n]→H) :
    (∀ᶠ n in atTop,∀ i p q,‖U n i p q‖≤B ∧ ‖V n i p q‖≤B) →
    (∀ m,∀ ε>0,∀ᶠ n in atTop,∀ i j p q,cyclicBlockDistance i j≤m →
      ‖U n j p q-U n i p q‖≤ε ∧ ‖V n j p q-V n i p q‖≤ε) →
    let G n := (ginibreFlatAugmentedSiteEdge (l n+1) (a n))⁻¹ ⊗ₖ (1:H)
    let S n := crossoverFlatPairedNormal (U n) (V n)
    let S₀ n := crossoverFlatPairedNormal
      (fun j ↦ (((1-‖a n‖^2:ℝ):ℂ)⁻¹) • U n j) (fun j ↦ (3/2:ℂ) • V n j)
    let E n := ginibreRingFrameNormalScale (l n) • (G n*S n-S₀ n)
    Tendsto (fun n ↦ ∑ j : P⊕P,∑ i : (J[l n]⊕J[l n])×P,‖E n i j‖^2) atTop (𝓝 0) := by
  intro hUV hMod G S S₀ E
  obtain ⟨K,q,hK,hq,hq₁,HK⟩ := exists_crossoverFlatPairedNormal_error_sq_le hδ
  refine tendsto_crossoverFlatLagError hL _ (fun _ ↦ by positivity)
    (C:=4*(Fintype.card P:ℝ)^2) (A:=K) (B:=2*B*K) (D:=0)
    (by positivity) hK.le (by positivity) le_rfl hq hq₁ ?_
  intro m ε hε
  filter_upwards [hUV,hMod m ε hε] with n hUV hMod
  refine (HK (hSize n) (a n) (ha n) (U n) (V n) m hB hε.le hUV hMod).trans_eq ?_
  ring

end NHBandPoisson
