module

public import NHBandPoisson.CrossoverCenterMixedUnrestrictedFrame

/-! Mixed trace averages against a positive Gaussian frame vanish
for any bulk parameter and any uniformly summable lag kernel. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped Topology BigOperators Fin.CommRing

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l+1)
local notation "F[" k "]" => Fin (k+1)
local notation "M[" k "]" => Matrix F[k] F[k] ℂ
local notation "Grid[" l "," k "]" => J[l]×(F[k]×F[k])→ℝ
local notation "γ[" l "]" => Measure.pi (fun _ : J[l] ↦ gaussianReal 0 1)
local notation "μ[" l "," k "]" => Measure.pi (fun _ : J[l]×(F[k]×F[k]) ↦ gaussianReal 0 1)

def crossoverBulkMixedScalarLag {l : ℕ} (a : J[l]→ℂ) (x y : J[l]→ℝ) : ℂ :=
  ∑ h,a h*∑ i,(x i:ℂ)*(y (i+h):ℂ)

private theorem crossoverCenterMixedFilteredLag_smul_input {l : ℕ}
    (a : J[l]→ℂ) (w : J[l]→ℝ) (e : J[l]→Equiv.Perm J[l]) (W s : ℝ) (x y : J[l]→ℝ) :
    crossoverCenterMixedFilteredLag a w e W (s • x) y=(s:ℂ)*crossoverCenterMixedFilteredLag a w e W x y := by
  simp only [crossoverCenterMixedFilteredLag,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  have h (i : J[l]) : (∑ r,(w r:ℂ)*((s:ℂ)*(x (e r i):ℂ)))=(s:ℂ)*∑ r,(w r:ℂ)*(x (e r i):ℂ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  simp only [h]
  rw [← mul_div_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_left_comm (s:ℂ)]
  simp only [mul_assoc,← Finset.mul_sum]

set_option maxHeartbeats 8000000 in
theorem measureReal_crossoverBulkMixedUnrestrictedGrid_eq
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (k l : ℕ) (w : ℕ→ℝ) (a : J[l]→ℂ) (W ε : ℝ) (y : Ω→J[l]→ℝ) (hy : Measurable y) :
    let T := crossoverSourceFilteredHermitian (k:=k+1) (L:=l+1) (Finset.range (l+1)) w
    let e := fun r : J[l] ↦ (finRotate (l+1)).symm^r.val
    (ν.prod μ[l,k]).real {z : Ω×Grid[l,k] | ε<
      ‖((Real.sqrt W)⁻¹:ℂ)*crossoverBulkMixedScalarLag a (fun i ↦ (T z.2 i).trace.re) (y z.1)‖} =
    (ν.prod γ[l]).real {z : Ω×(J[l]→ℝ) | ε/Real.sqrt (k+1:ℝ)<
      ‖crossoverCenterMixedFilteredLag a (fun r ↦ w r.val) e W z.2 (y z.1)‖} := by
  intro T e
  let s := Real.sqrt (k+1:ℝ)
  have hs : 0<s := by unfold s; positivity
  let Q (z : Ω×(J[l]→ℝ)) := crossoverCenterMixedFilteredLag a (fun r ↦ w r.val) e W z.2 (y z.1)
  let E : Set (Ω×(J[l]→ℝ)) := {z | ε<‖Q z‖}
  have hQ : Measurable Q := by
    have hEval (i : J[l]) : Measurable (fun z : Ω×(J[l]→ℝ) ↦ y z.1 i) :=
      (measurable_pi_apply i).comp (hy.comp measurable_fst)
    unfold Q crossoverCenterMixedFilteredLag
    fun_prop
  have hE : MeasurableSet E := measurableSet_lt measurable_const hQ.norm
  let F : Ω×Grid[l,k]→Ω×(J[l]→ℝ) := Prod.map id (crossoverCenterGaussianDiagonalSum (k:=k) (l:=l))
  let G : Ω×(J[l]→ℝ)→Ω×(J[l]→ℝ) := Prod.map id (fun x ↦ s • x)
  have hF : Measurable F := measurable_id.prodMap (measurable_crossoverCenterGaussianDiagonalSum k l)
  have hG : Measurable G := measurable_id.prodMap (measurable_id.const_smul s)
  have hMap : (ν.prod μ[l,k]).map F=(ν.prod γ[l]).map G := by
    change (ν.prod μ[l,k]).map (Prod.map id crossoverCenterGaussianDiagonalSum)=
      (ν.prod γ[l]).map (Prod.map id (fun x ↦ s • x))
    have hScale : Measurable (fun x : J[l]→ℝ ↦ s • x) := measurable_id.const_smul s
    rw [← Measure.map_prod_map ν μ[l,k] measurable_id (measurable_crossoverCenterGaussianDiagonalSum k l),
      ← Measure.map_prod_map ν γ[l] measurable_id hScale,map_crossoverCenterGaussianDiagonalSum]
  have hRead (z : Ω×Grid[l,k]) :
      Q (F z)=((Real.sqrt W)⁻¹:ℂ)*crossoverBulkMixedScalarLag a (fun i ↦ (T z.2 i).trace.re) (y z.1) := by
    let S := crossoverCenterGaussianDiagonalSum z.2
    have h (i : J[l]) : ((T z.2 i).trace.re:ℂ)=∑ r : J[l],(w r.val:ℂ)*(S (e r i):ℂ) := by
      change ((crossoverSourceFilteredHermitian (Finset.range (l+1)) w z.2 i).trace.re:ℂ)=_
      rw [trace_re_crossoverSourceFilteredHermitian_eq_diagonalSum]
      unfold crossoverFilteredInnovation
      rw [Complex.ofReal_sum]
      simp only [Complex.ofReal_mul,S,e]
      exact (Fin.sum_univ_eq_sum_range
        (fun r ↦ (w r:ℂ)*(crossoverCenterGaussianDiagonalSum z.2 (((finRotate (l+1)).symm^r) i):ℂ))
        (l+1)).symm
    change (∑ j,a j*∑ i,(∑ r : J[l],(w r.val:ℂ)*(S (e r i):ℂ))*(y z.1 (i+j):ℂ))/(Real.sqrt W:ℂ)=
      ((Real.sqrt W)⁻¹:ℂ)*∑ j,a j*∑ i,((T z.2 i).trace.re:ℂ)*(y z.1 (i+j):ℂ)
    simp_rw [h]
    rw [div_eq_mul_inv,mul_comm]
  have hLeft : F ⁻¹' E={z | ε<‖((Real.sqrt W)⁻¹:ℂ)*
      crossoverBulkMixedScalarLag a (fun i ↦ (T z.2 i).trace.re) (y z.1)‖} := by
    ext z
    change (ε<‖Q (F z)‖)↔(ε<‖((Real.sqrt W)⁻¹:ℂ)*
      crossoverBulkMixedScalarLag a (fun i ↦ (T z.2 i).trace.re) (y z.1)‖)
    rw [hRead]
  have hRight : G ⁻¹' E={z | ε/s<‖Q z‖} := by
    ext z
    change (ε<‖crossoverCenterMixedFilteredLag a (fun r ↦ w r.val) e W (s • z.2) (y z.1)‖)↔ε/s<‖Q z‖
    rw [crossoverCenterMixedFilteredLag_smul_input,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le,mul_comm s]
    exact (div_lt_iff₀ hs).symm
  rw [← hLeft,← hRight,Measure.real,Measure.real,← Measure.map_apply hF hE,← Measure.map_apply hG hE,hMap]

set_option maxHeartbeats 4600000 in
theorem tendsto_measureReal_crossoverBulkMixedUnrestrictedGrid_norm_gt
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (q W : ℕ→ℝ) (hW : Tendsto W atTop atTop) (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)] (k : ℕ) (l : ℕ→ℕ)
    (a : ∀ n,J[l n]→ℂ) {C : ℝ} (hC : 0≤C) (hCoeff : ∀ᶠ n in atTop,(∑ j,‖a n j‖)≤C)
    (y : ∀ n,Ω n→J[l n]→ℝ) (hy : ∀ n,Measurable (y n))
    {B : ℝ} (hEnergy : ∀ᶠ n in atTop,Integrable (fun x ↦ ∑ i,(y n x i)^2) (ν n) ∧
      (∫ x,∑ i,(y n x i)^2 ∂ν n)≤B) {ε : ℝ} (hε : 0<ε) :
    let w (n : ℕ) := crossoverScalarARWeight (q n) (l n+1)
    let T (n : ℕ) := crossoverSourceFilteredHermitian (k:=k+1) (L:=l n+1) (Finset.range (l n+1)) (w n)
    Tendsto (fun n ↦ ((ν n).prod μ[l n,k]).real {z : Ω n×Grid[l n,k] | ε<
      ‖((Real.sqrt (W n))⁻¹:ℂ)*crossoverBulkMixedScalarLag (a n)
        (fun i ↦ (T n z.2 i).trace.re) (y n z.1)‖}) atTop (𝓝 0) := by
  intro w T
  have hFilter : ∀ᶠ n in atTop,(∑ i : J[l n],|w n i.val|)≤12/δ^2 := by
    filter_upwards [hBulk] with n hn
    rw [show (∑ i : J[l n],|w n i.val|)=∑ j ∈ Finset.range (l n+1),|w n j| from
      Fin.sum_univ_eq_sum_range (fun j ↦ |w n j|) (l n+1)]
    simpa only [w,Nat.Ico_zero_eq_range,pow_zero,mul_one] using
      sum_abs_crossoverScalarARWeight_tail_le hn.1 hδ hδ₁ hn.2 (Nat.succ_pos (l n)) (Nat.zero_le (l n+1))
  have h := tendsto_measureReal_crossoverCenterMixedFilteredLag_norm_gt ν l a (fun n i ↦ w n i.val)
    (fun n i ↦ (finRotate (l n+1)).symm^i.val) W hW y hy hC hCoeff hFilter hEnergy
    (div_pos hε (by positivity : 0<Real.sqrt (k+1:ℝ)))
  exact h.congr fun n ↦ (measureReal_crossoverBulkMixedUnrestrictedGrid_eq (ν n) k (l n) (w n) (a n)
    (W n) ε (y n) (hy n)).symm

end NHBandPoisson
