module

public import NHBandPoisson.CrossoverArcRegularizedDeterminant
public import NHBandPoisson.CrossoverCausalSource

/-! A spatial source changes the lifted Volterra residual on only the
exceptional cuts. The Hilbert--Schmidt and regularized determinant
estimates retain their width rate at every fixed rank. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k l : ℕ}
local notation "I" => Fin (l+1)
local notation "J" => Fin k × Fin k
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "S" => Matrix J J ℂ
local notation "A" => Matrix (I×J) (I×J) ℂ

def crossoverArcLiftedSourceResidual (F : I→M) (D B : M) (a : I→ℂ)
    (L R : I→S) (ε : ℝ) : A :=
  fun i e ↦ (ε:ℂ)*
    (L i.1*crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F D B a i.1 e.1*R e.1) i.2 e.2

set_option maxHeartbeats 750000 in
theorem ginibreComplexFrobeniusSq_crossoverArcLiftedSourceResidual_sub_le
    (F : I→M) (D B : M) (a : I→ℂ) (L R : I→S) {W C : ℝ} (hW : 0<W)
    (hS : ∀ i, IsUnit (∑ j, ginibreRingOrdinaryWeight i j • F j : M).det)
    (hBound : ∀ (i e : I) (p q : J),
      ‖(L i*crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F D B a i e*R e) p q-
        (L i*crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F D B 0 i e*R e) p q‖≤C) :
    let ε := (Real.sqrt (((l+1:ℕ):ℝ)*W))⁻¹
    ginibreComplexFrobeniusSq (crossoverArcLiftedSourceResidual F D B a L R ε-
      crossoverArcLiftedSourceResidual F D B 0 L R ε)≤4*(k:ℝ)^4*C^2/W := by
  intro ε
  let K := crossoverArcLiftedSourceResidual F D B a L R ε-
    crossoverArcLiftedSourceResidual F D B 0 L R ε
  let g (p q : J) (x : I×I) := ‖K (x.1,p) (x.2,q)‖
  have hZero (p q : J) (x : I×I) (hx : x∉crossoverSourceExceptionalCuts (l+1)) : g p q x=0 := by
    have h := crossoverPinnedSourceEntry_potential_difference_zero_on_ring F D B a x.1 x.2
      (hS x.1) hx
    simp only [g,K,Matrix.sub_apply,crossoverArcLiftedSourceResidual,h,sub_self,norm_zero]
  have hNonneg : 0≤ε := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hEntry (p q : J) (x : I×I) :
      |g p q x|≤C/Real.sqrt (((l+1:ℕ):ℝ)*W) := by
    unfold g K
    rw [abs_of_nonneg (norm_nonneg _)]
    simp only [Matrix.sub_apply,crossoverArcLiftedSourceResidual,← mul_sub,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg hNonneg]
    exact (mul_le_mul_of_nonneg_left (hBound x.1 x.2 p q) hNonneg).trans_eq (by
      unfold ε
      rw [div_eq_inv_mul])
  have hSq (p q : J) : ∑ x, (g p q x)^2≤4*C^2/W :=
    crossoverSourceExceptionalCuts_sq_sum_le (Nat.zero_lt_succ l) hW (g p q)
      (hZero p q) (fun x _ ↦ hEntry p q x)
  let e : ((I×J)×(I×J)) ≃ ((J×J)×(I×I)) :=
    ⟨fun x ↦ ((x.2.2,x.1.2),(x.2.1,x.1.1)),
      fun x ↦ ((x.2.2,x.1.2),(x.2.1,x.1.1)),
      fun _ ↦ rfl,fun _ ↦ rfl⟩
  have hSum : ginibreComplexFrobeniusSq K=∑ u : J×J, ∑ x : I×I, (g u.1 u.2 x)^2 := by
    unfold ginibreComplexFrobeniusSq
    calc
      _ = ∑ x : (I×J)×(I×J), ‖K x.2 x.1‖^2 := (Fintype.sum_prod_type _).symm
      _ = ∑ x : (J×J)×(I×I), (g x.1.1 x.1.2 x.2)^2 :=
        Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      _ = _ := Fintype.sum_prod_type _
  rw [hSum]
  calc
    _ ≤ ∑ _u : J×J, 4*C^2/W := Finset.sum_le_sum fun u _ ↦ hSq u.1 u.2
    _ = _ := by simp only [Finset.sum_const,Fintype.card_prod,Fintype.card_fin,Finset.card_univ,
      nsmul_eq_mul,Nat.cast_mul]; ring

set_option maxHeartbeats 650000 in
theorem norm_crossoverArcLiftedSourceResidual_det₂_sub_le
    (F : I→M) (D B : M) (a : I→ℂ) (L R : I→S) (G : A) {W C H : ℝ} (hW : 0<W)
    (hS : ∀ i, IsUnit (∑ j, ginibreRingOrdinaryWeight i j • F j : M).det)
    (hBound : ∀ (i e : I) (p q : J),
      ‖(L i*crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F D B a i e*R e) p q-
        (L i*crossoverPinnedSourceEntry ginibreRingOrdinaryWeight F D B 0 i e*R e) p q‖≤C) :
    let ε := (Real.sqrt (((l+1:ℕ):ℝ)*W))⁻¹
    let K := G+crossoverArcLiftedSourceResidual F D B a L R ε
    let K₀ := G+crossoverArcLiftedSourceResidual F D B 0 L R ε
    ginibreComplexFrobeniusSq K≤H → ginibreComplexFrobeniusSq K₀≤H →
    ‖crossoverFiniteDet₂ K-crossoverFiniteDet₂ K₀‖≤
      Real.exp (4*H+1)*Real.sqrt (4*(k:ℝ)^4*C^2/W) := by
  intro ε K K₀ hK hK₀
  have hSq := ginibreComplexFrobeniusSq_crossoverArcLiftedSourceResidual_sub_le F D B a L R hW hS hBound
  have hSub : K-K₀=crossoverArcLiftedSourceResidual F D B a L R ε-
      crossoverArcLiftedSourceResidual F D B 0 L R ε := by
    unfold K K₀
    abel
  refine (norm_crossoverFiniteDet₂_sub_le K₀ K).trans (mul_le_mul
    (Real.exp_le_exp.mpr (by linarith)) ?_ (Real.sqrt_nonneg _) (Real.exp_nonneg _))
  rw [hSub]
  exact Real.sqrt_le_sqrt hSq

end NHBandPoisson
