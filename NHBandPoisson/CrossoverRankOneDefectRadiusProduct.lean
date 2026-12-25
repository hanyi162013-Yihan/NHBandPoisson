module

public import NHBandPoisson.CrossoverRankOneMixedBorderBound
public import NHBandPoisson.CrossoverRankOneRegularSiteEdge
public import NHBandPoisson.CrossoverDefectRowRadius

/-! The interpolation radii incur at most a polynomial size penalty
per damaged site and the existing local radial factors. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "I" => J×(Fin 1×Fin 1)
local notation "S" => I⊕I
local notation "prev" => Equiv.symm (finRotate (l+1))

set_option maxHeartbeats 2300000 in
theorem prod_crossoverRankOneDefectRowRadius_le
    (D : Finset J) (w : ℕ) (a : ℂ) (q : ℝ) (b y : J→ℝ) (R : J→ℂ)
    (ha : ‖a‖≤1) {ε K : ℝ} (hε : 0≤ε) (hK : 0<K)
    (hB : ∀ i∉D,|b i|≤ε)
    (hR : ∀ i,prev i∉D → i∉D → ‖crossoverRankOneRadialMeanField w q y i‖≤4) :
    let b₀ := crossoverCutScalarIncrements D b
    let y₀ := crossoverCutScalarIncrements D y
    let R₀ := crossoverRankOneRadialMeanField w q y₀
    (∀ i,‖R₀ i‖≤4) →
    let A := crossoverRankOneLocalGauged b₀ y₀ R₀ a
    let M := crossoverRankOneMixedRadialField D w q y R
    let B := crossoverRankOneLocalGauged b y M a
    let e := crossoverRankOneSiteEdgeEquiv l
    let E := (B-A).submatrix e e
    let F := (crossoverAugmentedDefectRows 1 D).map e.symm.toEmbedding
    let L := ((l+1:ℕ):ℝ)
    let C := 2*(1+4*K)*((1+240*Real.sqrt 6)*Real.exp (2*ε))
    2^F.card*(∏ j∈F, (1+(crossoverDefectRowRadius K F E j)⁻¹))≤
      (C*L)^(6*D.card)*Real.exp (4*(∑ i∈D,|b i|))*
        (∏ i∈crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2 := by
  intro b₀ y₀ R₀ hR₀ A M B e E F L C
  let F₀ := crossoverAugmentedDefectRows 1 D
  let U (i : S) := 1+6*‖crossoverMatrixRow (B-A) i‖
  let N := max (F.card:ℝ) 1
  let C₀ := (1+240*Real.sqrt 6)*Real.exp (2*ε)
  let C₁ := (1+4*K)*L
  have hL : 1≤L := Nat.one_le_cast.mpr (Nat.succ_pos _)
  have hN : 0<N := zero_lt_one.trans_le (le_max_right _ _)
  have hN₁ : N≤2*L := by
    have hc : F.card≤2*(l+1) := by
      simpa [Fintype.card_sum,Fintype.card_fin,two_mul] using Finset.card_le_univ F
    apply max_le
    · change (F.card:ℝ)≤2*((l+1:ℕ):ℝ)
      exact_mod_cast hc
    · linarith only [hL]
  have hF : F.card≤6*D.card := by
    simpa only [F,Finset.card_map,one_pow,mul_one] using card_crossoverAugmentedDefectRows_le 1 D
  have hRow (j : S) : (∑ i,‖E (e.symm j) i‖)≤6*‖crossoverMatrixRow (B-A) j‖ := by
    have h := sum_norm_crossoverRankOneLocalGauged_difference_row_le b y b₀ y₀ M R₀ a j
    change (∑ i,‖(B-A) (e (e.symm j)) (e i)‖)≤_
    rw [e.apply_symm_apply]
    exact (e.sum_comp (fun i ↦ ‖(B-A) j i‖)).trans_le h
  have hPt (j : S) : 1+(crossoverDefectRowRadius K F E (e.symm j))⁻¹≤C₁*U j := by
    let X := ∑ i,‖E (e.symm j) i‖
    have hX : 0≤X := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hInv : (crossoverDefectRowRadius K F E (e.symm j))⁻¹=(2*K)*N*(1+X) := by
      unfold crossoverDefectRowRadius
      rw [inv_div,div_inv_eq_mul,mul_comm _ (1+X)]
    have hBase : 1+(2*K)*N≤C₁ := by
      have h := mul_le_mul_of_nonneg_left hN₁ (show 0≤2*K by positivity)
      unfold C₁
      nlinarith only [h,hL]
    rw [hInv]
    calc
      _ ≤ (1+(2*K)*N)*(1+X) := by nlinarith only [hX]
      _ ≤ C₁*U j := mul_le_mul hBase (add_le_add le_rfl (hRow j))
        (add_nonneg zero_le_one hX) (by unfold C₁; positivity)
  have hP : (∏ j∈F, (1+(crossoverDefectRowRadius K F E j)⁻¹))≤
      C₁^F.card*(∏ j∈F₀,U j) := by
    simp only [F,Finset.prod_map,Equiv.toEmbedding_apply,Finset.card_map]
    refine (Finset.prod_le_prod₀ (fun i _ ↦
      add_nonneg zero_le_one (inv_nonneg.mpr (crossoverDefectRowRadius_pos hK _ _ _).le))
      (fun i _ ↦ hPt i)).trans_eq ?_
    rw [Finset.prod_mul_distrib,Finset.prod_const]
  have hU : (∏ j∈F₀,U j)≤C₀^(6*D.card)*Real.exp (4*(∑ i∈D,|b i|))*
      (∏ i∈crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2 := by
    have h := prod_crossoverRankOneMixedDifferenceRows_le D w a q b y R ha hε
      (show 0≤(6:ℝ) by norm_num) hB hR hR₀
    simpa only [F₀,U,C₀,show (40:ℝ)*6=240 by norm_num] using h
  have hBase : 1≤2*C₁ := by
    have hC₁ : 1≤C₁ := (le_add_of_nonneg_right (by positivity : 0≤4*K)).trans
      (le_mul_of_one_le_right (by positivity) hL)
    linarith only [hC₁]
  have hBound : (2*C₁)^F.card≤(2*C₁)^(6*D.card) := pow_le_pow_right₀ hBase hF
  refine (mul_le_mul_of_nonneg_left hP (by positivity)).trans ?_
  rw [← mul_assoc,← mul_pow]
  calc
    _ ≤ (2*C₁)^(6*D.card)*(C₀^(6*D.card)*Real.exp (4*(∑ i∈D,|b i|))*
          (∏ i∈crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2) := by
      gcongr
    _ = _ := by
      rw [← mul_assoc,← mul_assoc,← mul_pow]
      congr 2
      unfold C C₀ C₁
      ring

end NHBandPoisson
