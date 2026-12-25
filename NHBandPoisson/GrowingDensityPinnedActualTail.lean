module

public import NHBandPoisson.GrowingDensityPinnedBranchMass
public import NHBandPoisson.GrowingDensityPinnedBranchTail

/-! A polynomially small increment tail for the actual pin marginal. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

def growingDensityPinnedBadIncrements {n : ℕ} (δ s : ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ i, max ((1000/δ)*s) (Real.log 20*(14/(14+δ/1000))^pathBondDepth i) < |y i|}

theorem measurableSet_growingDensityPinnedBadIncrements (n : ℕ) (δ s : ℝ) :
    MeasurableSet (growingDensityPinnedBadIncrements (n:=n) δ s) := by
  rw [show growingDensityPinnedBadIncrements (n:=n) δ s =
    ⋃ i : Fin n, {y : Fin n → ℝ | max ((1000/δ)*s)
      (Real.log 20*(14/(14+δ/1000))^pathBondDepth i) < |y i|} by
        ext y
        simp [growingDensityPinnedBadIncrements]]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_pi_apply i))

theorem exists_growingDensityPinnedMarginal_increment_tail_le {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ d : ℕ, ∃ c η W₀ : ℝ, 0 < c ∧ 0 < η ∧ 0 < W₀ ∧
      ∀ {n : ℕ} (r : Fin (n+1)), r.val+2*d+3 ≤ n →
      ∀ (z : ℂ), ‖z‖^2 ∈ Icc 0 (1-δ) → ∀ k : ℕ,
        W₀ ≤ ((k:ℝ)+2) → (n:ℝ)*(2*Real.exp (-η*((k:ℝ)+2))) ≤ c/6 →
      ∀ U L : ℝ, 0 ≤ L →
        let W := (k:ℝ)+2
        let q := ‖z‖^2
        let s := 20/W+Real.sqrt (44*L/W)+6*q*U
        s ≤ 1/4 →
        growingDensityPinnedMarginalMeasure k r q (growingDensityPinnedBadIncrements δ s) ≤
          ENNReal.ofReal (4*(1+16/c)^2*Real.exp (-c*(W*U)/8))+
            n*ENNReal.ofReal (2*Real.exp (-L)) := by
  obtain ⟨d,c,η,W₁,hc,hη,hW₁,hBeta⟩ := exists_growingDensityPinnedTable_branch_direction_tail hδ hδ'
  let W₀ := max W₁ (max 41 (12/δ))
  refine ⟨d,c,η,W₀,hc,hη,hW₁.trans_le (le_max_left _ _),?_⟩
  intro n r hr z hq k hW hSize U L hL W q s hSmall
  have hW₁' : W₁ ≤ W := (le_max_left _ _).trans hW
  have h41 : (41:ℝ) ≤ W := ((le_max_left _ _).trans (le_max_right _ _)).trans hW
  have hW' : 41 ≤ k+2 := by
    change (41:ℝ) ≤ (k:ℝ)+2 at h41
    exact_mod_cast h41
  have hWidth : 12 ≤ δ*W := by
    have h := ((le_max_right (41:ℝ) _).trans (le_max_right W₁ _)).trans hW
    change 12 ≤ δ*((k:ℝ)+2)
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp h
  have hWcast : ((k+2:ℕ):ℝ)=W := by push_cast; rfl
  have hWide' : 12 ≤ δ*((k+2:ℕ):ℝ) := by rw [hWcast]; exact hWidth
  have hWpos : 0 < W := by linarith
  let A := growingDensityPinnedBadIncrements (n:=n) δ s
  let E := (4*(1+16/c)^2*Real.exp (-c*(W*U)/8) : ℝ)
  let ε := ENNReal.ofReal E+n*ENNReal.ofReal (2*Real.exp (-L))
  have hA : MeasurableSet A := measurableSet_growingDensityPinnedBadIncrements n δ s
  have hE : 0 ≤ E := by unfold E; positivity
  have hBranch (transverse : Bool) :
      growingDensityPinnedBranchMass k r transverse q A ≤
        ε*growingDensityPinnedBranchMass k r transverse q univ := by
    let a : ℕ := if transverse then 0 else 1
    let b : ℕ := if transverse then 1 else 0
    let μ := growingDensityPinnedBranchBaseMeasure (k+2) r transverse q
    let Z := growingDensityPinPartition μ (k+2:ℕ) (growingDensityIncrementTilt r q)
    let f := growingDensityPinnedBetaWeight a (k+b) (fun u ↦ Z u/Z 0)
    have : IsFiniteMeasure μ := isFiniteMeasure_growingDensityPinnedBranchBaseMeasure hW'
      r transverse hδ hq hWide'
    have : NeZero μ := neZero_growingDensityPinnedBranchBaseMeasure (by omega) r transverse hδ hq hWide'
    have hZ : 0 < Z 0 := growingDensityPinPartition_pos μ
      (Nat.cast_nonneg (α:=ℝ) (k+2)) (measurable_growingDensityIncrementTilt r q)
      (.of_forall (growingDensityIncrementTilt_mem_Icc r hq.1)) 0
    have hS : {u : ℝ | W*U < ((k+2:ℕ):ℝ)*u} = Ioi U := by
      ext u
      simp only [mem_ofPred_eq, mem_Ioi, hWcast, mul_lt_mul_iff_of_pos_left hWpos]
    have hRate := hBeta r hr q hq (k+2) (hWcast ▸ hW₁') (by simpa only [hWcast] using hSize)
      transverse (W*U)
    have hm : k+2-2 = k := by omega
    dsimp only at hRate
    rw [hS, hm] at hRate
    have hCoeff : 2*((a+1:ℕ):ℝ)*(a.factorial:ℝ)*(16/c)^(a+1)*Real.exp (-c*(W*U)/8) ≤ E := by
      have hc' : 0 ≤ 16/c := by positivity
      unfold E
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      cases transverse <;> norm_num [a] <;> nlinarith [sq_nonneg (16/c)]
    have hB : ((∫ u in Ioo (0:ℝ) 1 ∩ Ioi U, f u)/(∫ u in Ioo (0:ℝ) 1, f u)) ≤ E :=
      hRate.trans hCoeff
    have hMass := growingDensityPinnedBranchMass_univ_ne_zero_ne_top k z r transverse hδ hq hW' hWidth
    have hT := growingDensityPinnedBranchBeta_normalized_tail_le hW' r transverse hδ hq hWide'
      hL (by simpa only [hWcast] using hSmall) a (k+b) hE ⟨hZ,hB⟩ hMass
    have hT' : growingDensityPinnedBranchMass k r transverse q A /
        growingDensityPinnedBranchMass k r transverse q univ ≤ ε := by
      dsimp only at hT
      rw [hWcast] at hT
      exact hT
    exact (ENNReal.div_le_iff_le_mul (Or.inl hMass.1) (Or.inl hMass.2)).mp hT'
  obtain ⟨hM₀,hM₁⟩ := growingDensityPinnedMarginalBase_ne_zero_ne_top k z r hδ hq hWidth
  unfold growingDensityPinnedMarginalMeasure
  rw [Measure.smul_apply,smul_eq_mul,mul_comm,← div_eq_mul_inv]
  apply (ENNReal.div_le_iff_le_mul (Or.inl hM₀) (Or.inl hM₁)).mpr
  rw [growingDensityPinnedMarginalBase_eq_branchMass k r hδ hq hWidth hA,
    growingDensityPinnedMarginalBase_eq_branchMass k r hδ hq hWidth MeasurableSet.univ]
  calc
    _ ≤ (k+1:ℕ)*(ε*growingDensityPinnedBranchMass k r false q univ+
        ε*growingDensityPinnedBranchMass k r true q univ) :=
      mul_le_mul' le_rfl (add_le_add (hBranch false) (hBranch true))
    _ = _ := by
      change _ = ε*((k+1:ℕ)*(growingDensityPinnedBranchMass k r false q univ +
        growingDensityPinnedBranchMass k r true q univ))
      rw [← mul_add]
      exact mul_left_comm _ _ _

end NHBandPoisson
