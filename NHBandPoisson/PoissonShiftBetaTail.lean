module

public import NHBandPoisson.PoissonShiftShareBranches

/-! Normalize the share coordinate before estimating its tail. This
keeps the exponential estimate at scale W u, with no union over bonds. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

private theorem probeShare_ratio {W n : ℕ}
    (hW : 41 ≤ W) (r : Fin (n+1)) (transverse : Bool) {δ q U : ℝ}
    (hδ : 0 < δ) (hq : q ∈ Icc 0 (1-δ)) (hWide : 12 ≤ δ*(W:ℝ))  
    (a m : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hBeta :
      let μ := growingDensityPinnedBranchBaseMeasure W r transverse q
      let Z := growingDensityPinPartition μ W (growingDensityIncrementTilt r q)
      let f := growingDensityPinnedBetaWeight a m (fun u ↦ Z u/Z 0)
      0 < Z 0 ∧ ((∫ u in Ioo (0:ℝ) 1 ∩ Ioi U, f u)/(∫ u in Ioo (0:ℝ) 1, f u)) ≤ C)
    (hMass :
      let ν := growingDensityPinnedBranchTiltedMeasure W r transverse q
      let g := ∫⁻ u in Ioo (0:ℝ) 1, ENNReal.ofReal (u^a*(1-u)^m)*ν u univ
      g ≠ 0 ∧ g ≠ ∞) :
    let ν := growingDensityPinnedBranchTiltedMeasure W r transverse q
    let I := Ioo (0:ℝ) 1
    ((∫⁻ u in I ∩ Ioi U, ENNReal.ofReal (u^a*(1-u)^m)*ν u univ)/
      (∫⁻ u in I, ENNReal.ofReal (u^a*(1-u)^m)*ν u univ)) ≤
        ENNReal.ofReal C := by
  intro ν I
  let μ := growingDensityPinnedBranchBaseMeasure W r transverse q
  let Z := growingDensityPinPartition μ W (growingDensityIncrementTilt r q)
  let B (u : ℝ) := u^a*(1-u)^m
  let F (u : ℝ) := B u*Z u
  let G (u : ℝ) := ENNReal.ofReal (B u)*ν u univ
  let S := I ∩ Ioi U
  let M := ∫⁻ u in I, G u
  let T := ∫⁻ u in S, G u
  have : IsFiniteMeasure μ := isFiniteMeasure_growingDensityPinnedBranchBaseMeasure hW r transverse hδ hq hWide
  have hM : M≠0 ∧ M≠∞ := hMass
  have hT : T≠∞ := ne_top_of_le_ne_top hM.2 (lintegral_mono_set inter_subset_left)
  have hTDiv : T/M≠∞ := ENNReal.div_ne_top hT hM.1
  have hZ₀ (u : ℝ) : 0 ≤ Z u := integral_nonneg fun _ ↦ Real.exp_nonneg _
  have hB : Measurable B := by unfold B; fun_prop
  have hZ : Measurable Z := (continuous_iff_continuousAt.mpr fun u ↦
    (hasDerivAt_growingDensityPinPartition μ (Nat.cast_nonneg W) (mul_nonneg (by norm_num) hq.1)
      (measurable_growingDensityIncrementTilt r q)
      (.of_forall (growingDensityIncrementTilt_mem_Icc r hq.1)) u).2.continuousAt).measurable
  have hF : Measurable F := hB.mul hZ
  have hPoint (u : ℝ) (hu : u ∈ I) : G u = ENNReal.ofReal (F u) := by
    have hu₀ : 0 ≤ u := hu.1.le
    have hu₁ : 0 ≤ 1-u := sub_nonneg.mpr hu.2.le
    have hB₀ : 0 ≤ B u := by unfold B; positivity
    unfold G F
    rw [growingDensityPinnedBranchTiltedMeasure_univ r transverse hq.1]
    exact (ENNReal.ofReal_mul hB₀).symm
  have hInt (s : Set ℝ) (hs : MeasurableSet s) (hsub : s ⊆ I) :
      (∫⁻ u in s, G u).toReal = ∫ u in s, F u := by
    have hAE : ∀ᵐ u ∂volume.restrict s, u ∈ I := (ae_restrict_mem hs).mono hsub
    rw [lintegral_congr_ae (hAE.mono hPoint), ← integral_eq_lintegral_of_nonneg_ae _ hF.aestronglyMeasurable]
    apply hAE.mono
    intro u hu
    have hu₀ : 0 ≤ u := hu.1.le
    have hu₁ : 0 ≤ 1-u := sub_nonneg.mpr hu.2.le
    unfold F B
    positivity [hZ₀ u]
  have hBeta' : T/M ≤ ENNReal.ofReal C := by
    apply (ENNReal.toReal_le_toReal hTDiv ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hC]
    change (∫⁻ u in S, G u).toReal/(∫⁻ u in I, G u).toReal ≤ C
    rw [hInt S (measurableSet_Ioo.inter measurableSet_Ioi) inter_subset_left,
      hInt I measurableSet_Ioo (Subset.rfl)]
    obtain ⟨hZpos, hBeta⟩ := hBeta
    change 0 < Z 0 at hZpos
    have hF_eq (u : ℝ) : F u = Z 0*growingDensityPinnedBetaWeight a m (fun v ↦ Z v/Z 0) u := by
      unfold F B growingDensityPinnedBetaWeight
      field_simp [hZpos.ne']
    simp_rw [hF_eq, integral_const_mul]
    rw [mul_div_mul_left _ _ hZpos.ne']
    exact hBeta
  exact hBeta'

theorem exists_probeShare_branch_tail {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ d : ℕ, ∃ c η W₀ : ℝ, 0 < c ∧ 0 < η ∧ 0 < W₀ ∧
      ∀ {n : ℕ} (r : Fin (n+1)), r.val+2*d+3 ≤ n →
      ∀ (z : ℂ), ‖z‖^2 ∈ Icc 0 (1-δ) → ∀ k : ℕ,
        W₀ ≤ ((k:ℝ)+2) → (n:ℝ)*(2*Real.exp (-η*((k:ℝ)+2))) ≤ c/6 →
      ∀ U : ℝ, ∀ b : Bool,
        probeShareBranchMass k r b (‖z‖^2) (Ioi U) ≤
          ENNReal.ofReal (4*(1+16/c)^2*Real.exp (-c*(((k:ℝ)+2)*U)/8)) *
            probeShareBranchMass k r b (‖z‖^2) univ := by
  obtain ⟨d,c,η,W₁,hc,hη,hW₁,hBeta⟩ := exists_growingDensityPinnedTable_branch_direction_tail hδ hδ'
  let W₀ := max W₁ (max 41 (12/δ))
  refine ⟨d,c,η,W₀,hc,hη,hW₁.trans_le (le_max_left _ _),?_⟩
  intro n r hr z hq k hW hSize U
  let W := (k:ℝ)+2
  let q := ‖z‖^2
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
  let E := (4*(1+16/c)^2*Real.exp (-c*(W*U)/8) : ℝ)
  have hE : 0 ≤ E := by unfold E; positivity
  have hBranch (transverse : Bool) :
      probeShareBranchMass k r transverse q (Ioi U) ≤
        ENNReal.ofReal E * growingDensityPinnedBranchMass k r transverse q univ := by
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
    have hT := probeShare_ratio hW' r transverse hδ hq hWide' a (k+b) hE ⟨hZ,hB⟩ hMass
    exact (ENNReal.div_le_iff_le_mul (Or.inl hMass.1) (Or.inl hMass.2)).mp hT
  intro b
  simpa only [probeShareBranchMass,growingDensityPinnedBranchMass,inter_univ,E,q,W] using hBranch b

end NHBandPoisson

