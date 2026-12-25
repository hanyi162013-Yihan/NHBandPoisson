module

public import NHBandPoisson.PoissonDerivativeMean
public import NHBandPoisson.PinnedSpectralWeight
public import NHBandPoisson.OpenKernelBlockDensity

/-! A window of radius W has at least W blocks on a short path,
including when its center is at an endpoint. The local inverse ratios
and the forward ratios will be estimated separately by (4.4). -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}

def probeWindow (d : ℕ) (k : Fin n) :=
  Finset.univ.filter fun j ↦ openBlockDistance k j ≤ d

theorem probeWindow_card_le (d : ℕ) (k : Fin n) :
    (probeWindow d k).card ≤ 2*d+1 := by
  have h (i : probeWindow d k) : openBlockDistance k i.val ≤ d :=
    (Finset.mem_filter.mp i.property).2
  let f (i : probeWindow d k) : Fin (2*d+1) :=
    ⟨i.val.val + d - k.val, by have := h i; unfold openBlockDistance at *; omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he := congrArg Fin.val hij
    have hi := h i
    have hj := h j
    simp only [f] at he
    unfold openBlockDistance at hi hj
    apply Subtype.ext
    apply Fin.ext
    omega
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hf

theorem probeWindow_card_ge (hn : W ≤ n) (k : Fin n) :
    W ≤ (probeWindow W k).card := by
  let f (i : Fin W) : probeWindow W k :=
    ⟨⟨min k.val (n-W) + i.val,by omega⟩,by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      simp only [openBlockDistance]
      omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext (Nat.add_left_cancel (congrArg (fun a : probeWindow W k ↦ a.val.val) hij))
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective f hf

theorem probeWindow_one (k : Fin n) :
    probeWindow 1 k = Finset.univ.filter (OpenAdjacent k) := by
  unfold probeWindow
  apply Finset.filter_congr
  intro i _
  simp only [OpenAdjacent,openBlockDistance,Fin.ext_iff]
  omega

def probeTailCost (k : Fin n) (v : BandVector W n) : ℝ :=
  (∑ j ∈ probeWindow 1 k, Real.sqrt (blockMass v j / blockMass v k)) +
  (∑ j ∈ probeWindow W k, Real.sqrt (blockMass v k / blockMass v j)) / W +
  (∑ j, Real.sqrt (blockMass v j / blockMass v k)) / W

theorem probeTailCost_nonneg (k : Fin n) (v : BandVector W n) :
    0 ≤ probeTailCost k v := by unfold probeTailCost; positivity

theorem measurable_probeTailCost (k : Fin n) :
    Measurable (probeTailCost (W:=W) k) := by
  have hm (i j : Fin n) : Measurable fun v : BandVector W n ↦
      Real.sqrt (blockMass v i / blockMass v j) :=
    ((continuous_blockMass i).measurable.div (continuous_blockMass j).measurable).sqrt
  exact ((Finset.measurable_fun_sum _ fun j _ ↦ hm j k).add
    ((Finset.measurable_fun_sum _ fun j _ ↦ hm k j).div_const _)).add
    ((Finset.measurable_fun_sum _ fun j _ ↦ hm j k).div_const _)

theorem probeTailCost_smul (k : Fin n) (v : BandVector W n) {a : ℂ} (ha : a ≠ 0) :
    probeTailCost k (a • v) = probeTailCost k v := by
  have he (b : Fin n) : blockMass (a • v) b = ‖a‖^2 * blockMass v b := by
    simp only [blockMass, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]
  unfold probeTailCost
  simp_rw [he,mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))]

theorem probeTailCost_neighbor {k : Fin n} {v : BandVector W n} {T : ℝ}
    (hk : 0 < blockMass v k) (h : probeTailCost k v ≤ T) :
    openKernelNeighborMass v k ≤ T^2 * blockMass v k := by
  let S := probeWindow 1 k
  let g (j : Fin n) := Real.sqrt (blockMass v j / blockMass v k)
  have hg (j : Fin n) : 0 ≤ g j := Real.sqrt_nonneg _
  have hs : (∑ j ∈ S, g j) ≤ T := by
    refine le_trans ?_ h
    unfold probeTailCost
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  have he : openKernelNeighborMass v k = ∑ j ∈ S,blockMass v j := by
    unfold S openKernelNeighborMass
    rw [probeWindow_one]
    simpa only [Finset.subtype_univ] using
      Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (p:=OpenAdjacent k) (blockMass v)
  rw [he,← div_le_iff₀ hk,Finset.sum_div]
  have ht := (Finset.sum_nonneg (s:=S) (fun j _ ↦ hg j)).trans hs
  calc
    _ ≤ ∑ j ∈ S, g j * T := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have h' := mul_le_mul_of_nonneg_left
        ((Finset.single_le_sum (s:=S) (fun b _ ↦ hg b) hj).trans hs) (hg j)
      rw [← sq,show (g j)^2 = _ from Real.sq_sqrt
        (div_nonneg (show 0 ≤ blockMass v j by unfold blockMass; positivity) hk.le)] at h'
      exact h'
    _ ≤ _ := by rw [← Finset.sum_mul,sq]; exact mul_le_mul_of_nonneg_right hs ht

end NHBandPoisson

