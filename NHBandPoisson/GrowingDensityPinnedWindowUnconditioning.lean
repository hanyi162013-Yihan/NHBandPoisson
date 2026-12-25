module

public import NHBandPoisson.GrowingDensityPinnedTableFlatInputs

/-! Sum the conditional concentration over every exterior configuration.
The good cut event is constant on each exterior fiber. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {n W : ℕ}

def growingDensityPinnedWindowGoodCuts (W : ℕ) (q ε : ℝ)
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) : Prop :=
  ∀ e, growingDensityPinnedWindowCut R e → ¬growingDensityTableRightCutBad W q ε x e

noncomputable instance (W : ℕ) (q ε : ℝ) (R : Finset (Fin (n+1))) (x : KernelFullTable n) :
    Decidable (growingDensityPinnedWindowGoodCuts W q ε R x) := by
  unfold growingDensityPinnedWindowGoodCuts
  infer_instance

theorem growingDensityPinnedExteriorFiber_cut_flux_eq (W : ℕ) (r : Fin (n+1))
    (R : Finset (Fin (n+1))) (x z : KernelFullTable n)
    (hx : x∈growingDensityPinnedFeasibleTables W r) (hz : z∈growingDensityPinnedExteriorFiber W r R x)
    (e : Fin n) (he : growingDensityPinnedWindowCut R e) :
    z.2 e.castSucc e.succ=x.2 e.castSucc e.succ := by
  obtain ⟨hZ,hExt⟩ := (mem_growingDensityPinnedExteriorFiber W r R x z).mp hz
  by_cases hL : e.castSucc∈R
  · have hR : e.succ∉R := fun h ↦ he.2 ⟨hL,h⟩
    have hSym (u : KernelFullTable n) (hu : u∈growingDensityPinnedFeasibleTables W r) :
        u.2 e.castSucc e.succ=u.2 e.succ e.castSucc := by
      obtain ⟨hr,hc,hs⟩ := (mem_canonicalSupportedTables _ _ OpenAdjacent _).mp (Finset.mem_sigma.mp hu).2
      exact growingDensityTableFlux_eq_reverse _ _ hr hc hs e
    rw [hSym z hZ,hSym x hx]
    exact (hExt _ hR).2 _
  · exact (hExt _ hL).2 _

theorem growingDensityPinnedExteriorFiber_goodCuts_iff (W : ℕ) (r : Fin (n+1)) (q ε : ℝ)
    (R : Finset (Fin (n+1))) (x z : KernelFullTable n)
    (hx : x∈growingDensityPinnedFeasibleTables W r) (hz : z∈growingDensityPinnedExteriorFiber W r R x) :
    growingDensityPinnedWindowGoodCuts W q ε R z ↔ growingDensityPinnedWindowGoodCuts W q ε R x := by
  unfold growingDensityPinnedWindowGoodCuts
  exact ⟨fun h e he ↦ by
    have h' := h e he
    unfold growingDensityTableRightCutBad at h' ⊢
    rwa [growingDensityPinnedExteriorFiber_cut_flux_eq W r R x z hx hz e he] at h',
    fun h e he ↦ by
      have h' := h e he
      unfold growingDensityTableRightCutBad at h' ⊢
      rwa [growingDensityPinnedExteriorFiber_cut_flux_eq W r R x z hx hz e he]⟩

def growingDensityPinnedExteriorKey (R : Finset (Fin (n+1))) (x : KernelFullTable n) : KernelFullTable n :=
  ⟨fun i ↦ if i∈R then 0 else x.1 i,fun i j ↦ if i∈R then 0 else x.2 i j⟩

theorem growingDensityPinnedExteriorFiber_eq_filter (W : ℕ) (r : Fin (n+1))
    (R : Finset (Fin (n+1))) (x : KernelFullTable n) :
    growingDensityPinnedExteriorFiber W r R x =
      (growingDensityPinnedFeasibleTables W r).filter
        (fun z ↦ growingDensityPinnedExteriorKey R z=growingDensityPinnedExteriorKey R x) := by
  classical
  ext z
  rw [mem_growingDensityPinnedExteriorFiber,Finset.mem_filter]
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · intro h
    apply Sigma.ext
    · funext i
      by_cases hi : i∈R <;> simp [growingDensityPinnedExteriorKey,hi,h]
    · apply heq_of_eq
      funext i j
      by_cases hi : i∈R
      · simp [growingDensityPinnedExteriorKey,hi]
      · simp [growingDensityPinnedExteriorKey,hi,(h i hi).2 j]
  · intro h i hi
    have h1 : (growingDensityPinnedExteriorKey R z).1=(growingDensityPinnedExteriorKey R x).1 :=
      congrArg Sigma.fst h
    have h2 : (growingDensityPinnedExteriorKey R z).2=(growingDensityPinnedExteriorKey R x).2 :=
      congrArg (fun u : KernelFullTable n ↦ u.2) h
    exact ⟨by simpa [growingDensityPinnedExteriorKey,hi] using congrFun h1 i,
      fun j ↦ by simpa [growingDensityPinnedExteriorKey,hi] using congrFun (congrFun h2 i) j⟩

theorem growingDensityPinnedFixedSignTableProbability_goodCuts_badRow_le (hW : 2≤W)
    (r : Fin (n+1)) (transverse : Bool) (κ : OpenPathEdgeAssignment n) (q δ D εCut ε : ℝ)
    (hq : 0≤q) (hδ : 0<δ) (hq' : q≤1-δ) (hD : 0≤D) (hδW : 12≤δ*(W:ℝ))
    (y : Fin n → ℝ) (hy : ∀ e, |y e|≤D)
    (R : Finset (Fin (n+1))) (hInterior : ∀ i∈R, 0 < i.val ∧ i.val < n)
    (i : ↥R) (η : ℕ) (hLarge : 2*η+2≤(W-kernelBalancedLevel W q)/3)
    (hη : (W:ℝ)*εCut+1≤(η:ℝ)) (hε : 0≤ε) (hε' : ε≤2) (hεW : 2≤(W:ℝ)*ε) :
    (∑ z∈growingDensityPinnedFeasibleTables W r,
      if growingDensityPinnedWindowGoodCuts W q εCut R z ∧
        kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable z i.val)
      then growingDensityPinnedFixedSignTableProbability W r transverse κ q y z else 0) ≤
      ((Real.exp (2*D)*(1+3*(W:ℝ)))^R.card/growingDensityPinnedWindowNormalizerLower W κ q D R η) *
        (8*Real.exp (-(W:ℝ)*ε^2/16)) := by
  classical
  let S := growingDensityPinnedFeasibleTables W r
  let key := growingDensityPinnedExteriorKey R
  let raw := growingDensityPinnedFixedSignTableWeight W r transverse κ q y
  let Z := growingDensityPinnedFixedSignTableNormalizer W r transverse κ q y
  let good := growingDensityPinnedWindowGoodCuts W q εCut R
  let bad (z : KernelFullTable n) := kernelReferenceRowBad W q ε (kernelReferenceRowsOfTable z i.val)
  let F := fun z ↦ if good z ∧ bad z then raw z else 0
  let C := ((Real.exp (2*D)*(1+3*(W:ℝ)))^R.card/growingDensityPinnedWindowNormalizerLower W κ q D R η) *
    (8*Real.exp (-(W:ℝ)*ε^2/16))
  have hW₀ : 0<W := by omega
  have hq₁ : q<1 := by linarith
  have hZN := growingDensityPinnedFixedSignTableNormalizer_lower hW r transverse κ q δ D hq hδ hq' hδW hD y hy
  have hZ : 0<Z := (by unfold growingDensityPinnedFixedSignNormalizerLower; positivity :
    0<growingDensityPinnedFixedSignNormalizerLower W n δ D).trans_le hZN
  have hC : 0≤C := by unfold C growingDensityPinnedWindowNormalizerLower growingDensityPinnedWindowFactorBase; positivity
  have hRaw (z : KernelFullTable n) (hz : z∈S) : 0≤raw z := by
    have h := (growingDensityPinnedFixedSignTableProbability_bounds hW r transverse κ q δ D
      hq hδ hq' hδW hD y hy z hz).1
    change 0≤raw z/Z at h
    simpa only [zero_mul] using (le_div_iff₀ hZ).mp h
  have hF (x : KernelFullTable n) (hx : x∈S) :
      (∑ z∈growingDensityPinnedExteriorFiber W r R x,F z)≤
        C*(∑ z∈growingDensityPinnedExteriorFiber W r R x,raw z) := by
    let T := growingDensityPinnedExteriorFiber W r R x
    let J := ∑ z∈T,raw z
    let E := growingDensityPinnedWindowWeight W r transverse κ q y Rᶜ x
    have ht (z : KernelFullTable n) (hz : z∈T) : 0≤raw z :=
      hRaw z ((mem_growingDensityPinnedExteriorFiber W r R x z).mp hz).1
    have hJ : 0≤J := Finset.sum_nonneg ht
    have hGood (z : KernelFullTable n) (hz : z∈T) : good z ↔ good x :=
      growingDensityPinnedExteriorFiber_goodCuts_iff W r q εCut R x z hx hz
    change (∑ z∈T,F z)≤C*J
    by_cases h : good x
    · by_cases hJ₀ : J=0
      · rw [hJ₀,mul_zero,← hJ₀]
        apply Finset.sum_le_sum
        intro z hz
        unfold F
        split
        · exact le_rfl
        · exact ht z hz
      · have hJP : 0<J := lt_of_le_of_ne hJ (Ne.symm hJ₀)
        have hE : E≠0 := by
          intro hE₀
          apply hJ₀
          unfold J
          apply Finset.sum_eq_zero
          intro z hz
          unfold raw
          rw [growingDensityPinnedFixedSignTableWeight_eq_window_mul_exterior W r transverse κ q y R x z hz]
          change _*E=0
          rw [hE₀,mul_zero]
        have hCut : ∀ e, growingDensityPinnedWindowCut R e →
            x.2 e.castSucc e.succ≤(W-kernelBalancedLevel W q)/3+η ∧
            (W-kernelBalancedLevel W q)/3≤x.2 e.castSucc e.succ+η :=
          fun e he ↦ growingDensityPinnedGoodCut_near_rounded W q εCut hq hq₁ x e η hη (h e he) hW₀
        have hTail :=
          growingDensityPinnedFixedSignTableProbability_conditioned_exterior_badRow_le hW r transverse κ
            q D ε hq hq₁ hD y hy R hInterior i x hx η hLarge hCut hE hε hε' hεW
        apply (div_le_iff₀ hJP).mp
        rw [Finset.sum_div]
        refine le_trans ?_ hTail
        apply Finset.sum_le_sum
        intro z hz
        simp only [F,(hGood z hz).mpr h,true_and]
        change (if bad z then raw z else 0)/J ≤ (if bad z then raw z/J else 0)
        by_cases hb : bad z <;> simp [hb]
    · have hZero (z : KernelFullTable n) (hz : z∈T) : F z=0 := by
        have hz' : ¬good z := fun h' ↦ h ((hGood z hz).mp h')
        simp [F,hz']
      rw [Finset.sum_eq_zero hZero]
      exact mul_nonneg hC hJ
  have hSum : (∑ z∈S,F z)≤C*Z := by
    let T := S.image key
    have hMap : ∀ x∈S, key x∈T := fun x hx ↦ Finset.mem_image_of_mem key hx
    dsimp only [Z,growingDensityPinnedFixedSignTableNormalizer]
    rw [← Finset.sum_fiberwise_of_maps_to hMap F,← Finset.sum_fiberwise_of_maps_to hMap raw,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    have hh := hF x hx
    rw [growingDensityPinnedExteriorFiber_eq_filter W r R x] at hh
    exact hh
  have he : (∑ z∈S,if good z ∧ bad z then
      growingDensityPinnedFixedSignTableProbability W r transverse κ q y z else 0) =
        (∑ z∈S,F z)/Z := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro z _
    unfold F growingDensityPinnedFixedSignTableProbability
    split <;> simp [raw,Z]
  change (∑ z∈S,if good z ∧ bad z then
    growingDensityPinnedFixedSignTableProbability W r transverse κ q y z else 0)≤C
  rw [he]
  exact (div_le_iff₀ hZ).mpr hSum

end NHBandPoisson
