module

public import NHBandPoisson.CrossoverArcLogarithmicPairs
public import NHBandPoisson.CrossoverFiniteRootDiskEnergy

/-! Measurable root sums and their finite scaled root measures for the
spectral averaging comparison. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {W L : ℕ}
local notation "M" => BandMatrix W L

def crossoverRingArcRootSum (A : Finset (Fin L)) (a : Fin L→ℂ) (ε : ℂ)
    (f : M × ℂ→ℝ≥0∞) (X : M) : ℝ≥0∞ :=
  ∑' z : crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε),f (X,z)

theorem measurable_crossoverRingArcRootSum (A : Finset (Fin L)) (a : Fin L→ℂ) (ε : ℂ)
    (f : M × ℂ→ℝ≥0∞) (hf : Measurable f) : Measurable (crossoverRingArcRootSum A a ε f) := by
  let hBorel : BorelSpace M := inferInstanceAs (BorelSpace (Site W L→Site W L→ℂ))
  exact @measurable_crossoverArcSimpleRootSum M _ _ _ _ _ _ hBorel _
    (analyticAt_eval_crossoverRingArcPencil_joint A a ε) _ (hf.comp measurable_swap)

theorem crossoverRingArcRootSum_eq_sum_roots (A : Finset (Fin L)) (a : Fin L→ℂ) (ε : ℂ)
    (f : M × ℂ→ℝ≥0∞) (X : M)
    (hp : (crossoverRingArcPencilPolynomial A X a ε).Separable) :
    crossoverRingArcRootSum A a ε f X=∑ z∈(crossoverRingArcPencilPolynomial A X a ε).roots.toFinset,f (X,z) := by
  classical
  let p := crossoverRingArcPencilPolynomial A X a ε
  let e : crossoverArcSimpleRoots p≃p.roots.toFinset :=
    Equiv.subtypeEquivRight (fun z ↦ Set.ext_iff.mp (crossoverArcSimpleRoots_eq_roots p hp) z)
  calc
    crossoverRingArcRootSum A a ε f X=∑' z : p.roots.toFinset,f (X,(z:ℂ)) :=
      e.tsum_eq (fun z ↦ f (X,(z:ℂ)))
    _ = ∑ z : p.roots.toFinset,f (X,(z:ℂ)) := tsum_fintype _
    _ = ∑ z∈p.roots.toFinset,f (X,z) := Finset.sum_coe_sort p.roots.toFinset (fun z : ℂ ↦ f (X,z))

theorem ae_crossoverRingArcPencilPolynomial_separable (hW : 0<W)
    (A : Finset (Fin L)) (a : Fin L→ℂ) {ε : ℂ} (hε : ε≠0) :
    ∀ᵐ X ∂matrixLaw W L,(crossoverRingArcPencilPolynomial A X a ε).Separable := by
  let S := A.product (Finset.univ : Finset (Fin W))
  exact (ae_crossoverWeightedPencilPolynomial_degree_separable hW S (fun i ↦ -ε*a i.1)
    (fun _ ↦ -ε) (fun _ _ ↦ neg_ne_zero.mpr hε)).mono fun _ hx ↦ hx.2

theorem crossoverRingArcRootSum_le_card_mul (A : Finset (Fin L)) (a : Fin L→ℂ) (ε : ℂ)
    (f : M × ℂ→ℝ≥0∞) (X : M) {C : ℝ≥0∞} (hf : ∀ z,f (X,z)≤C) :
    crossoverRingArcRootSum A a ε f X≤(W*A.card:ℝ≥0∞)*C := by
  classical
  let p := crossoverRingArcPencilPolynomial A X a ε
  let R := crossoverArcSimpleRoots p
  let : Finite R := (finite_crossoverArcSimpleRoots p).to_subtype
  let : Fintype R := Fintype.ofFinite R
  let i (z : R) : p.roots.toFinset := ⟨z,by
    have hp : p≠0 := by intro h; have h' := z.property.2; simp [h] at h'
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr z.property.1)⟩
  have hi : Function.Injective i := fun _ _ h ↦ Subtype.ext (congrArg (fun z : p.roots.toFinset ↦ (z:ℂ)) h)
  have hDeg : p.natDegree≤W*A.card := by
    unfold p crossoverRingArcPencilPolynomial crossoverArcPencilPolynomial
    refine (natDegree_crossoverWeightedPencilPolynomial_le _ _ _).trans ?_
    simp [Finset.card_product,Nat.mul_comm]
  have hCard : Fintype.card R≤W*A.card := by
    refine (Fintype.card_le_of_injective i hi).trans ?_
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans (p.card_roots'.trans hDeg)
  change (∑' z : R,f (X,z))≤_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _z : R,C := Finset.sum_le_sum fun z _ ↦ hf z
    _ = (Fintype.card R:ℝ≥0∞)*C := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul' (by exact_mod_cast hCard) le_rfl

theorem crossoverRingArcRootSum_ne_top (A : Finset (Fin L)) (a : Fin L→ℂ) (ε : ℂ)
    (f : M × ℂ→ℝ≥0∞) (X : M) (hf : ∀ z,f (X,z)≠⊤) :
    crossoverRingArcRootSum A a ε f X≠⊤ := by
  let R := crossoverArcSimpleRoots (crossoverRingArcPencilPolynomial A X a ε)
  let : Finite R := (finite_crossoverArcSimpleRoots _).to_subtype
  let : Fintype R := Fintype.ofFinite R
  change (∑' z : R,f (X,z))≠⊤
  rw [tsum_fintype]
  exact ENNReal.sum_ne_top.mpr fun z _ ↦ hf z

def crossoverRingArcScaledRootSum (A : Finset (Fin L)) (a : Fin L→ℂ) (ε : ℂ)
    (m h : ℝ) (g : ℂ→ℝ≥0∞) (X : M) : ℝ≥0∞ :=
  ENNReal.ofReal h*crossoverRingArcRootSum A a ε (fun p ↦ g (p.2/(m:ℂ))) X

theorem measurable_crossoverRingArcScaledRootSum (A : Finset (Fin L)) (a : Fin L→ℂ) (ε : ℂ)
    (m h : ℝ) (g : ℂ→ℝ≥0∞) (hg : Measurable g) :
    Measurable (crossoverRingArcScaledRootSum (W:=W) A a ε m h g) :=
  measurable_const.mul (measurable_crossoverRingArcRootSum A a ε _ (hg.comp (measurable_snd.div_const _)))

theorem crossoverRingArcScaledRootSum_toReal_eq_sum (A : Finset (Fin L)) (a : Fin L→ℂ) (ε : ℂ)
    (m : ℝ) {h : ℝ} (hh : 0≤h) (g : ℂ→ℝ≥0∞) (hg : ∀ z,g z≠⊤) (X : M)
    (hp : (crossoverRingArcPencilPolynomial A X a ε).Separable) :
    (crossoverRingArcScaledRootSum A a ε m h g X).toReal=
      h*∑ z∈(crossoverRingArcPencilPolynomial A X a ε).roots.toFinset,(g (z/(m:ℂ))).toReal := by
  rw [crossoverRingArcScaledRootSum,crossoverRingArcRootSum_eq_sum_roots A a ε _ X hp,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hh]
  have h : (∑ z∈(crossoverRingArcPencilPolynomial A X a ε).roots.toFinset,g (z/(m:ℂ))).toReal=
      ∑ z∈(crossoverRingArcPencilPolynomial A X a ε).roots.toFinset,(g (z/(m:ℂ))).toReal :=
    ENNReal.toReal_sum (fun z _ ↦ hg (z/(m:ℂ)))
  rw [h]

theorem integrable_crossoverRingArcScaledRootSum_toReal (A : Finset (Fin L)) (a : Fin L→ℂ) (ε : ℂ)
    (m h : ℝ) (g : ℂ→ℝ≥0∞) (hg : Measurable g) {C : ℝ≥0∞} (hC : C≠⊤) (hB : ∀ z,g z≤C) :
    Integrable (fun X : M ↦ (crossoverRingArcScaledRootSum A a ε m h g X).toReal) (matrixLaw W L) := by
  let V := ENNReal.ofReal h*((W*A.card:ℝ≥0∞)*C)
  have hV : V≠⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) hC)
  have hF := measurable_crossoverRingArcScaledRootSum (W:=W) A a ε m h g hg
  refine (integrable_const V.toReal).mono' hF.ennreal_toReal.aestronglyMeasurable (ae_of_all _ fun X ↦ ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  apply ENNReal.toReal_mono hV
  exact mul_le_mul' le_rfl (crossoverRingArcRootSum_le_card_mul A a ε _ X (fun z ↦ hB (z/(m:ℂ))))

def crossoverRingArcScaledLogarithmicPairSum (A : Finset (Fin L)) (a : Fin L→ℂ) (ε : ℂ)
    (s m h : ℝ) (g : ℂ→ℝ≥0∞) (X : M) : ℝ≥0∞ :=
  ENNReal.ofReal (h^2*(Real.pi*s^2)⁻¹)*crossoverRingArcRootSum A a ε
    (fun p ↦ g (p.2/(m:ℂ))*crossoverRingArcLogarithmicCompanion A a ε (s*m) p) X

theorem measurable_crossoverRingArcScaledLogarithmicPairSum (A : Finset (Fin L)) (a : Fin L→ℂ) (ε : ℂ)
    (s m h : ℝ) (g : ℂ→ℝ≥0∞) (hg : Measurable g) :
    Measurable (crossoverRingArcScaledLogarithmicPairSum (W:=W) A a ε s m h g) :=
  measurable_const.mul (measurable_crossoverRingArcRootSum A a ε _
    ((hg.comp (measurable_snd.div_const _)).mul (measurable_crossoverRingArcLogarithmicCompanion A a ε (s*m))))

theorem crossoverRingArcScaledLogarithmicPairSum_toReal_eq_sum (A : Finset (Fin L)) (a : Fin L→ℂ) (ε : ℂ)
    (s : ℝ) {m : ℝ} (hm : 0 < m) (h : ℝ) (g : ℂ→ℝ≥0∞) (hg : ∀ z,g z≠⊤) (X : M)
    (hp : (crossoverRingArcPencilPolynomial A X a ε).Separable) :
    let S := (crossoverRingArcPencilPolynomial A X a ε).roots.toFinset
    (crossoverRingArcScaledLogarithmicPairSum A a ε s m h g X).toReal =
      h^2*∑ u∈S,(g (u/(m:ℂ))).toReal*∑ v∈S,(crossoverLogarithmicDiskDensity s ((u-v)/(m:ℂ))).toReal := by
  intro S
  let q := (Real.pi*s^2)⁻¹
  have hFin (u : ℂ) : g (u/(m:ℂ))*crossoverRingArcLogarithmicCompanion A a ε (s*m) (X,u)≠⊤ :=
    ENNReal.mul_ne_top (hg _) (crossoverRingArcLogarithmicCompanion_ne_top A a ε _ _)
  have hRoot (u : ℂ) : crossoverRingArcLogarithmicCompanion A a ε (s*m) (X,u)=
      ∑ v∈S,crossoverArcLogarithmicPairWeight (s*m) (v-u) :=
    crossoverRingArcRootSum_eq_sum_roots A a ε (fun p ↦ crossoverArcLogarithmicPairWeight (s*m) (p.2-u)) X hp
  unfold crossoverRingArcScaledLogarithmicPairSum
  rw [crossoverRingArcRootSum_eq_sum_roots A a ε _ X hp,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  have hOuter : (∑ u∈S,g (u/(m:ℂ))*crossoverRingArcLogarithmicCompanion A a ε (s*m) (X,u)).toReal=
      ∑ u∈S,(g (u/(m:ℂ))).toReal*(crossoverRingArcLogarithmicCompanion A a ε (s*m) (X,u)).toReal := by
    rw [ENNReal.toReal_sum (fun u _ ↦ hFin u)]
    simp only [ENNReal.toReal_mul]
  rw [hOuter,mul_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  have hInner : (∑ v∈S,crossoverArcLogarithmicPairWeight (s*m) (v-u)).toReal=
      ∑ v∈S,(crossoverArcLogarithmicPairWeight (s*m) (v-u)).toReal :=
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)
  rw [hRoot,hInner]
  change q*((g (u/(m:ℂ))).toReal*∑ v∈S,(crossoverArcLogarithmicPairWeight (s*m) (v-u)).toReal)=_
  rw [mul_left_comm q,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [crossoverLogarithmicDiskDensity_rescaled_pairWeight hm,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [q,crossoverArcLogarithmicPairWeight,logarithmicDiskWeight,norm_sub_rev v u]

theorem ae_crossoverRingArcScaledDiskMassSquared_le_energy_terms
    (hW : 0<W) (A : Finset (Fin L)) (a : Fin L→ℂ) {ε : ℂ} (hε : ε≠0)
    {m h r δ : ℝ} (hm : 0 < m) (hh : 0≤h) (hδ : 0<δ) (hsmall : 8*δ≤r) (x : ℂ) :
    let D := closedBall x 1
    let g := D.indicator (fun _ ↦ (1:ℝ≥0∞))
    let s := r+4*δ
    let νD := crossoverUnitDiskAreaLaw x
    let K (z : ℂ) := (crossoverSmoothedLogarithmicDiskDensity r δ z).toReal
    let V := volume.real (closedBall x (1+(r+2*δ)))
    let N (X : M) := (crossoverRingArcScaledRootSum A a ε m h g X).toReal
    let P (X : M) := (crossoverRingArcScaledLogarithmicPairSum A a ε s m h g X).toReal
    let C (X : M) := (crossoverRingArcScaledRootSum A a ε m h
      (fun z ↦ ENNReal.ofReal (crossoverSmoothedLogarithmicDiskTest r δ x z)) X).toReal
    ∀ᵐ X ∂matrixLaw W L,
      (N X-1)^2≤V*(h*N X*(Real.pi*δ^2)⁻¹+(s/r)^2*P X-2*C X+crossoverDiskKernelEnergy K νD νD) := by
  classical
  intro D g s νD K V N P C
  have hr : 0<r := by linarith
  filter_upwards [ae_crossoverRingArcPencilPolynomial_separable hW A a hε] with X hp
  let S := (crossoverRingArcPencilPolynomial A X a ε).roots.toFinset
  let T := S.filter (fun z ↦ z/(m:ℂ)∈D)
  let ζ := crossoverFiniteScaledRootMeasure T m h
  have hST : T⊆S := Finset.filter_subset _ _
  have hT (z : ℂ) (hz : z∈T) : z/(m:ℂ)∈D := (Finset.mem_filter.mp hz).2
  have hg (z : ℂ) : g z≠⊤ := by by_cases hz : z∈D <;> simp [g,hz]
  have hG (z : ℂ) : (g (z/(m:ℂ))).toReal=if z/(m:ℂ)∈D then 1 else 0 := by
    by_cases hz : z/(m:ℂ)∈D <;> simp [g,hz]
  have hN : ζ.real univ=N X := by
    rw [crossoverFiniteScaledRootMeasure_real_univ T m hh]
    change h*(T.card:ℝ)=(crossoverRingArcScaledRootSum A a ε m h g X).toReal
    rw [crossoverRingArcScaledRootSum_toReal_eq_sum A a ε m hh g hg X hp]
    simp only [hG,← Finset.sum_filter,T,S,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hP : h^2*∑ u∈T,∑ v∈S,(crossoverLogarithmicDiskDensity s ((u-v)/(m:ℂ))).toReal=P X := by
    change _=(crossoverRingArcScaledLogarithmicPairSum A a ε s m h g X).toReal
    rw [crossoverRingArcScaledLogarithmicPairSum_toReal_eq_sum A a ε s hm h g hg X hp]
    congr 1
    simp only [T,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    simp only [hG]
    split <;> simp [S]
  have hC : crossoverDiskKernelEnergy K ζ νD=C X := by
    rw [crossoverDiskKernelEnergy_crossoverFiniteScaledRootMeasure_left K T m hh νD]
    change _=(crossoverRingArcScaledRootSum A a ε m h
      (fun z ↦ ENNReal.ofReal (crossoverSmoothedLogarithmicDiskTest r δ x z)) X).toReal
    rw [crossoverRingArcScaledRootSum_toReal_eq_sum A a ε m hh _ (fun _ ↦ ENNReal.ofReal_ne_top) X hp]
    simp only [ENNReal.toReal_ofReal (crossoverSmoothedLogarithmicDiskTest_nonneg _ _ _ _)]
    congr 1
    simp only [T,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    rfl
  have hVar := sq_mass_sub_le_crossoverSmoothedLogarithmicDiskEnergy hr hδ x ζ νD
    (ae_crossoverFiniteScaledRootMeasure_mem T m h measurableSet_closedBall hT)
    (ae_crossoverUnitDiskAreaLaw_mem x)
  dsimp only at hVar
  rw [crossoverUnitDiskAreaLaw_real_univ,hN,hC] at hVar
  refine hVar.trans (mul_le_mul_of_nonneg_left ?_ (by exact ENNReal.toReal_nonneg))
  have hE := crossoverDiskKernelEnergy_finiteScaledRootMeasure_le S T hST hm hh hδ hsmall
  dsimp only at hE
  rw [hN,hP] at hE
  linarith only [hE]

end NHBandPoisson
