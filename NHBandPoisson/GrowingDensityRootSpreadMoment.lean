module

public import NHBandPoisson.GrowingDensityRootProfileCounts

/-! The distinguished amplitude mean spreads over the surviving rows in
its block. At a distinguished deletion there is no root amplitude mean. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ} {a : Fin W}

def growingDensityRootLiftBondVector {I : Type*} (e : Fin n↪I) (v : Fin n→ℂ) : I→ℂ :=
  Function.extend e v 0

def growingDensityRootLiftBondMatrix {I : Type*} (e : Fin n↪I) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix I I ℂ :=
  Matrix.of (Function.extend e (fun j ↦ growingDensityRootLiftBondVector e (Q j)) 0)

@[simp] theorem growingDensityRootLiftBondVector_apply {I : Type*} (e : Fin n↪I) (v : Fin n→ℂ)
    (j : Fin n) : growingDensityRootLiftBondVector e v (e j)=v j :=
  e.injective.extend_apply _ _ _

@[simp] theorem growingDensityRootLiftBondMatrix_apply {I : Type*} (e : Fin n↪I)
    (Q : Matrix (Fin n) (Fin n) ℂ) (j k : Fin n) :
    growingDensityRootLiftBondMatrix e Q (e j) (e k)=Q j k := by
  unfold growingDensityRootLiftBondMatrix
  rw [Matrix.of_apply,e.injective.extend_apply,growingDensityRootLiftBondVector_apply]

theorem growingDensityRootLiftBondVector_zero {I : Type*} (e : Fin n↪I) (v : Fin n→ℂ)
    (j : I) (hj : ¬∃ i, e i=j) : growingDensityRootLiftBondVector e v j=0 :=
  Function.extend_apply' _ _ _ hj

theorem growingDensityRootLiftBondMatrix_zero {I : Type*} (e : Fin n↪I)
    (Q : Matrix (Fin n) (Fin n) ℂ) (j k : I) (h : (¬∃ i,e i=j) ∨ (¬∃ i,e i=k)) :
    growingDensityRootLiftBondMatrix e Q j k=0 := by
  unfold growingDensityRootLiftBondMatrix
  rw [Matrix.of_apply]
  rcases h with hj | hk
  · rw [Function.extend_apply' _ _ _ hj]
    rfl
  · by_cases hj : ∃ i,e i=j
    · obtain ⟨i,rfl⟩ := hj
      rw [e.injective.extend_apply]
      exact growingDensityRootLiftBondVector_zero e _ k hk
    · rw [Function.extend_apply' _ _ _ hj]
      rfl

theorem mem_growingDensityRootRemainingAmplitude_iff_bond (d : Site W (n+1))
    (s : Finset (KernelRetainedSites a n)) (hs : s⊆growingDensityRootForcedCoordinates a d)
    (i : GrowingDensityRootRemaining s) :
    i∈growingDensityRootRemainingAmplitude s ↔ ∃ j,growingDensityRootRemainingBond d s hs j=i := by
  rw [growingDensityRootRemainingAmplitude_eq_map d s hs,Finset.mem_map]
  simp

theorem growingDensityRootLiftBondMatrix_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    (e : Fin n↪I) (Q : Matrix (Fin n) (Fin n) ℂ) (hQ : Q.PosSemidef) :
    (growingDensityRootLiftBondMatrix e Q).PosSemidef := by
  have h : growingDensityRootLiftBondMatrix e Q =
      maskMoment (Finset.univ.map e) (growingDensityRootLiftBondMatrix e Q) := by
    ext i j
    by_cases hi : ∃ u,e u=i
    · by_cases hj : ∃ u,e u=j
      · simp [maskMoment,Finset.mem_map,hi,hj]
      · simp [maskMoment,Finset.mem_map,hj,growingDensityRootLiftBondMatrix_zero e Q i j (Or.inr hj)]
    · simp [maskMoment,Finset.mem_map,hi,growingDensityRootLiftBondMatrix_zero e Q i j (Or.inl hi)]
  rw [h]
  apply posSemidef_maskMoment_of_submatrix
  have hSub : (growingDensityRootLiftBondMatrix e Q).submatrix e e=Q := by
    ext i j
    simp
  rw [hSub]
  exact hQ

def growingDensityRootDistinguished (d : Site W (n+1))
    (s : Finset (KernelRetainedSites a n)) (hs : s⊆growingDensityRootForcedCoordinates a d)
    (b : Fin (n+1)) : Option (GrowingDensityRootRemaining s) :=
  if hd : (b,a)≠d then
    let E := growingDensityRootRetainedRowEquiv a d
    let i := E.symm ⟨(b,a),hd⟩
    some ⟨i,fun hi ↦
      have he : openCofactorRetainedOutput a d i=(b,a) := congrArg Subtype.val (E.apply_symm_apply _)
      ((mem_growingDensityRootForcedCoordinates a d i).mp (hs hi)) (congrArg Prod.snd he)⟩
  else none

theorem growingDensityRootDistinguished_iff (d : Site W (n+1))
    (s : Finset (KernelRetainedSites a n)) (hs : s⊆growingDensityRootForcedCoordinates a d)
    (b : Fin (n+1)) (i : GrowingDensityRootRemaining s) :
    growingDensityRootDistinguished d s hs b=some i ↔ openCofactorRetainedOutput a d i.val=(b,a) := by
  unfold growingDensityRootDistinguished
  split
  · rename_i hd
    let E := growingDensityRootRetainedRowEquiv a d
    have hI : ∀ u : KernelRetainedSites a n, E u=⟨(b,a),hd⟩ ↔
        openCofactorRetainedOutput a d u=(b,a) := by
      intro u
      exact ⟨congrArg Subtype.val,fun h ↦ Subtype.ext h⟩
    rw [Option.some.injEq,Subtype.ext_iff,Equiv.symm_apply_eq]
    exact eq_comm.trans (hI _)
  · rename_i hd
    have h : openCofactorRetainedOutput a d i.val≠(b,a) :=
      fun he ↦ openCofactorRetainedOutput_ne a d i.val (he.trans (not_ne_iff.mp hd))
    simp [h]

theorem growingDensityRootDistinguished_isSome (d : Site W (n+1))
    (s : Finset (KernelRetainedSites a n)) (hs : s⊆growingDensityRootForcedCoordinates a d)
    (b : Fin (n+1)) :
    (growingDensityRootDistinguished d s hs b).isSome ↔ (b,a)≠d := by
  unfold growingDensityRootDistinguished
  split <;> simp [*]

def growingDensityRootSpreadAmplitude (r : Fin (n+1)) (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1)→ℝ) (s : Finset (KernelRetainedSites a n))
    (hs : s⊆growingDensityRootForcedCoordinates a (r,d)) (i : GrowingDensityRootRemaining s) :
    Matrix (GrowingDensityRootRemaining s) (GrowingDensityRootRemaining s) ℂ :=
  let b := growingDensityRootRemainingBlock (r,d) s i
  let A := growingDensityPinnedTableCapacity W r (kernelForcedLabelCount s)
  let β := growingDensityPinnedReferenceBeta W r (decide (a≠d)) A b
  let τ := β*‖z‖^2*μ b/openKernelNeighborMass (alignedVector a μ) b
  growingDensityRootLiftBondMatrix (growingDensityRootRemainingBond (r,d) s hs)
    (openCofactorBondMoment a μ b τ)

theorem growingDensityRootSpreadAmplitude_posSemidef (r : Fin (n+1)) (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1)→ℝ) (hμ : ∀ b, 0<μ b) (s : Finset (KernelRetainedSites a n))
    (hs : s⊆growingDensityRootForcedCoordinates a (r,d)) (i : GrowingDensityRootRemaining s) :
    (growingDensityRootSpreadAmplitude r a d z μ s hs i).PosSemidef := by
  unfold growingDensityRootSpreadAmplitude
  apply growingDensityRootLiftBondMatrix_posSemidef
  apply openCofactorBondMoment_posSemidef a μ hμ
  have hβ (b : Fin (n+1)) : 0≤growingDensityPinnedReferenceBeta W r (decide (a≠d))
      (growingDensityPinnedTableCapacity W r (kernelForcedLabelCount s)) b := by
    unfold growingDensityPinnedReferenceBeta
    split <;> positivity
  exact div_nonneg (mul_nonneg (mul_nonneg (hβ _) (sq_nonneg _)) (hμ _).le)
    (openKernelNeighborMass_aligned_pos a μ hμ _).le

theorem growingDensityRootSpreadAmplitude_submatrix (r : Fin (n+1)) (a d : Fin W) (z : ℂ)
    (μ : Fin (n+1)→ℝ) (s : Finset (KernelRetainedSites a n))
    (hs : s⊆growingDensityRootForcedCoordinates a (r,d)) (i : GrowingDensityRootRemaining s) :
    let b := growingDensityRootRemainingBlock (r,d) s i
    let A := growingDensityPinnedTableCapacity W r (kernelForcedLabelCount s)
    let β := growingDensityPinnedReferenceBeta W r (decide (a≠d)) A b
    (growingDensityRootSpreadAmplitude r a d z μ s hs i).submatrix
      (growingDensityRootRemainingBond (r,d) s hs) (growingDensityRootRemainingBond (r,d) s hs)=
      openCofactorBondMoment a μ b (β*‖z‖^2*μ b/openKernelNeighborMass (alignedVector a μ) b) := by
  ext j k
  simp [growingDensityRootSpreadAmplitude]

private theorem rootLiftBondMoment_eq_add {I : Type*} (e : Fin n↪I) (a : Fin W)
    (μ : Fin (n+1)→ℝ) (b : Fin (n+1)) (τ : ℝ) :
    growingDensityRootLiftBondMatrix e (openCofactorBondMoment a μ b τ)=
      growingDensityRootLiftBondMatrix e (openCofactorBondMoment a μ b 0)+
        Matrix.vecMulVec (growingDensityRootLiftBondVector e
          (fun j ↦ ((openKernelNeighborMass (alignedVector a μ) b*τ:ℝ):ℂ)*openCofactorBondMean a μ b j))
          (growingDensityRootLiftBondVector e (star (openCofactorBondMean a μ b))) := by
  ext j k
  by_cases hj : ∃ u,e u=j
  · obtain ⟨u,rfl⟩ := hj
    by_cases hk : ∃ v,e v=k
    · obtain ⟨v,rfl⟩ := hk
      rw [Matrix.add_apply,Matrix.vecMulVec_apply]
      simp only [growingDensityRootLiftBondMatrix_apply,growingDensityRootLiftBondVector_apply,
        openCofactorBondMoment_eq_centered_add a μ b τ,Matrix.add_apply,Matrix.smul_apply,
        Matrix.vecMulVec_apply,smul_eq_mul,mul_assoc]
    · simp [Matrix.vecMulVec_apply,
        growingDensityRootLiftBondMatrix_zero e _ _ _ (Or.inr hk),growingDensityRootLiftBondVector_zero e _ _ hk]
  · simp [Matrix.vecMulVec_apply,
      growingDensityRootLiftBondMatrix_zero e _ _ _ (Or.inl hj),growingDensityRootLiftBondVector_zero e _ _ hj]

private theorem rootAmplitudeMoment_eq_lift (hW : 0<W) (a : Fin W) (d : Site W (n+1))
    (z : ℂ) (μ : Fin (n+1)→ℝ) (hμ : ∀ b, 0<μ b) (s : Finset (KernelRetainedSites a n))
    (hs : s⊆growingDensityRootForcedCoordinates a d) (i : GrowingDensityRootRemaining s) :
    let t := openCofactorRetainedOutput a d i.val
    let b := growingDensityRootRemainingBlock d s i
    (openCofactorAmplitudeMoment a d z μ i.val).submatrix Subtype.val Subtype.val=
      growingDensityRootLiftBondMatrix (growingDensityRootRemainingBond d s hs)
        (openCofactorBondMoment a μ b (if t.2=a then openCofactorRowTilt a z μ b else 0)) := by
  intro t b
  let E := growingDensityRootRemainingBond d s hs
  ext j k
  change (openCofactorAmplitudeMoment a d z μ i.val) j.val k.val=
    growingDensityRootLiftBondMatrix E
      (openCofactorBondMoment a μ b (if t.2=a then openCofactorRowTilt a z μ b else 0)) j k
  have hMem (u : GrowingDensityRootRemaining s) :
      u.val∈openCofactorAmplitudeColumns a n ↔ ∃ e,E e=u := by
    rw [mem_openCofactorAmplitudeColumns,← mem_growingDensityRootRemainingAmplitude,
      mem_growingDensityRootRemainingAmplitude_iff_bond d s hs]
  have he (e : Fin n) : (E e).val=openCofactorBondColumn a e := rfl
  by_cases hj : ∃ e,E e=j
  · obtain ⟨e,rfl⟩ := hj
    by_cases hk : ∃ f,E f=k
    · obtain ⟨f,rfl⟩ := hk
      have h₁ := (hMem (E e)).mpr ⟨e,rfl⟩
      have h₂ := (hMem (E f)).mpr ⟨f,rfl⟩
      have hm : openCofactorBondColumn a e∈openCofactorAmplitudeColumns a n ∧
          openCofactorBondColumn a f∈openCofactorAmplitudeColumns a n := ⟨h₁,h₂⟩
      rw [growingDensityRootLiftBondMatrix_apply]
      simp only [openCofactorAmplitudeMoment,maskMoment,Matrix.of_apply,he,ite_eq_left hm]
      exact openArbitraryNormalizedMoment_amplitude hW a d t
        (openCofactorRetainedOutput_ne a d i.val) z μ hμ e f
    · have hn : k.val∉openCofactorAmplitudeColumns a n := fun h ↦ hk ((hMem k).mp h)
      rw [growingDensityRootLiftBondMatrix_zero E _ _ _ (Or.inr hk)]
      simp only [openCofactorAmplitudeMoment,maskMoment,Matrix.of_apply,hn,and_false,ite_false]
  · have hn : j.val∉openCofactorAmplitudeColumns a n := fun h ↦ hj ((hMem j).mp h)
    rw [growingDensityRootLiftBondMatrix_zero E _ _ _ (Or.inl hj)]
    simp only [openCofactorAmplitudeMoment,maskMoment,Matrix.of_apply,hn,false_and,ite_false]

/-- After expanding the forced labels, only the amplitude mean needs
spreading. Its coefficient is divided by the entire surviving row count. -/
theorem determinantMoment_growingDensityRootUnforced_spread (hW : 0<W)
    (r : Fin (n+1)) (a d : Fin W) (z : ℂ) (μ : Fin (n+1)→ℝ) (hμ : ∀ b, 0<μ b)
    (s : Finset (KernelRetainedSites a n)) (hs : s⊆growingDensityRootForcedCoordinates a (r,d)) :
    determinantMoment (fun i : GrowingDensityRootRemaining s ↦
      (growingDensityRootUnforcedMoment a (r,d) z μ i.val).submatrix Subtype.val Subtype.val)=
    determinantMoment (fun i : GrowingDensityRootRemaining s ↦
      growingDensityRootSpreadAmplitude r a d z μ s hs i+
        (growingDensityRootUnforcedTransverse a (r,d) i.val).submatrix Subtype.val Subtype.val) := by
  let block := growingDensityRootRemainingBlock (r,d) s
  let D := growingDensityRootDistinguished (r,d) s hs
  let E := growingDensityRootRemainingBond (r,d) s hs
  let S (b : Fin (n+1)) := openKernelNeighborMass (alignedVector a μ) b
  let Q (b : Fin (n+1)) := openCofactorRowTilt a z μ b
  let P (b : Fin (n+1)) := openCofactorBondMean a μ b
  let v (b : Fin (n+1)) := growingDensityRootLiftBondVector E (fun e ↦ ((S b*Q b:ℝ):ℂ)*P b e)
  let w (b : Fin (n+1)) := growingDensityRootLiftBondVector E (star (P b))
  let T (i : GrowingDensityRootRemaining s) : Matrix (GrowingDensityRootRemaining s)
      (GrowingDensityRootRemaining s) ℂ :=
    (growingDensityRootUnforcedTransverse a (r,d) i.val).submatrix Subtype.val Subtype.val
  let C (i : GrowingDensityRootRemaining s) :=
    growingDensityRootLiftBondMatrix E (openCofactorBondMoment a μ (block i) 0)+T i
  have hStart (i : GrowingDensityRootRemaining s) :
      (growingDensityRootUnforcedMoment a (r,d) z μ i.val).submatrix Subtype.val Subtype.val=
        C i+if D (block i)=some i then Matrix.vecMulVec (v (block i)) (w (block i)) else 0 := by
    have hi : D (block i)=some i ↔ (openCofactorRetainedOutput a (r,d) i.val).2=a := by
      change growingDensityRootDistinguished (r,d) s hs (block i)=some i ↔ _
      rw [growingDensityRootDistinguished_iff]
      exact ⟨congrArg Prod.snd,fun h ↦ Prod.ext rfl h⟩
    rw [growingDensityRootUnforcedMoment,Matrix.submatrix_add]
    change (openCofactorAmplitudeMoment a (r,d) z μ i.val).submatrix
      (Subtype.val : GrowingDensityRootRemaining s→KernelRetainedSites a n) Subtype.val+T i=_
    rw [rootAmplitudeMoment_eq_lift hW a _ z μ hμ s hs]
    change growingDensityRootLiftBondMatrix E (openCofactorBondMoment a μ (block i)
      (if (openCofactorRetainedOutput a (r,d) i.val).2=a then Q (block i) else 0))+T i=_
    by_cases hh : D (block i)=some i
    · have ht := hi.mp hh
      simp only [ite_eq_left hh,ite_eq_left ht,rootLiftBondMoment_eq_add E a μ (block i) (Q (block i)),
        C,v,w,P,S]
      abel
    · have ht : (openCofactorRetainedOutput a (r,d) i.val).2≠a := fun h ↦ hh (hi.mpr h)
      simp [hh,ht,C]
  have hC (i j : GrowingDensityRootRemaining s) (h : block i=block j) : C i=C j := by
    have hT : T i=T j := by
      ext u v
      change (Matrix.diagonal (fun t : KernelRetainedSites a n ↦ if t.val.2≠a ∧
        OpenAdjacent (block i) t.val.1 then (1:ℂ) else 0)) u.val v.val=
        (Matrix.diagonal (fun t : KernelRetainedSites a n ↦ if t.val.2≠a ∧
          OpenAdjacent (block j) t.val.1 then (1:ℂ) else 0)) u.val v.val
      rw [h]
    simp only [C,h,hT]
  have hD (b : Fin (n+1)) (i : GrowingDensityRootRemaining s) (hi : D b=some i) : block i=b :=
    congrArg Prod.fst ((growingDensityRootDistinguished_iff (r,d) s hs b i).mp hi)
  simp_rw [hStart]
  rw [determinantMoment_spread_optionalBlockMeans C block D hD hC v w]
  congr 1
  funext i
  let b := block i
  let A := growingDensityPinnedTableCapacity W r (kernelForcedLabelCount s)
  let β := growingDensityPinnedReferenceBeta W r (decide (a≠d)) A b
  let τ := β*‖z‖^2*μ b/S b
  have hCount : (Finset.univ.filter (fun j : GrowingDensityRootRemaining s ↦ block j=b)).card=A b := by
    rw [← Fintype.card_subtype]
    exact card_growingDensityRootRemainingBlock r b a d s hs
  have hβ : β=if (b,a)=(r,d) then 0 else 3*(W:ℝ)/(A b:ℝ) := by
    by_cases hb : b=r <;> by_cases hd : a=d <;>
      simp [β,growingDensityPinnedReferenceBeta,hb,hd]
  change C i+(if (D b).isSome then
      (((Finset.univ.filter (fun j : GrowingDensityRootRemaining s ↦ block j=b)).card:ℂ)⁻¹) •
        Matrix.vecMulVec (v b) (w b) else 0)=
      growingDensityRootLiftBondMatrix E (openCofactorBondMoment a μ b τ)+T i
  rw [hCount]
  by_cases hDrop : (b,a)=(r,d)
  · have h0 : ¬(D b).isSome := fun h ↦
      (growingDensityRootDistinguished_isSome (r,d) s hs b).mp h hDrop
    have hτ : τ=0 := by simp [τ,hβ,hDrop]
    simp [h0,hτ,C,b]
  · have h1 : (D b).isSome := (growingDensityRootDistinguished_isSome (r,d) s hs b).mpr hDrop
    have hτ : τ=((A b:ℝ)⁻¹)*Q b := by
      simp only [τ,hβ,ite_eq_right hDrop,Q,openCofactorRowTilt,S]
      ring
    rw [ite_eq_left h1,rootLiftBondMoment_eq_add,hτ]
    have H (e : GrowingDensityRootRemaining s) :
        growingDensityRootLiftBondVector E
          (fun j ↦ ((S b*((A b:ℝ)⁻¹*Q b):ℝ):ℂ)*P b j) e =
          ((A b:ℂ)⁻¹)*v b e := by
      by_cases hh : ∃ j,E j=e
      · obtain ⟨j,rfl⟩ := hh
        simp only [v,growingDensityRootLiftBondVector_apply,Complex.ofReal_mul,Complex.ofReal_inv,
          Complex.ofReal_natCast]
        ring
      · simp [v,growingDensityRootLiftBondVector_zero E _ e hh]
    ext e f
    simp only [C,b,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul,H,w,P,S]
    ring

end NHBandPoisson
