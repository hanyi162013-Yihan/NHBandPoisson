module

public import NHBandPoisson.OpenCofactorAmplitudeAllocation
public import NHBandPoisson.PositiveMaskedMoment

/-! The cofactor moment separates into its path-edge columns and
a transverse minor independent of all block masses. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ}

def openCofactorRetainedOutput (a : Fin W) (d : Site W (n+1)) (r : KernelRetainedSites a n) :
    Site W (n+1) := Equiv.swap (Fin.last n,a) d r.val

theorem openCofactorRetainedOutput_ne (a : Fin W) (d : Site W (n+1))
    (r : KernelRetainedSites a n) : openCofactorRetainedOutput a d r≠d := by
  intro h
  apply r.property
  apply (Equiv.swap ((Fin.last n,a) : Site W (n+1)) d).injective
  simpa [openCofactorRetainedOutput] using h

def openCofactorBondColumn (a : Fin W) (e : Fin n) : KernelRetainedSites a n :=
  ⟨(e.castSucc,a),fun h ↦ pathBond_castSucc_ne_last e (congrArg Prod.fst h)⟩

def openCofactorBondColumnEmbedding (a : Fin W) : Fin n ↪ KernelRetainedSites a n :=
  ⟨openCofactorBondColumn a,fun _ _ h ↦ Fin.ext (congrArg (fun r : KernelRetainedSites a n ↦ r.val.1.val) h)⟩

def openCofactorAmplitudeColumns (a : Fin W) (n : ℕ) : Finset (KernelRetainedSites a n) :=
  Finset.univ.map (openCofactorBondColumnEmbedding a)

theorem mem_openCofactorAmplitudeColumns (a : Fin W) (c : KernelRetainedSites a n) :
    c∈openCofactorAmplitudeColumns a n ↔ c.val.2=a := by
  change c∈Finset.univ.map (openCofactorBondColumnEmbedding a) ↔ _
  constructor
  · intro h
    obtain ⟨e,_,he⟩ := Finset.mem_map.mp h
    exact congrArg (fun j : KernelRetainedSites a n ↦ j.val.2) he.symm
  · intro hc
    let e : Fin n := ⟨c.val.1.val,pathBond_val_lt_of_ne_last c.val.1 (fun hb ↦ c.property (Prod.ext hb hc))⟩
    exact Finset.mem_map.mpr ⟨e,Finset.mem_univ _,Subtype.ext (Prod.ext (Fin.ext rfl) hc.symm)⟩

noncomputable def openCofactorBondColumnEquiv (a : Fin W) :
    Fin n ≃ {c : KernelRetainedSites a n // c∈openCofactorAmplitudeColumns a n} :=
  Equiv.ofBijective (fun e ↦ ⟨openCofactorBondColumn a e,Finset.mem_map.mpr ⟨e,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h ↦ (openCofactorBondColumnEmbedding a).injective (congrArg Subtype.val h),fun c ↦ by
      obtain ⟨e,_,he⟩ := Finset.mem_map.mp c.property
      exact ⟨e,Subtype.ext he⟩⟩

noncomputable def openCofactorAmplitudeMoment (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (r : KernelRetainedSites a n) :
    Matrix (KernelRetainedSites a n) (KernelRetainedSites a n) ℂ :=
  maskMoment (openCofactorAmplitudeColumns a n) (openArbitraryRetainedMoments a d z μ r)

noncomputable def openCofactorTransverseMoment (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (r : KernelRetainedSites a n) : Matrix (KernelRetainedSites a n) (KernelRetainedSites a n) ℂ :=
  Matrix.diagonal fun j ↦ if j.val.2≠a then
    (if OpenAdjacent (openCofactorRetainedOutput a d r).1 j.val.1 then 1 else 0) +
    (if openCofactorRetainedOutput a d r=j.val then ((3*W*‖z‖^2:ℝ):ℂ) else 0) else 0

theorem openCofactorAmplitudeMoment_posSemidef (hW : 0<W) (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0<μ b) (r : KernelRetainedSites a n) :
    (openCofactorAmplitudeMoment a d z μ r).PosSemidef := by
  unfold openCofactorAmplitudeMoment openCofactorAmplitudeColumns
  apply posSemidef_maskMoment_of_submatrix
  let t := openCofactorRetainedOutput a d r
  have h : (openArbitraryRetainedMoments a d z μ r).submatrix (openCofactorBondColumnEmbedding a)
      (openCofactorBondColumnEmbedding a)=
      openCofactorBondMoment a μ t.1 (if t.2=a then openCofactorRowTilt a z μ t.1 else 0) := by
    ext e f
    exact openArbitraryNormalizedMoment_amplitude hW a d t (openCofactorRetainedOutput_ne a d r) z μ hμ e f
  rw [h]
  apply openCofactorBondMoment_posSemidef a μ hμ
  have hS := openKernelNeighborMass_aligned_pos a μ hμ t.1
  split
  · unfold openCofactorRowTilt
    exact mul_nonneg (by positivity) (div_nonneg (hμ _).le hS.le)
  · exact le_rfl

theorem openCofactorTransverseMoment_posSemidef (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (r : KernelRetainedSites a n) : (openCofactorTransverseMoment a d z r).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro j
  simp only [Pi.zero_apply]
  split
  · apply add_nonneg
    · split <;> simp
    · split
      · exact Complex.zero_le_real.mpr (by positivity)
      · exact le_rfl
  · exact le_rfl

theorem openArbitraryRetainedMoments_eq_split (hW : 0<W) (a : Fin W) (d : Site W (n+1))
    (z : ℂ) (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0<μ b) (r : KernelRetainedSites a n) :
    openArbitraryRetainedMoments a d z μ r=openCofactorAmplitudeMoment a d z μ r+
      openCofactorTransverseMoment a d z r := by
  let M := openArbitraryRetainedMoments a d z μ r
  let t := openCofactorRetainedOutput a d r
  have ht := openCofactorRetainedOutput_ne a d r
  have hS := openKernelNeighborMass_aligned_pos a μ hμ t.1
  have hHerm (j k : KernelRetainedSites a n) : conj (M k j)=M j k := by
    change conj (openArbitraryNormalizedMoment a d z μ t k.val j.val)=
      openArbitraryNormalizedMoment a d z μ t j.val k.val
    rw [← integral_openArbitraryNormalizedAffineRow,← integral_openArbitraryNormalizedAffineRow,
      ← integral_conj]
    simp_rw [map_mul,starRingEnd_self_apply, mul_comm (a := conj _)]
  have hCross (j k : KernelRetainedSites a n) (hj : j.val.2=a) (hk : k.val.2≠a) : M j k=0 := by
    let e : Fin n := ⟨j.val.1.val,pathBond_val_lt_of_ne_last j.val.1 (fun h ↦ j.property (Prod.ext h hj))⟩
    have hEq : j.val=(e.castSucc,a) := Prod.ext (Fin.ext rfl) hj
    change openArbitraryNormalizedMoment a d z μ t j.val k.val=0
    rw [hEq]
    exact openArbitraryNormalizedMoment_cross a d z μ t _ _ ht
      (fun x s h ↦ openPathColumnSource_bond_source a μ t e h) hk hS
  change M=_
  ext j k
  by_cases hj : j.val.2=a <;> by_cases hk : k.val.2=a
  · simp [openCofactorAmplitudeMoment,maskMoment,mem_openCofactorAmplitudeColumns,hj,hk,
      openCofactorTransverseMoment,M,Matrix.diagonal_apply]
  · rw [hCross j k hj hk]
    simp [openCofactorAmplitudeMoment,maskMoment,mem_openCofactorAmplitudeColumns,hj,hk,
      openCofactorTransverseMoment,show j≠k from fun h ↦ hk (h ▸ hj)]
  · have hZ : M j k=0 := by
      have hh := hHerm j k
      rw [hCross k j hk hj,map_zero] at hh
      exact hh.symm
    rw [hZ]
    simp [openCofactorAmplitudeMoment,maskMoment,mem_openCofactorAmplitudeColumns,hj,hk,
      openCofactorTransverseMoment,show j≠k from fun h ↦ hj (h.symm ▸ hk)]
  · change openArbitraryNormalizedMoment a d z μ t j.val k.val=_
    rw [openArbitraryNormalizedMoment_transverse hW a d z μ t j.val k.val ht hj hk hS]
    have hN : j.val=k.val ↔ j=k := Subtype.val_injective.eq_iff
    by_cases h : j=k
    · subst k
      simp [openCofactorAmplitudeMoment,maskMoment,mem_openCofactorAmplitudeColumns,hj,
        openCofactorTransverseMoment,t]
    · simp [openCofactorAmplitudeMoment,maskMoment,mem_openCofactorAmplitudeColumns,hj,hk,
        openCofactorTransverseMoment,h,hN]

end NHBandPoisson
