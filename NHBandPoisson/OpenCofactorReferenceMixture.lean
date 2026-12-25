module

public import NHBandPoisson.OpenCofactorColumnSplit
public import NHBandPoisson.ReferencePositiveChoice

/-! Every normalized cofactor is a sum over amplitude row choices and
orientations. Its transverse coefficients are independent of the masses. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ} {a : Fin W}

def openCofactorDistinguished (d : Site W (n+1)) (rows : Finset (KernelRetainedSites a n))
    (b : Fin (n+1)) : Option ({i // i∈rows}) :=
  let p := Equiv.swap ((Fin.last n,a) : Site W (n+1)) d (b,a)
  if h : p ≠ (Fin.last n,a) then
    let r : KernelRetainedSites a n := ⟨p,h⟩
    if hr : r ∈ rows then some ⟨r,hr⟩ else none
  else none

theorem openCofactorDistinguished_eq_some_iff (d : Site W (n+1)) (rows : Finset (KernelRetainedSites a n))
    (b : Fin (n+1)) (r : {i // i∈rows}) :
    openCofactorDistinguished d rows b = some r ↔ openCofactorRetainedOutput a d r.val = (b,a) := by
  let τ : Equiv.Perm (Site W (n+1)) := Equiv.swap (Fin.last n,a) d
  have hswap : ∀ p, τ (τ p) = p := Equiv.swap_apply_self _ _
  constructor
  · intro h
    unfold openCofactorDistinguished at h
    change (if hp : τ (b,a) ≠ (Fin.last n,a) then
      if hs : (⟨τ (b,a),hp⟩ : KernelRetainedSites a n) ∈ rows then some ⟨⟨τ (b,a),hp⟩,hs⟩ else none
      else none) = some r at h
    split at h
    · split at h
      · have he := congrArg (fun x : {i // i∈rows} ↦ x.val.val) (Option.some.inj h)
        change τ (b,a) = r.val.val at he
        change τ r.val.val = (b,a)
        rw [← he,hswap]
      · simp at h
    · simp at h
  · intro h
    change τ r.val.val = (b,a) at h
    have he : τ (b,a) = r.val.val := by rw [← h,hswap]
    unfold openCofactorDistinguished
    change (if hp : τ (b,a) ≠ (Fin.last n,a) then
      if hs : (⟨τ (b,a),hp⟩ : KernelRetainedSites a n) ∈ rows then some ⟨⟨τ (b,a),hp⟩,hs⟩ else none
      else none) = some r
    have hp : τ (b,a) ≠ (Fin.last n,a) := he ▸ r.val.property
    rw [dite_eq_left hp]
    have hv : (⟨τ (b,a),hp⟩ : KernelRetainedSites a n) = r.val := Subtype.ext he
    have hs : (⟨τ (b,a),hp⟩ : KernelRetainedSites a n) ∈ rows := hv ▸ r.property
    rw [dite_eq_left hs]
    exact congrArg some (Subtype.ext hv)

abbrev OpenCofactorSelectedRows (rows : Finset (KernelRetainedSites a n)) := {i // i∈rows}

def openCofactorSelectedBlock (a : Fin W) (d : Site W (n+1))
    (rows : Finset (KernelRetainedSites a n)) (i : OpenCofactorSelectedRows rows) : Fin (n+1) :=
  (openCofactorRetainedOutput a d i.val).1

noncomputable def openCofactorTransverseCoefficient (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (rows : Finset (KernelRetainedSites a n)) (h : rows.card=(openCofactorAmplitudeColumns a n).card) : ℝ :=
  let g := assignmentComplEquiv rows (openCofactorAmplitudeColumns a n) h
  (determinantMoment (fun i : {r // r∉rows} ↦ (openCofactorTransverseMoment a d z i.val).submatrix
    (fun j ↦ (g j).val) (fun j ↦ (g j).val))).re

theorem openCofactorTransverseCoefficient_nonneg (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (rows : Finset (KernelRetainedSites a n)) (h : rows.card=(openCofactorAmplitudeColumns a n).card) :
    0≤openCofactorTransverseCoefficient a d z rows h :=
  determinantMoment_nonneg _ (fun i ↦ (openCofactorTransverseMoment_posSemidef a d z i.val).submatrix _)

noncomputable def openCofactorOrientationCoefficient (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (rows : Finset (KernelRetainedSites a n)) (h : rows.card=(openCofactorAmplitudeColumns a n).card)
    (κ : OpenPathEdgeAssignment n) : ℝ :=
  openCofactorTransverseCoefficient a d z rows h *
    openCofactorAllocationMultiplicity (openCofactorSelectedBlock a d rows) κ

theorem openCofactorOrientationCoefficient_nonneg (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (rows : Finset (KernelRetainedSites a n)) (h : rows.card=(openCofactorAmplitudeColumns a n).card)
    (κ : OpenPathEdgeAssignment n) : 0≤openCofactorOrientationCoefficient a d z rows h κ :=
  mul_nonneg (openCofactorTransverseCoefficient_nonneg a d z rows h)
    (openCofactorAllocationMultiplicity_nonneg (openCofactorSelectedBlock a d rows) κ)

noncomputable def openCofactorReferenceBeta (a : Fin W) (d : Site W (n+1))
    (rows : Finset (KernelRetainedSites a n)) (b : Fin (n+1)) : ℝ :=
  openCofactorAllocationBeta W (openCofactorSelectedBlock a d rows) (openCofactorDistinguished d rows) b

theorem openCofactorReferenceBeta_nonneg (a : Fin W) (d : Site W (n+1))
    (rows : Finset (KernelRetainedSites a n)) (b : Fin (n+1)) :
    0≤openCofactorReferenceBeta a d rows b :=
  openCofactorAllocationBeta_nonneg W _ _ b

noncomputable def openCofactorBareReferenceTerm (a : Fin W) (d : Site W (n+1)) (z : ℂ)
    (rows : Finset (KernelRetainedSites a n)) (κ : OpenPathEdgeAssignment n) (y : Fin n → ℝ) : ℝ :=
  ∏ b, maskedReferenceLocalMinor (openPathSlots b) (openPathIncidentLog Fin.succ y b)
    (openPathIncidentLog Fin.castSucc y b) (openCofactorReferenceBeta a d rows b) (‖z‖^2)
      (kernelOrientationSlots κ b)

set_option maxHeartbeats 1500000 in
theorem determinantMoment_openArbitraryRetained_eq_reference (hW : 0<W) (a : Fin W)
    (d : Site W (n+1)) (z : ℂ) (μ : Fin (n+1) → ℝ) (hμ : ∀ b, 0<μ b) :
    let y := pathLogMassIncrements μ
    (determinantMoment (openArbitraryRetainedMoments a d z μ)).re=kernelPathBondMassProduct μ *
      ∑ rows : Finset (KernelRetainedSites a n),
        if h : rows.card=(openCofactorAmplitudeColumns a n).card then
          ∑ κ, openCofactorOrientationCoefficient a d z rows h κ *
            openCofactorBareReferenceTerm a d z rows κ y
        else 0 := by
  let A := openCofactorAmplitudeMoment a d z μ
  let B := openCofactorTransverseMoment a d z
  let cols := openCofactorAmplitudeColumns a n
  let M := openArbitraryRetainedMoments a d z μ
  let Q := openCofactorBareReferenceTerm a d z
  intro y
  have hA (i j k : KernelRetainedSites a n) (h : j∉cols ∨ k∉cols) : A i j k=0 := by
    change maskMoment cols (M i) j k=0
    rcases h with h | h <;> simp [maskMoment,h]
  have hB (i j k : KernelRetainedSites a n) (h : j∈cols ∨ k∈cols) : B i j k=0 := by
    by_cases hEq : j=k
    · subst k
      have hj := (mem_openCofactorAmplitudeColumns a j).mp (h.elim id id)
      simp [B,openCofactorTransverseMoment,hj]
    · simp [B,openCofactorTransverseMoment,Matrix.diagonal_apply,hEq]
  have hAp (i : KernelRetainedSites a n) : (A i).PosSemidef :=
    openCofactorAmplitudeMoment_posSemidef hW a d z μ hμ i
  have hBp (i : KernelRetainedSites a n) : (B i).PosSemidef :=
    openCofactorTransverseMoment_posSemidef a d z i
  change (determinantMoment M).re=_
  rw [show M=(fun i ↦ A i+B i) from funext (openArbitraryRetainedMoments_eq_split hW a d z μ hμ),
    determinantMoment_split_columns A B cols hA hB hAp hBp,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro rows _
  by_cases hc : rows.card=cols.card
  · rw [dite_eq_left hc,dite_eq_left hc]
    let I := OpenCofactorSelectedRows rows
    let f := assignmentEquiv rows cols hc
    let g := assignmentComplEquiv rows cols hc
    let e := f.trans (openCofactorBondColumnEquiv a).symm
    let block := openCofactorSelectedBlock a d rows
    let D := openCofactorDistinguished d rows
    let U (i : I) := (A i.val).submatrix (fun j ↦ (f j).val) (fun j ↦ (f j).val)
    let V (i : {r // r∉rows}) := (B i.val).submatrix (fun j ↦ (g j).val) (fun j ↦ (g j).val)
    have hD (b : Fin (n+1)) (i : I) (hi : D b=some i) : block i=b :=
      congrArg Prod.fst ((openCofactorDistinguished_eq_some_iff d rows b i).mp hi)
    have hU : U=(fun i ↦ (openCofactorBondMoment a μ (block i)
        (if D (block i)=some i then openCofactorRowTilt a z μ (block i) else 0)).submatrix e e) := by
      funext i
      ext j k
      let t := openCofactorRetainedOutput a d i.val
      have hLoc : D (block i)=some i ↔ t.2=a := by
        rw [openCofactorDistinguished_eq_some_iff]
        exact ⟨fun h ↦ congrArg Prod.snd h,fun h ↦ Prod.ext rfl h⟩
      have hj (j : I) : (f j).val=openCofactorBondColumn a (e j) :=
        (congrArg Subtype.val ((openCofactorBondColumnEquiv a).apply_symm_apply (f j))).symm
      have hp : (f j).val∈cols ∧ (f k).val∈cols := ⟨(f j).property,(f k).property⟩
      change (if (f j).val∈cols ∧ (f k).val∈cols then M i.val (f j).val (f k).val else 0)=_
      rw [ite_eq_left hp,hj j,hj k]
      change openArbitraryNormalizedMoment a d z μ t (e j |>.castSucc,a) (e k |>.castSucc,a)=_
      rw [openArbitraryNormalizedMoment_amplitude hW a d t (openCofactorRetainedOutput_ne a d i.val)
        z μ hμ (e j) (e k)]
      simp only [Matrix.submatrix_apply,hLoc]
      rfl
    have hMom := determinantMoment_openCofactorAmplitudeAllocation a z μ hμ block e D hD
    change (determinantMoment U*determinantMoment V).re=_
    rw [Complex.mul_re,determinantMoment_im_eq_zero V (fun i ↦ (hBp i.val).submatrix _),mul_zero,sub_zero,hU,hMom]
    change (kernelPathBondMassProduct μ *
      (∑ κ, openCofactorAllocationMultiplicity block κ * Q rows κ y)) *
      openCofactorTransverseCoefficient a d z rows hc=_
    rw [mul_assoc,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro κ _
    unfold openCofactorOrientationCoefficient
    change openCofactorAllocationMultiplicity block κ*Q rows κ y*_=_ 
    ring
  · rw [dite_eq_right hc,dite_eq_right hc,Complex.zero_re,mul_zero]

end NHBandPoisson
