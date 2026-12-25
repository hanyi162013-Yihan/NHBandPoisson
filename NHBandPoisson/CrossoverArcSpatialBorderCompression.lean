module

public import NHBandPoisson.CrossoverRankOneSpatialCofactorMoment
public import NHBandPoisson.SchurFlagPolarColumns
public import NHBandPoisson.GinibreBorderedDeterminantBound

/-! The spatially weighted output column is absorbed into its own
unitary frame, which leaves a mixed input-output compression. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate

namespace NHBandPoisson

variable {m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
local notation "U" => ComplexUnitary R

theorem exists_crossoverArcOutputFrame (v : R→ℂ) (hv : v≠0) :
    let c := Real.sqrt (∑ i : R,‖v i‖^2)
    ∃ u : U, v=(c:ℂ) • u.val.col (Sum.inl 0) := by
  intro c
  obtain ⟨i,hi⟩ : ∃ i : R,v i≠0 := by
    by_contra! h
    exact hv (funext h)
  have hS : 0<∑ i : R,‖v i‖^2 :=
    (sq_pos_of_pos ((norm_pos_iff).mpr hi)).trans_le
      (Finset.single_le_sum (f:=fun i : R ↦ ‖v i‖^2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i))
  have hc : 0<c := Real.sqrt_pos.mpr hS
  let Z : Matrix R (Fin 1) ℂ := Matrix.of (fun i _ ↦ (c:ℂ)⁻¹*v i)
  have hGram : Zᴴ*Z=1 := by
    have hC : ((c:ℂ)^2)=(∑ i : R,((‖v i‖^2:ℝ):ℂ)) := by
      rw [← Complex.ofReal_pow,← Complex.ofReal_sum,show c^2=∑ i,‖v i‖^2 from Real.sq_sqrt hS.le]
    have hn : (c:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hc.ne'
    ext i j
    rw [show i=0 from Subsingleton.elim _ _,show j=0 from Subsingleton.elim _ _]
    simp only [Z,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Matrix.one_apply_eq,
      Complex.star_def,map_mul,map_inv₀,Complex.conj_ofReal]
    have hRow (i : R) : (c:ℂ)⁻¹*conj (v i)*((c:ℂ)⁻¹*v i)=
        ((c:ℂ)^2)⁻¹*((‖v i‖^2:ℝ):ℂ) := by
      rw [Complex.ofReal_pow,← Complex.mul_conj',← inv_pow]
      ring
    simp only [hRow,← Finset.mul_sum,← hC,inv_mul_cancel₀ (pow_ne_zero _ hn)]
  obtain ⟨u,hu⟩ := exists_schurFlagUnitaryColumns_eq Z hGram
  refine ⟨u,?_⟩
  funext i
  have hCol : u.val i (Sum.inl 0)=(c:ℂ)⁻¹*v i :=
    congrFun (congrFun hu i) 0
  change v i=(c:ℂ)*u.val i (Sum.inl 0)
  rw [hCol,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne'),one_mul]

theorem norm_sq_crossoverArcBorder_eq_mixedCompression
    (A : Matrix R R ℂ) (u v : U) (c : ℂ) :
    ‖((A*u.val).updateCol (Sum.inl 0) (c • v.val.col (Sum.inl 0))).det‖^2=
      ‖c‖^2*‖((schurFlagComplementColumns v)ᴴ*A*schurFlagComplementColumns u).det‖^2 := by
  let j : R := Sum.inl 0
  let B := (A*u.val).updateCol j (c • v.val.col j)
  let H := v.valᴴ*A*u.val
  have hCol : v.valᴴ *ᵥ (c • v.val.col j)=Pi.single j c := by
    rw [Matrix.mulVec_smul,← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,
      complexUnitary_conjTranspose_mul,Matrix.one_mulVec]
    ext i
    by_cases hi : i=j <;> simp [hi]
  have hB : v.valᴴ*B=H.updateCol j (Pi.single j c) := by
    change v.valᴴ*(A*u.val).updateCol j (c • v.val.col j)=_
    rw [Matrix.mul_updateCol,hCol,← Matrix.mul_assoc]
  have hBlock : H.updateCol j (Pi.single j c)=
      Matrix.fromBlocks (c • (1 : Matrix (Fin 1) (Fin 1) ℂ)) H.toBlocks₁₂ 0 H.toBlocks₂₂ := by
    ext i t
    rcases t with a|t
    · have ha : a=0 := Subsingleton.elim _ _
      subst a
      rcases i with b|i
      · have hb : b=0 := Subsingleton.elim _ _
        subst b
        simp [j]
      · simp [j]
    · rcases i with a|i
      · simp [j,Matrix.toBlocks₁₂]
      · simp [j,Matrix.toBlocks₂₂]
  have hNorm : ‖v.valᴴ.det‖=1 := by
    rw [Matrix.det_conjTranspose,Complex.star_def,Complex.norm_conj]
    exact norm_det_complexUnitary_eq_one v
  have hC : (c • (1:Matrix (Fin 1) (Fin 1) ℂ)).det=c := by
    rw [Matrix.det_fin_one]
    simp
  have hH : H.toBlocks₂₂=(schurFlagComplementColumns v)ᴴ*A*schurFlagComplementColumns u := rfl
  have h : ‖B.det‖=‖c‖*‖H.toBlocks₂₂.det‖ := by
    rw [← one_mul ‖B.det‖,← hNorm,← norm_mul,← Matrix.det_mul,hB,hBlock,
      Matrix.det_fromBlocks_zero₂₁,hC,norm_mul]
  change ‖B.det‖^2=_
  rw [h,mul_pow,hH]

end NHBandPoisson
