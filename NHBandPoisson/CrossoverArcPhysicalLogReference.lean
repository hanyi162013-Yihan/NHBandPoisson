module

public import NHBandPoisson.CrossoverArcLogAngleFields
public import NHBandPoisson.CrossoverArcCouplingProduct

/-! The physical mass normalization cancels before taking the
reference log-path limit, without any floor on the mass. -/

@[expose] public noncomputable section

open scoped ComplexConjugate

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)

set_option maxHeartbeats 3500000 in
theorem det_crossoverArcIdealForwardPhysicalBorder_eq_logPaths {l : ℕ}
    (b y : Fin (l+1)→ℝ) (d : ℝ) (t : ℂ) (x : P×P)
    (hLog : ∀ i, x.1 (quadraticRingSiteTime i)=cyclicPrefixValues b i)
    (hAngle : ∀ i, x.2 (quadraticRingSiteTime i)=cyclicPrefixValues y i) :
    let g (i : Fin (l+1)) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
    let δ := 1/((l+1:ℕ):ℂ)
    let r := -t/δ
    let s := -((3/2:ℂ)*conj t)/δ
    (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
      (crossoverArcIdealForwardPhysicalBorder b y g t).det/(3/2:ℂ)=
      crossoverArcSampledPathBorder r s d (crossoverArcLogAngleFields x) l := by
  intro g δ r s
  let Z := (∑ j,Real.exp (cyclicPrefixValues b j))/((l+1:ℕ):ℝ)
  let c := (Z:ℂ)⁻¹
  let f := crossoverArcLogAngleFields x
  have hSum : 0<∑ j,Real.exp (cyclicPrefixValues b j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hZ : (Z:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (div_pos hSum (by positivity)).ne'
  have hδ : δ≠0 := one_div_ne_zero (by exact_mod_cast (Nat.succ_ne_zero l))
  have hCouple : r*s≠0 ∨ (r=0 ∧ s=0) := by
    by_cases ht : t=0
    · exact Or.inr (by simp [r,s,ht])
    · have ht' : conj t≠0 := (map_ne_zero (starRingEnd ℂ)).mpr ht
      exact Or.inl (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr ht) hδ)
        (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) ht')) hδ))
  have hFields (i : Fin (l+1)) :
      ((c • f.1) (quadraticRingSiteTime i),(c⁻¹ • f.2) (quadraticRingSiteTime i))=
      ((crossoverRankOnePhysicalMass b i:ℂ)*conj (crossoverRankOneAngularScalar y i),
        crossoverRankOneAngularScalar y i/(crossoverRankOnePhysicalMass b i:ℂ)) := by
    let u := quadraticRingSiteTime i
    have hF : (crossoverRankOnePhysicalMass b i:ℂ)=Complex.exp (x.1 u:ℂ)/(Z:ℂ) := by
      unfold crossoverRankOnePhysicalMass
      rw [Complex.ofReal_div,Complex.ofReal_exp,hLog i]
    have hU : crossoverRankOneAngularScalar y i=Complex.exp ((x.2 u:ℂ)*Complex.I) := by
      rw [hAngle i,crossoverRankOneAngularScalar_eq_exp]
    have h := crossoverArcLogAngleFields_apply x u
    simp only [ContinuousMap.smul_apply,smul_eq_mul]
    rw [show f.1 u=_ from congrArg Prod.fst h,show f.2 u=_ from congrArg Prod.snd h,hF,hU]
    apply Prod.ext
    · dsimp only [c]
      rw [div_eq_mul_inv]
      ring
    · dsimp only [c]
      rw [inv_inv]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
  have h := det_crossoverArcIdealForwardPhysicalBorder_eq_sampledFields b y d t
    (c • f.1,c⁻¹ • f.2) hFields
  change _=crossoverArcSampledPathBorder r s d f l
  exact h.trans (crossoverArcSampledPathBorder_inverseFieldGauge r s c hCouple
    (inv_ne_zero hZ) d f l)

theorem det_crossoverArcIdealForwardPhysicalBorder_eq_logReference {l : ℕ}
    (q W : ℝ) (b : RingIncrements (l+1)) (z : Fin (l+1)→ℝ) (m : ℤ)
    (d : ℝ) (t : ℂ) :
    let y (i : Fin (l+1)) := crossoverRankOneScalarReference q W z i+crossoverRankOneWindingMean (l+1) m
    let x := (ringIncrementPathReadout (l+1) 1 b,crossoverRankOneScalarReferencePath q W z+crossoverWindingPath m)
    let g (i : Fin (l+1)) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
    let δ := 1/((l+1:ℕ):ℂ)
    let r := -t/δ
    let s := -((3/2:ℂ)*conj t)/δ
    (crossoverRankOnePhysicalReciprocalJacobian b.val:ℂ)*
      (crossoverArcIdealForwardPhysicalBorder b.val y g t).det/(3/2:ℂ)=
      crossoverArcSampledPathBorder r s d (crossoverArcLogAngleFields x) l :=
  det_crossoverArcIdealForwardPhysicalBorder_eq_logPaths _ _ d t _
    (fun i ↦ by rw [ringIncrementPathReadout_at_site,one_mul,cyclicPrefixValues_eq_sum_prefixBonds])
    (crossoverRankOneScalarReferencePath_at_site q W z m)

end NHBandPoisson
