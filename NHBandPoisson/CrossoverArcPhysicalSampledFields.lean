module

public import NHBandPoisson.CrossoverArcIdealPhysicalEuler
public import NHBandPoisson.CrossoverArcMassAngleFields
public import NHBandPoisson.CrossoverRankOneSpatialOverlapLimit

/-! The ideal forward physical border has precisely the sampled mass
and winding fields on the retained chart. -/

@[expose] public noncomputable section

open Matrix Set
open scoped ComplexConjugate

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "PC" => C(unitInterval,ℂ)

theorem crossoverArcMassAngleFields_apply_of_le (a : ℝ) (ha : 0<a) (x : P×P)
    (u : unitInterval) (h : a≤x.1 u) :
    ((crossoverArcMassAngleFields a ha x).1 u,(crossoverArcMassAngleFields a ha x).2 u)=
      ((x.1 u:ℂ)*conj (Complex.exp ((x.2 u:ℂ)*Complex.I)),
        Complex.exp ((x.2 u:ℂ)*Complex.I)/(x.1 u:ℂ)) := by
  rw [crossoverArcMassAngleFields_apply,max_eq_right h]
  apply Prod.ext
  · simp only [Complex.exp_sub,← Complex.ofReal_exp,Real.exp_log (ha.trans_le h)]
    rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,
      Complex.exp_neg,div_eq_mul_inv]
  · simp only [neg_sub,Complex.exp_sub,← Complex.ofReal_exp,Real.exp_log (ha.trans_le h)]

private theorem crossoverArcEulerTransfer_congr_range (r s δ : ℂ) (p q p' q' : ℕ→ℂ)
    (n : ℕ) (hp : ∀ j<n,p j=p' j) (hq : ∀ j<n,q j=q' j) :
    crossoverArcEulerTransfer r s δ p q n=crossoverArcEulerTransfer r s δ p' q' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [crossoverArcEulerTransfer,crossoverArcEulerTransfer,hp n (Nat.lt_succ_self _),
      hq n (Nat.lt_succ_self _),ih (fun j hj ↦ hp j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hq j (Nat.lt_succ_of_lt hj))]

theorem crossoverArcEulerReadout_congr_range (r s δ : ℂ) (p q p' q' : ℕ→ℂ)
    (n : ℕ) (hp : ∀ j<n,p j=p' j) (hq : ∀ j<n,q j=q' j) :
    crossoverArcEulerReadout r s δ p q n=crossoverArcEulerReadout r s δ p' q' n := by
  unfold crossoverArcEulerReadout
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [hp j h,hq j h,crossoverArcEulerTransfer_congr_range r s δ p q p' q' j
    (fun i hi ↦ hp i (hi.trans h)) (fun i hi ↦ hq i (hi.trans h))]

theorem crossoverArcIntervalMark_conj_mul (d t : ℝ) :
    conj (crossoverArcIntervalMark d t)*crossoverArcIntervalMark d t=
      crossoverArcIntervalMark d t := by
  by_cases h : t∈Icc (0:ℝ) d <;> simp [crossoverArcIntervalMark,h]

set_option maxHeartbeats 2500000 in
theorem det_crossoverArcIdealForwardPhysicalBorder_eq_sampledFields {l : ℕ}
    (b y : Fin (l+1)→ℝ) (d : ℝ) (t : ℂ) (f : PC×PC)
    (hFields : ∀ i, (f.1 (quadraticRingSiteTime i),f.2 (quadraticRingSiteTime i))=
      ((crossoverRankOnePhysicalMass b i:ℂ)*conj (crossoverRankOneAngularScalar y i),
        crossoverRankOneAngularScalar y i/(crossoverRankOnePhysicalMass b i:ℂ))) :
    let g (i : Fin (l+1)) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
    let δ := 1/((l+1:ℕ):ℂ)
    let r := -t/δ
    let s := -((3/2:ℂ)*conj t)/δ
    (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
      (crossoverArcIdealForwardPhysicalBorder b y g t).det/(3/2:ℂ)=
      crossoverArcSampledPathBorder r s d f l := by
  intro g δ r s
  let F := crossoverRankOnePhysicalMass b
  let U := crossoverRankOneAngularScalar y
  let i (j : ℕ) := Fin.ofNat (l+1) j
  let p (j : ℕ) := conj (g (i j))*g (i j)*((F (i j):ℂ)*conj (U (i j)))
  let q (j : ℕ) := U (i j)/(F (i j):ℂ)
  let A (j : ℕ) := crossoverArcSampledPathFields d f (crossoverArcMeshTime l j)
  have hδ : ((1/(l+1):ℝ):ℂ)=δ := by
    dsimp only [δ]
    push_cast
    rfl
  have hField (j : ℕ) (hj : j<l+1) :
      A j=(g (i j)*((F (i j):ℂ)*conj (U (i j))),U (i j)/(F (i j):ℂ)) := by
    have hTime : (quadraticRingSiteTime (i j):ℝ)=crossoverArcMeshTime l j := by
      change (((j%(l+1):ℕ):ℝ)/((l+1:ℕ):ℝ))=(j:ℝ)/(l+1)
      rw [Nat.mod_eq_of_lt hj,Nat.cast_succ]
    have hSite : projIcc 0 1 zero_le_one (crossoverArcMeshTime l j)=quadraticRingSiteTime (i j) := by
      have h := crossoverArcMeshTime_mem l hj.le
      rw [projIcc_of_mem zero_le_one h]
      exact Subtype.ext hTime.symm
    unfold A crossoverArcSampledPathFields
    rw [hSite,← hTime]
    exact congrArg (fun v : ℂ × ℂ ↦ (g (i j)*v.1,v.2)) (hFields (i j))
  have hP (j : ℕ) (hj : j<l+1) : p j=(A j).1 := by
    dsimp only [p,g]
    rw [crossoverArcIntervalMark_conj_mul,hField j hj]
  have hQ (j : ℕ) (hj : j<l+1) : q j=(A j).2 := by
    rw [hField j hj]
  have hE : (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
      (crossoverArcIdealForwardPhysicalBorder b y g t).det/(3/2:ℂ)=
      (crossoverArcEulerReadout r s δ p q (l+1)).det :=
    det_crossoverArcIdealForwardPhysicalBorder_eq_euler b y g t
  change _=(crossoverArcEulerCausalBorder r s ((1/(l+1):ℝ):ℂ)
    (fun j ↦ (A j).1) (fun j ↦ (A j).2) (l+1)).det
  rw [hE,hδ,det_crossoverArcEulerCausalBorder,
    crossoverArcEulerReadout_congr_range r s δ p q _ _ _ hP hQ]

theorem det_crossoverArcIdealForwardPhysicalBorder_eq_sampledPaths {l : ℕ}
    (b y : Fin (l+1)→ℝ) (d a : ℝ) (ha : 0<a) (t : ℂ) (x : P×P)
    (hMass : ∀ i, x.1 (quadraticRingSiteTime i)=crossoverRankOnePhysicalMass b i)
    (hAngle : ∀ i, x.2 (quadraticRingSiteTime i)=cyclicPrefixValues y i)
    (hMin : ∀ i, a≤crossoverRankOnePhysicalMass b i) :
    let g (i : Fin (l+1)) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
    let δ := 1/((l+1:ℕ):ℂ)
    let r := -t/δ
    let s := -((3/2:ℂ)*conj t)/δ
    (crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
      (crossoverArcIdealForwardPhysicalBorder b y g t).det/(3/2:ℂ)=
      crossoverArcSampledPathBorder r s d (crossoverArcMassAngleFields a ha x) l := by
  apply det_crossoverArcIdealForwardPhysicalBorder_eq_sampledFields
  intro i
  have h := crossoverArcMassAngleFields_apply_of_le a ha x (quadraticRingSiteTime i)
    (by rw [hMass]; exact hMin i)
  rwa [hMass,hAngle,← crossoverRankOneAngularScalar_eq_exp] at h

theorem det_crossoverArcIdealForwardPhysicalBorder_eq_sampledReference {l : ℕ}
    (q W : ℝ) (b : RingIncrements (l+1)) (z : Fin (l+1)→ℝ) (m : ℤ)
    (d a : ℝ) (ha : 0<a) (t : ℂ) (hMin : ∀ i, a≤crossoverRankOnePhysicalMass b.val i) :
    let y (i : Fin (l+1)) := crossoverRankOneScalarReference q W z i+crossoverRankOneWindingMean (l+1) m
    let x := (ringScaledBlockMassPath (l+1) 1 (ringIncrementPathReadout (l+1) 1 b),
      crossoverRankOneScalarReferencePath q W z+crossoverWindingPath m)
    let g (i : Fin (l+1)) := crossoverArcIntervalMark d (quadraticRingSiteTime i)
    let δ := 1/((l+1:ℕ):ℂ)
    let r := -t/δ
    let s := -((3/2:ℂ)*conj t)/δ
    (crossoverRankOnePhysicalReciprocalJacobian b.val:ℂ)*
      (crossoverArcIdealForwardPhysicalBorder b.val y g t).det/(3/2:ℂ)=
      crossoverArcSampledPathBorder r s d (crossoverArcMassAngleFields a ha x) l :=
  det_crossoverArcIdealForwardPhysicalBorder_eq_sampledPaths _ _ d a ha t _
    (fun i ↦ (crossoverRankOnePhysicalMass_eq_profile b i).symm)
    (crossoverRankOneScalarReferencePath_at_site q W z m) hMin

end NHBandPoisson
