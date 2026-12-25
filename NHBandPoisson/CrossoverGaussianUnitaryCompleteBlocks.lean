module

public import NHBandPoisson.CrossoverCompactWickUnitaryTests
public import NHBandPoisson.CrossoverGaussianBlockIntervals
public import NHBandPoisson.CrossoverChannelWickRetainedSum
public import NHBandPoisson.CrossoverCompactHeatBlockOrder

/-! Complete blocks of the cyclic reference share the same independent
Gaussian coordinates for the retained Wick score and the unitary products. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "I" => Fin k×Fin k
local notation "G" => ComplexUnitary (Fin k)

def crossoverGaussianChannelBlockArray (J : Type*) [Fintype J] (d b n : ℕ)
    (x : ℕ→ℝ) (i : Fin n) : Fin d×J→ℝ :=
  crossoverGaussianChannelBlock J d x (b+i.val)

theorem measurePreserving_crossoverGaussianChannelBlockArray (J : Type*) [Fintype J] [Nonempty J]
    {d : ℕ} (hd : 0<d) (b n : ℕ) :
    MeasurePreserving (crossoverGaussianChannelBlockArray J d b n) crossoverInfiniteInnovationLaw
      (Measure.pi (fun _ : Fin n ↦ Measure.pi (fun _ : Fin d×J ↦ gaussianReal 0 1))) := by
  let e := (crossoverInnovationChannelIndex J d).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin d × J ↦ ℝ) e
  have hE : MeasurePreserving E (crossoverGaussianBlockLaw (d*Fintype.card J))
      (Measure.pi (fun _ : Fin d×J ↦ gaussianReal 0 1)) :=
    measurePreserving_piCongrLeft (fun _ : Fin d×J ↦ gaussianReal 0 1) e
  have hBlocks := measurePreserving_crossoverGaussianBlockInterval (Nat.mul_pos hd (Fintype.card_pos (α:=J))) b n
  have hAll := (measurePreserving_pi _ _ (fun _ : Fin n ↦ hE)).comp hBlocks
  have hEq : (fun (y : Fin n→Fin (d*Fintype.card J)→ℝ) i ↦ E (y i)) ∘
      crossoverGaussianBlockInterval (d*Fintype.card J) b n = crossoverGaussianChannelBlockArray J d b n := by
    funext x i p
    exact crossoverInnovationChannel_reindex J _ p
  exact hEq ▸ hAll

theorem measurePreserving_crossoverGaussianChannelBlockArrays
    {R J : Type*} [Fintype R] [Fintype J] [Nonempty J] {d : ℕ} (hd : 0<d)
    (b n : R→ℕ)
    (hinj : Function.Injective (fun p : (i : R) × Fin (n i) ↦ b p.1+p.2.val)) :
    MeasurePreserving (fun x i ↦ crossoverGaussianChannelBlockArray J d (b i) (n i) x)
      crossoverInfiniteInnovationLaw
      (Measure.pi (fun i : R ↦ Measure.pi (fun _ : Fin (n i) ↦
        Measure.pi (fun _ : Fin d×J ↦ gaussianReal 0 1)))) := by
  let e := (crossoverInnovationChannelIndex J d).symm
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin d × J ↦ ℝ) e
  let γ := Measure.pi (fun _ : Fin d×J ↦ gaussianReal 0 1)
  let d₀ := d*Fintype.card J
  have hE : MeasurePreserving E (crossoverGaussianBlockLaw d₀) γ :=
    measurePreserving_piCongrLeft (fun _ : Fin d×J ↦ gaussianReal 0 1) e
  have hBlocks := measurePreserving_crossoverGaussianBlockIntervals
    (Nat.mul_pos hd (Fintype.card_pos (α:=J))) b n hinj
  have hPi (i : R) : MeasurePreserving (fun (y : Fin (n i)→Fin d₀→ℝ) j ↦ E (y j))
      (Measure.pi (fun _ : Fin (n i) ↦ crossoverGaussianBlockLaw d₀))
      (Measure.pi (fun _ : Fin (n i) ↦ γ)) :=
    measurePreserving_pi _ _ (fun _ ↦ hE)
  have hAll := (measurePreserving_pi _ _ hPi).comp hBlocks
  have hEq : (fun (y : (i : R)→Fin (n i)→Fin d₀→ℝ) i j ↦ E (y i j)) ∘
      (fun x i ↦ crossoverGaussianBlockInterval d₀ (b i) (n i) x) =
        fun x i ↦ crossoverGaussianChannelBlockArray J d (b i) (n i) x := by
    funext x i j p
    exact crossoverInnovationChannel_reindex J _ p
  exact hEq ▸ hAll

def crossoverGaussianUnitaryStep {L : ℕ} (t : ℝ) (x : Fin L×I→ℝ) (i : Fin L) : G :=
  ginibreHermitianCoordinateExp (crossoverCompactHeatCoordinates t (fun p ↦ x (i,p)))

theorem crossoverGaussianUnitaryCompleteBlocks_eq_interval {L d n b : ℕ} (h : (b+n)*d≤L)
    (t : ℝ) (x : ℕ→ℝ) :
    let pos (i : Fin (n*d)) : Fin L :=
    ⟨b*d+i.val,by rw [Nat.add_mul] at h; omega⟩
  ginibreOrderedFinProduct (fun j : Fin n ↦
      crossoverGaussianUnitaryBlock t (crossoverGaussianChannelBlockArray I d b n x j)) =
    ginibreOrderedFinProduct (fun i : Fin (n*d) ↦ crossoverGaussianUnitaryStep t
      (crossoverFiniteChannelInnovations I L x) (pos i)) := by
  intro pos
  let D (_ : Fin n) := d
  have hN : (∑ i,D i)=n*d := by simp [D]
  let u (i : Fin (n*d)) := crossoverGaussianUnitaryStep t
    (crossoverFiniteChannelInnovations I L x) (pos i)
  let v (i : Fin (∑ i,D i)) := u (Fin.cast hN i)
  have hProd : ginibreOrderedFinProduct v=ginibreOrderedFinProduct u :=
    ginibreOrderedFinProduct_cast hN u
  rw [← hProd,← ginibreOrderedFinProduct_crossoverCompactHeatBlockProducts n D v]
  apply congrArg ginibreOrderedFinProduct
  funext j
  unfold crossoverGaussianUnitaryBlock crossoverCompactHeatBlockProducts
  apply congrArg ginibreOrderedFinProduct
  funext i
  apply congrArg ginibreHermitianCoordinateExp
  apply congrArg (crossoverCompactHeatCoordinates t)
  funext p
  change (crossoverGaussianChannelBlockArray I d b n x j) (i,p) =
    crossoverFiniteChannelInnovations I L x (pos (Fin.cast hN (finSigmaFinEquiv ⟨j,i⟩)),p)
  unfold crossoverGaussianChannelBlockArray crossoverGaussianChannelBlock
    crossoverGaussianBlock crossoverFiniteChannelInnovations crossoverFiniteInnovations
  rw [crossoverInnovationChannelIndex_val,crossoverInnovationChannelIndex_val]
  change _=x ((b*d+(Fin.cast hN (finSigmaFinEquiv ⟨j,i⟩)).val)*Fintype.card I+(Fintype.equivFin I p).val)
  rw [Fin.val_cast,finSigmaFinEquiv_apply]
  simp only [D,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,zero_add]
  apply congrArg x
  let C := Fintype.card I
  let r := (Fintype.equivFin I p).val
  change (b+j.val)*(d*C)+(i.val*C+r)=(b*d+(j.val*d+i.val))*C+r
  ring

theorem crossoverGaussianUnitaryCompleteBlocks_eq_prefix {L d n : ℕ} (h : n*d≤L)
    (t : ℝ) (x : ℕ→ℝ) :
    ginibreOrderedFinProduct (fun j : Fin n ↦
      crossoverGaussianUnitaryBlock t (crossoverGaussianChannelBlockArray I d 0 n x j)) =
    ginibreOrderedFinProduct (fun i : Fin (n*d) ↦ crossoverGaussianUnitaryStep t
      (crossoverFiniteChannelInnovations I L x) (Fin.castLE h i)) := by
  have h₀ : (0+n)*d≤L := by simpa only [zero_add] using h
  have hh := crossoverGaussianUnitaryCompleteBlocks_eq_interval (k:=k) h₀ t x
  dsimp only at hh
  convert hh using 2
  funext i
  congr 1
  apply Fin.ext
  simp only [zero_mul,zero_add,Fin.val_castLE]

theorem crossoverRetainedChannelWickSum_eq_channelBlockArray {J K : Type*} [Fintype J] [DecidableEq J]
    {L kept gap : ℕ} (B : Finset K) (a : K→Fin 3→ℕ) (b : K→Fin 3→J) (c : K→ℝ)
    (ha : ∀ j∈B,∀ r,a j r≤gap) (x : ℕ→ℝ) :
    let d := kept+gap
    let n := L/d
    let S := Finset.univ ×ˢ B
    let u (p : Fin kept×K) (r : Fin 3) := (crossoverWickBlockOffset p.1 (a p.2 r),b p.2 r)
    (∑ i∈crossoverRetainedWickSites L kept gap,∑ j∈B,
      c j*crossoverChannelWickTriple (a j) (b j) i (crossoverFiniteChannelInnovations J L x)) =
    ∑ i : Fin n,crossoverWickBlockPolynomial S u (fun p ↦ c p.2)
      (crossoverGaussianChannelBlockArray J d 0 n x i) := by
  intro d n S u
  rw [crossoverRetainedChannelWickSum_eq_blocks B a b c ha]
  apply Finset.sum_congr rfl
  intro i _
  simp only [crossoverChannelWickBlockPolynomial,crossoverWickBlockPolynomial]
  change (∑ p∈S,c p.2*crossoverWickTriple
      (fun r ↦ crossoverInnovationChannelIndex J d (u p r))
      (crossoverGaussianBlock (d*Fintype.card J) x i.val))=_
  refine Finset.sum_congr rfl fun p _ ↦ congrArg (c p.2 * ·) ?_
  let e := (crossoverInnovationChannelIndex J d).toEmbedding
  let F := crossoverGaussianBlock (d*Fintype.card J) x i.val
  have hRead : crossoverGaussianChannelBlockArray J d 0 n x i = F ∘ e := by
    funext r
    simp only [crossoverGaussianChannelBlockArray,crossoverGaussianChannelBlock,zero_add,
      Function.comp_def,e,F,Equiv.toEmbedding_apply]
  rw [hRead]
  exact crossoverWickTriple_embedding e (u p) F

end NHBandPoisson
