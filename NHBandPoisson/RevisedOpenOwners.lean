module

public import NHBandPoisson.RevisedOpenNormalizeTable
public import NHBandPoisson.RevisedOpenProfileShares
public import NHBandPoisson.RevisedOpenCosts
public import NHBandPoisson.RevisedRingOwners

/-! A nonzero marked coefficient determines feasible designated
cells. The marked vertex owns its own slot and every other vertex
owns the first edge on the path to the mark. -/

@[expose] public noncomputable section

open Matrix MvPolynomial Finset
open NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {n : ℕ} {d : Fin (n+1) →₀ ℕ}

def markForm (f : Fiber n) (b k : Fin (n+1)) :=
  border (Matrix.of (f.edgeEntry k)) (if k=b then f.S k else 0) 0 0

theorem mark_pencil (f : Fiber n) (b : Fin (n+1)) :
    linearPencil (markForm f b)=border f.matrix (weightedVar f.S b) 0 0 := by
  ext i j : 1
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [linearPencil,markForm,border,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,Pi.zero_apply]
  · simp [apply_ite C,ite_mul,weightedVar]
  · simp
  · simp
  · simp only [Fiber.edgeEntry,Fiber.matrix,edgeMatrix_eq,fullMatrix,Matrix.submatrix_apply,
      Matrix.of_apply,weightedVar,map_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    ring

theorem mark_det (f : Fiber n) (b : Fin (n+1)) :
    (linearPencil (markForm f b)).det=f.markedPoly b := by
  rw [mark_pencil,border_mark,Fiber.markedPoly]

theorem mark_receivers (f : Fiber n) (b : Fin (n+1)) (r : Fin (n+1) → Fin (n+1))
    (hr : (selectedRows (markForm f b) r).det ≠ 0) :
    r 0=b ∧ ∀ e : Fin n,PathIncident (r e.succ) e := by
  constructor
  · by_contra hb
    apply hr
    apply Matrix.det_eq_zero_of_row_eq_zero 0
    intro j
    cases j using Fin.cases <;> simp [selectedRows,markForm,border,hb]
  · intro e
    by_contra he
    simp only [PathIncident,not_or] at he
    apply hr
    apply Matrix.det_eq_zero_of_row_eq_zero e.succ
    intro j
    cases j using Fin.cases <;> simp [selectedRows,markForm,border,Fiber.edgeEntry,
      entry_axes,leftEdge,rightEdge,he.1,he.2]

theorem marked_assignable (f : Fiber n) (b : Fin (n+1))
    (hd : (f.markedPoly b).coeff d ≠ 0) :
    ∃ r : Fin (n+1) → Fin (n+1),rowDegree r=d ∧ ∀ j,OpenAdjacent (r j) j := by
  rw [← mark_det,linearPencil_coeff] at hd
  obtain ⟨r,hr,hr'⟩ := exists_ne_zero_of_sum_ne_zero hd
  obtain ⟨hb,he⟩ := mark_receivers f b r hr'
  let t := Fin.insertNth (α:=fun _ ↦ Fin (n+1)) b b (fun e ↦ r e.succ)
  have ht : t b=b := Fin.insertNth_apply_same ..
  have ht' (e : Fin n) : t (b.succAbove e)=r e.succ := Fin.insertNth_apply_succAbove ..
  refine ⟨t,?_,?_⟩
  · rw [← (mem_filter.mp hr).2,rowDegree,rowDegree,b.sum_univ_succAbove,
      Fin.sum_univ_succ (f:=fun i ↦ Finsupp.single (r i) (1:ℕ)),ht,hb]
    simp_rw [ht']
  · intro j
    rcases Fin.eq_self_or_eq_succAbove b j with rfl|⟨e,rfl⟩
    · rw [ht]; exact Or.inl rfl
    rw [ht']
    rcases he e with h|h <;> rw [h,Fin.succAbove] <;> split <;>
      simp [OpenAdjacent]

end NHBandPoisson.RevisedOpen
