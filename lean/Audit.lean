import Linear
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range

/-!
Concrete specialization of the lower bound, followed by the independent
integer-budget and endpoint-counting lemmas for the upper bound.
-/

namespace SidestepLinear

section CanonicalEdges

variable {V : Type*} [LinearOrder V]

/-- On labelled simple graphs, store each undirected edge in increasing order. -/
def edges (W : Finset V) (G : Adj V) : Finset (V × V) :=
  (W ×ˢ W).filter fun e => e.1 < e.2 ∧ G e.1 e.2 = true

/-- The literal symmetric difference of the two edge sets. -/
def changes (W : Finset V) (G F : Adj V) : Finset (V × V) :=
  (edges W G \ edges W F) ∪ (edges W F \ edges W G)

theorem changes_cover {W : Finset V} {G F : Adj V} (allV : ∀ v, v ∈ W)
    (sG : IsSimple G) (sF : IsSimple F) : Edited G F (changes W G F) := by
  have inc (x y : V) (lt : x < y) (ne : G x y ≠ F x y) :
      (x,y) ∈ changes W G F := by
    cases e : G x y <;> cases f : F x y <;>
      simp [changes, edges, e, f, allV, lt] at ne ⊢
  intro x y ne
  rcases lt_trichotomy x y with lt | eq | gt
  · exact Or.inl (inc x y lt ne)
  · subst y
    exact False.elim (ne ((sG.1 x).trans (sF.1 x).symm))
  · exact Or.inr (inc y x gt (by rw [sG.2 y x, sF.2 y x]; exact ne))

/-- Use the actual floor and ceiling, the full labelled vertex set, and
    the cardinality of the edge-set symmetric difference as in Sidestep. -/
theorem simple_linear_gap {H F : Adj V} {S U : Finset V} {a : V} {nu : ℕ}
    (sH : IsSimple H) (sF : IsSimple F) (allV : ∀ v, v ∈ S ∪ U)
    (anchor : a ∈ S) (dis : Disjoint S U) (size : 20000 ≤ S.card)
    (low : S.card ≤ 2137 * nu / 4) (hi : 2137 * nu / 4 ≤ 2 * S.card)
    (join_size : U.card = 2137 * nu / 4 - S.card + 4 * (S.card / 20000) + 1)
    (radius : (changes (S ∪ U) (graphJoin H U) F).card ≤ (S ∪ U).card / 60000) :
    (Short H S a (2137 * nu / 4) → Ham F (S ∪ U) a) ∧
    (Long H S a ((2139 * nu + 3) / 4) → ¬ Ham F (S ∪ U) a) := by
  apply linear_gap (nu := nu) anchor dis size low hi _ _ join_size
    (changes_cover allV (simple_join H U sH) sF) radius <;> omega

end CanonicalEdges

/-- If the direct path completion is not affordable, then either the two
    endpoint-index sets intersect or one has cardinality at most N / 3.
    The slots of a path on h vertices have zero-based indices 0,...,h-2. -/
theorem offset_dichotomy {N h : ℕ} {L R : Finset ℕ}
    (len : h ≤ N) (cost : N / 3 < N - h + 1)
    (left : L ⊆ Finset.range (h - 1)) (right : R ⊆ Finset.range (h - 1)) :
    (∃ i, i ∈ L ∧ i ∈ R) ∨ L.card ≤ N / 3 ∨ R.card ≤ N / 3 := by
  by_cases split : Disjoint L R
  · have le := Finset.card_le_card (Finset.union_subset left right)
    rw [Finset.card_union_of_disjoint split, Finset.card_range] at le
    right
    omega
  · exact Or.inl (Finset.not_disjoint_iff.mp split)

section Cut

variable {V : Type*} [DecidableEq V]

/-- On a path avoiding z, visiting c classes requires at least c-1 holes,
    if every surviving edge away from z stays inside one class. -/
theorem classes_path (G : Adj V) (z : V) (label : V → ℕ)
    (same : ∀ x y, x ≠ z → y ≠ z → G x y = true → label x = label y)
    (x : V) (xs : List V) (away : z ∉ x :: xs) :
    ((x :: xs).toFinset.image label).card ≤ holes G z x xs + 1 := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    have rest : z ∉ y :: ys := fun e => away (List.mem_cons_of_mem _ e)
    have tail := ih y rest
    have xn : x ≠ z := fun e => away (by simp [e])
    have yn : y ≠ z := fun e => rest (by simp [e])
    rw [List.toFinset_cons, Finset.image_insert, holes]
    by_cases e : G x y = true
    · have mem : label x ∈ (y :: ys).toFinset.image label :=
        Finset.mem_image.mpr ⟨y, by simp, (same x y xn yn e).symm⟩
      rw [Finset.insert_eq_of_mem mem]
      simpa [toll, e] using tail
    · have ins := Finset.card_insert_le (label x) ((y :: ys).toFinset.image label)
      have one : toll G x y = 1 := by simp [toll, e]
      omega

/-- Cutting an anchored cyclic order at z leaves a single path. -/
theorem classes_bound {G : Adj V} {S : Finset V} {z : V} {k : ℕ} (label : V → ℕ)
    (same : ∀ x y, x ≠ z → y ≠ z → G x y = true → label x = label y)
    (cheap : Cheap G S z k) : ((S.erase z).image label).card ≤ k + 1 := by
  obtain ⟨xs, tour, bound⟩ := cheap
  have away := (List.nodup_cons.mp tour.1).1
  rw [← tour.2, List.toFinset_cons, Finset.erase_insert (by simpa using away)]
  cases xs with
  | nil => simp
  | cons x xs =>
    have h := classes_path G z label same x xs away
    rw [holes] at bound
    omega

end Cut

/-- The path 0,...,h-1 with new leaves h,...,N-1 adjacent only to 1. -/
def pathLeaves (h N : ℕ) : Adj ℕ := fun x y =>
  decide (((x+1 = y ∨ y+1 = x) ∧ x < h ∧ y < h) ∨
          (x = 1 ∧ h ≤ y ∧ y < N) ∨ (y = 1 ∧ h ≤ x ∧ x < N))

/-- More than 2N/3 vertices on the path, but no cyclic listing can be
    completed in floor(N/3) additions. This does not rule out a nil answer. -/
theorem path_leaves_obstruction (q r : ℕ) (pos : 1 ≤ q) (res : r = 1 ∨ r = 2) :
    let N := 3*q + r
    let h := 2*q + r
    3*(N-h) < N ∧ ¬ Cheap (pathLeaves h N) (Finset.range N) 1 (N/3) := by
  intro N h
  have bounds : 3 ≤ h ∧ h + q = N ∧ N/3 = q := by unfold h N; omega
  refine ⟨by unfold N h; omega, ?_⟩
  let label (x : ℕ) := if x = 0 then 0 else if h ≤ x then x - h + 2 else 1
  have same : ∀ x y, x ≠ 1 → y ≠ 1 → pathLeaves h N x y = true →
      label x = label y := by
    intro x y xn yn e
    simp only [pathLeaves, decide_eq_true_eq] at e
    unfold label
    split_ifs <;> omega
  have sub : Finset.range (q+2) ⊆ ((Finset.range N).erase 1).image label := by
    intro i hi
    have lt := Finset.mem_range.mp hi
    apply Finset.mem_image.mpr
    by_cases zero : i = 0
    · exact ⟨0, by simp [Finset.mem_erase]; omega, by simp [label, zero]⟩
    by_cases one : i = 1
    · refine ⟨2, by simp [Finset.mem_erase]; omega, ?_⟩
      have large : ¬ h ≤ 2 := by omega
      simp [label, large, one]
    · refine ⟨h+i-2, ?_, ?_⟩
      · rw [Finset.mem_erase, Finset.mem_range]; omega
      · unfold label
        split_ifs <;> omega
  intro cheap
  have impossible := (Finset.card_le_card sub).trans (classes_bound label same cheap)
  rw [Finset.card_range] at impossible
  omega

#print axioms changes_cover
#print axioms simple_linear_gap
#print axioms offset_dichotomy

#print axioms classes_bound
#print axioms path_leaves_obstruction

end SidestepLinear
