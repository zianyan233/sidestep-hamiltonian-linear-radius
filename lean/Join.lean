import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.List.Permutation

/-!
A quantitative reduction from (1,2)-TSP to Hamiltonian Cycle under edits.

A tour is a permutation anchored at one old vertex.  We count missing
consecutive edges, including the closing edge.  Neither symmetry nor
irreflexivity is needed for the estimates: on an undirected graph use the
symmetric adjacency table. Diagonal entries play no role on a tour of
at least three vertices.  An edit is an unordered pair stored once, with
either orientation.  All auxiliary constructions are finite.
-/

namespace SidestepLinear

variable {V : Type*} [DecidableEq V]

abbrev Adj (V : Type*) := V → V → Bool

def toll (G : Adj V) (x y : V) : ℕ := if G x y then 0 else 1

/-- Path from x through the listed vertices to z. -/
def holes (G : Adj V) (z : V) : V → List V → ℕ
  | x, [] => toll G x z
  | x, y :: ys => toll G x y + holes G z y ys

def Tour (S : Finset V) (a : V) (xs : List V) : Prop :=
  (a :: xs).Nodup ∧ (a :: xs).toFinset = S

/-- There is a cyclic permutation of S with at most k missing edges. -/
def Cheap (G : Adj V) (S : Finset V) (a : V) (k : ℕ) : Prop :=
  ∃ xs, Tour S a xs ∧ holes G a a xs ≤ k

def Ham (G : Adj V) (S : Finset V) (a : V) : Prop := Cheap G S a 0

/-- Universal clique on U joined to the old vertices. We pad the U diagonal
    with true; no tour or valid edge edit needs that diagonal. -/
def join (H : Adj V) (U : Finset V) : Adj V :=
  fun x y => if x ∈ U ∨ y ∈ U then true else H x y

/-- D covers all differences, each recorded unordered pair costs one. -/
def Edited (G F : Adj V) (D : Finset (V × V)) : Prop :=
  ∀ x y, G x y ≠ F x y → (x,y) ∈ D ∨ (y,x) ∈ D

def affected (D : Finset (V × V)) := D.image Prod.fst ∪ D.image Prod.snd

theorem affected_bound (D : Finset (V × V)) :
    (affected D).card ≤ 2 * D.card := by
  unfold affected
  have hl : (D.image Prod.fst).card ≤ D.card := Finset.card_image_le
  have hr : (D.image Prod.snd).card ≤ D.card := Finset.card_image_le
  have h := Finset.card_union_le (D.image Prod.fst) (D.image Prod.snd)
  omega

theorem Edited.safe {G F : Adj V} {D : Finset (V × V)}
    (h : Edited G F D) {x y : V} (s : x ∉ affected D ∨ y ∉ affected D) :
    G x y = F x y := by
  by_contra ne
  have both (u v : V) (e : (u,v) ∈ D) : u ∈ affected D ∧ v ∈ affected D :=
    ⟨Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨(u,v),e,rfl⟩)),
     Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨(u,v),e,rfl⟩))⟩
  rcases h x y ne with e | e
  · exact s.elim (fun hx => hx (both _ _ e).1) (fun hy => hy (both _ _ e).2)
  · exact s.elim (fun hx => hx (both _ _ e).2) (fun hy => hy (both _ _ e).1)

theorem Tour.size {S : Finset V} {a : V} {xs : List V} (h : Tour S a xs) :
    S.card = xs.length + 1 := by
  rw [← h.2, List.toFinset_card_of_nodup h.1, List.length_cons]

theorem Tour.anchor {S : Finset V} {a : V} {xs : List V} (h : Tour S a xs) :
    a ∈ S := by rw [← h.2]; simp

theorem Tour.inserted {S : Finset V} {a u : V} {xs ys : List V}
    (h : Tour S a xs) (hu : u ∉ S) (hp : ys.Perm (u :: xs)) :
    Tour (insert u S) a ys := by
  have e : (a :: ys).Perm (u :: a :: xs) :=
    (hp.cons a).trans (List.Perm.swap u a xs)
  constructor
  · apply e.nodup_iff.mpr
    apply List.nodup_cons.mpr
    exact ⟨fun hmem => hu (by rw [← h.2]; exact List.mem_toFinset.mpr hmem), h.1⟩
  · rw [← h.2, ← List.toFinset_cons]
    ext v
    rw [List.mem_toFinset, List.mem_toFinset, e.mem_iff]

def bit (B : Finset V) (x : V) : ℕ := if x ∈ B then 1 else 0

def visits (B : Finset V) : List V → ℕ
  | [] => 0
  | x :: xs => bit B x + visits B xs

theorem visits_erase (B : Finset V) (u : V) (xs : List V) (hu : u ∉ xs) :
    visits (B.erase u) xs = visits B xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ne : x ≠ u := fun e => hu (by simp [e])
    have nt : u ∉ xs := fun h => hu (List.mem_cons_of_mem x h)
    simp [visits, bit, ne, ih nt]

theorem visits_le (B : Finset V) (xs : List V) (nd : xs.Nodup) :
    visits B xs ≤ B.card := by
  induction xs generalizing B with
  | nil => simp [visits]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp nd
    by_cases e : x ∈ B
    · have q := ih (B.erase x) ht
      rw [visits_erase B x xs hx, Finset.card_erase_of_mem e] at q
      have pos := Finset.card_pos.mpr ⟨x,e⟩
      simp only [visits, bit, if_pos e]
      omega
    · simpa [visits, bit, e] using ih B ht

omit [DecidableEq V] in
theorem toll_le (G : Adj V) (x y : V) : toll G x y ≤ 1 := by
  unfold toll; split <;> omega

theorem edit_path (G F : Adj V) (B : Finset V)
    (same : ∀ x y, x ∉ B → G x y = F x y)
    (z x : V) (xs : List V) :
    holes F z x xs ≤ holes G z x xs + visits B (x :: xs) := by
  have h (i j : V) : toll F i j ≤ toll G i j + bit B i := by
    by_cases hi : i ∈ B
    · have := toll_le F i j; simp only [bit, if_pos hi]; omega
    · simp [toll, bit, same i j hi, hi]
  induction xs generalizing x with
  | nil => simpa [holes, visits] using h x z
  | cons y ys ih =>
    have h1 := h x y
    have h2 := ih y
    rw [holes, holes, visits]
    omega

theorem old_path (H : Adj V) (U : Finset V) (z x : V) (xs : List V)
    (hz : z ∉ U) (h : ∀ i ∈ x :: xs, i ∉ U) :
    holes (join H U) z x xs = holes H z x xs := by
  have hx := h x (by simp)
  induction xs generalizing x with
  | nil => simp [holes, toll, join, hx, hz]
  | cons y ys ih =>
    have ht : ∀ i ∈ y :: ys, i ∉ U := fun i hi => h i (List.mem_cons_of_mem x hi)
    have hy := ht y (by simp)
    rw [holes, holes, ih y ht hy]
    simp [toll, join, hx, hy]

theorem old_tour {A U : Finset V} (H : Adj V) {a : V} {xs : List V}
    (dis : Disjoint A U) (h : Tour A a xs) :
    holes (join H U) a a xs = holes H a a xs := by
  apply old_path
  · exact Finset.disjoint_left.mp dis h.anchor
  · intro i hi
    apply Finset.disjoint_left.mp dis
    rw [← h.2]; exact List.mem_toFinset.mpr hi

/- Insert one vertex in a slot selected by the auxiliary mask M.  The
    auxiliary missing edge is only a selector, not an edit of G. -/
omit [DecidableEq V] in
theorem splice (G M : Adj V) (z x u : V) (xs : List V) (gain : ℕ)
    (eligible : 0 < holes M z x xs)
    (ok : ∀ i j, M i j = false →
      G i u = true ∧ G u j = true ∧ gain ≤ toll G i j) :
    ∃ ys, ys.Perm (u :: xs) ∧ holes G z x ys + gain ≤ holes G z x xs := by
  induction xs generalizing x with
  | nil =>
    have h : M x z = false := by
      cases e : M x z <;> simp_all [holes, toll]
    obtain ⟨a,b,g⟩ := ok x z h
    refine ⟨[u], .refl _, ?_⟩
    simpa [holes, toll, a, b] using g
  | cons y ys ih =>
    cases e : M x y with
    | false =>
      obtain ⟨a,b,g⟩ := ok x y e
      refine ⟨u :: y :: ys, .refl _, ?_⟩
      have eq1 : toll G x u = 0 := by simp [toll,a]
      have eq2 : toll G u y = 0 := by simp [toll,b]
      simp only [holes, eq1, eq2]
      omega
    | true =>
      have pos : 0 < holes M z y ys := by simpa [holes,toll,e] using eligible
      obtain ⟨ws,perm,red⟩ := ih y pos
      refine ⟨y :: ws, (perm.cons y).trans (List.Perm.swap u y ys), ?_⟩
      simp only [holes]
      omega

omit [DecidableEq V] in
theorem add_pristine (G : Adj V) (a u : V) (xs : List V) (k : ℕ)
    (clean : ∀ i, G i u = true ∧ G u i = true)
    (bound : holes G a a xs ≤ k + 1) :
    ∃ ys, ys.Perm (u :: xs) ∧ holes G a a ys ≤ k := by
  by_cases nz : 0 < holes G a a xs
  · have ok : ∀ i j, G i j = false →
        G i u = true ∧ G u j = true ∧ 1 ≤ toll G i j := by
      intro i j e
      exact ⟨(clean i).1, (clean j).2, by simp [toll,e]⟩
    obtain ⟨ys,perm,h⟩ := splice G G a a u xs 1 nz ok
    exact ⟨ys,perm,by omega⟩
  · refine ⟨u :: xs, .refl _, ?_⟩
    have e : toll G a u = 0 := by simp [toll,(clean a).1]
    cases xs with
    | nil => simp [holes,toll,(clean a).1,(clean a).2]
    | cons x xs =>
      have f : toll G u x = 0 := by simp [toll,(clean x).2]
      simp only [holes, e, f] at *
      omega

theorem fill_pristine (G : Adj V) (a : V) (S W : Finset V)
    (dis : Disjoint S W) (clean : ∀ u ∈ W, ∀ i, G i u = true ∧ G u i = true)
    (h : Cheap G S a W.card) :
    Ham G (S ∪ W) a := by
  induction W using Finset.induction_on generalizing S with
  | empty => simpa [Ham] using h
  | @insert u W hu ih =>
    obtain ⟨fresh,rest⟩ := Finset.disjoint_insert_right.mp dis
    obtain ⟨xs,tx,bound⟩ := h
    rw [Finset.card_insert_of_notMem hu] at bound
    obtain ⟨ys,perm,cost⟩ := add_pristine G a u xs W.card
      (clean u (Finset.mem_insert_self _ _)) bound
    rw [Finset.union_insert, ← Finset.insert_union]
    apply ih (insert u S) (Finset.disjoint_insert_left.mpr ⟨hu,rest⟩)
    · exact fun i hi => clean i (Finset.mem_insert_of_mem hi)
    · exact ⟨ys, tx.inserted fresh perm, cost⟩

/-- M is false exactly when both endpoints are untouched. -/
def covered (B : Finset V) : Adj V := fun x y => decide (x ∈ B ∨ y ∈ B)

theorem slots (B : Finset V) (z x : V) (xs : List V) :
    xs.length + 1 ≤ holes (covered B) z x xs +
      visits B (x :: xs) + visits B xs + bit B z := by
  have e (i j : V) : 1 ≤ toll (covered B) i j + bit B i + bit B j := by
    by_cases p : i ∈ B <;> by_cases q : j ∈ B <;> simp [toll,covered,bit,p,q]
  induction xs generalizing x with
  | nil => simpa [holes,visits] using e x z
  | cons y ys ih =>
    have q := ih y
    have p := e x y
    simp only [List.length_cons,holes,visits] at q ⊢
    omega

theorem add_damaged (G : Adj V) (S B : Finset V) (a u : V)
    (large : 2 * B.card < S.card) (fresh : u ∉ S)
    (available : ∀ i ∉ B, G i u = true ∧ G u i = true)
    (h : Ham G S a) : Ham G (insert u S) a := by
  obtain ⟨xs,tx,cost⟩ := h
  have pos : 0 < holes (covered B) a a xs := by
    have l := slots B a a xs
    have r := visits_le B (a :: xs) tx.1
    have m := tx.size
    rw [visits] at l r
    omega
  have ok : ∀ i j, covered B i j = false →
      G i u = true ∧ G u j = true ∧ 0 ≤ toll G i j := by
    intro i j e
    have h : i ∉ B ∧ j ∉ B := by simpa [covered] using e
    exact ⟨(available i h.1).1, (available j h.2).2, Nat.zero_le _⟩
  obtain ⟨ys,perm,v⟩ := splice G (covered B) a a u xs 0 pos ok
  exact ⟨ys, tx.inserted fresh perm, by omega⟩

theorem fill_damaged (G : Adj V) (a : V) (S W B : Finset V)
    (large : 2 * B.card < S.card) (dis : Disjoint S W)
    (available : ∀ u ∈ W, ∀ i ∉ B, G i u = true ∧ G u i = true)
    (h : Ham G S a) : Ham G (S ∪ W) a := by
  induction W using Finset.induction_on generalizing S with
  | empty => simpa using h
  | @insert u W hu ih =>
    obtain ⟨fresh,rest⟩ := Finset.disjoint_insert_right.mp dis
    have step := add_damaged G S B a u large fresh
      (available u (Finset.mem_insert_self _ _)) h
    have sz : 2 * B.card < (insert u S).card := by
      rw [Finset.card_insert_of_notMem fresh]; omega
    rw [Finset.union_insert, ← Finset.insert_union]
    exact ih (insert u S) sz (Finset.disjoint_insert_left.mpr ⟨hu,rest⟩)
      (fun i hi => available i (Finset.mem_insert_of_mem hi)) step

/-- YES survives every allowed edit. Spare vertices cannot be assumed clean:
    first fill every hole with pristine vertices, then reinsert all damaged
    vertices along slots with two untouched endpoints. -/
theorem robust_yes {H F : Adj V} {A U : Finset V} {a : V} {D : Finset (V × V)}
    {d t : ℕ} (dis : Disjoint A U) (large : 4*d < A.card)
    (budget : t + 4*d ≤ U.card) (ed : Edited (join H U) F D) (lim : D.card ≤ d)
    (yes : Cheap H A a t) : Ham F (A ∪ U) a := by
  let B := affected D
  have cb : B.card ≤ 2*d := (affected_bound D).trans (Nat.mul_le_mul_left 2 lim)
  have hclean : ∀ u ∈ U \ B, ∀ i, F i u = true ∧ F u i = true := by
    intro u hu i
    obtain ⟨eu,su⟩ := Finset.mem_sdiff.mp hu
    rw [← ed.safe (x:=i) (y:=u) (.inr su), ← ed.safe (x:=u) (y:=i) (.inl su)]
    simp [join,eu]
  have dis1 : Disjoint A (U \ B) := by
    exact Finset.disjoint_left.mpr fun _ ha hu =>
      Finset.disjoint_left.mp dis ha (Finset.mem_sdiff.mp hu).1
  obtain ⟨xs,tx,hx⟩ := yes
  have easy : Cheap F A a (U \ B).card := by
    have er := edit_path (join H U) F B (fun _ _ s => ed.safe (.inl s)) a a xs
    rw [old_tour H dis tx] at er
    have hv := visits_le B (a :: xs) tx.1
    have card1 := Finset.card_sdiff_add_card_inter U B
    have card2 : (U ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    exact ⟨xs,tx,by omega⟩
  have mid := fill_pristine F a A (U \ B) dis1 hclean easy
  have big : 2*B.card < (A ∪ U \ B).card := by
    have le : A.card ≤ (A ∪ U \ B).card := Finset.card_le_card Finset.subset_union_left
    omega
  have dis2 : Disjoint (A ∪ U \ B) (U ∩ B) := by
    apply Finset.disjoint_left.mpr
    intro i hi hu
    obtain ⟨memU,memB⟩ := Finset.mem_inter.mp hu
    rcases Finset.mem_union.mp hi with old | clean
    · exact Finset.disjoint_left.mp dis old memU
    · exact (Finset.mem_sdiff.mp clean).2 memB
  have available : ∀ u ∈ U ∩ B, ∀ i ∉ B, F i u = true ∧ F u i = true := by
    intro u hu i good
    have eu := (Finset.mem_inter.mp hu).1
    rw [← ed.safe (x:=i) (y:=u) (.inl good), ← ed.safe (x:=u) (y:=i) (.inr good)]
    simp [join,eu]
  have done := fill_damaged F a (A ∪ U \ B) (U ∩ B) B big dis2 available mid
  rwa [Finset.union_assoc, Finset.sdiff_union_inter] at done

omit [DecidableEq V] in
theorem change_start (G : Adj V) (z x y : V) (xs : List V) :
    holes G z x xs ≤ holes G z y xs + 1 := by
  cases xs with
  | nil =>
    have := toll_le G x z
    simp only [holes]
    omega
  | cons w ws =>
    have := toll_le G x w
    simp only [holes]
    omega

/- Shortcutting over each removed vertex adds at most one missing edge. -/
omit [DecidableEq V] in
theorem contract (G : Adj V) (keep : V → Bool) (z x : V) (xs : List V) :
    holes G z x (xs.filter keep) + (xs.filter keep).length ≤
    holes G z x xs + xs.length := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    have tail := ih y
    cases e : keep y with
    | true =>
      simp only [List.filter_cons_of_pos e, holes, List.length_cons]
      omega
    | false =>
      have q := change_start G z x y (ys.filter keep)
      simp only [List.filter_cons, e, Bool.false_eq_true, if_false, holes, List.length_cons]
      omega

theorem filtered_tour {A U : Finset V} {a : V} {xs : List V}
    (anchor : a ∈ A) (h : Tour (A ∪ U) a xs) :
    Tour A a (xs.filter (fun x => decide (x ∈ A))) := by
  let keep : V → Bool := fun x => decide (x ∈ A)
  have eq : (a :: xs).filter keep = a :: xs.filter keep :=
    List.filter_cons_of_pos (by simpa [keep] using anchor)
  constructor
  · rw [← eq]; exact h.1.filter keep
  · rw [← eq]
    ext x
    rw [List.mem_toFinset, List.mem_filter, ← List.mem_toFinset, h.2, Finset.mem_union]
    simp [keep]
    exact Or.inl
    
/-- A tour after arbitrary edits yields an old tour of cost at most
    m + |U| + 2d in the corresponding (1,2)-TSP instance. -/
theorem robust_decode {H F : Adj V} {A U : Finset V} {a : V} {D : Finset (V × V)}
    {d : ℕ} (anchor : a ∈ A) (dis : Disjoint A U)
    (ed : Edited (join H U) F D) (lim : D.card ≤ d)
    (h : Ham F (A ∪ U) a) : Cheap H A a (U.card + 2*d) := by
  obtain ⟨xs,tx,hx⟩ := h
  let keep : V → Bool := fun x => decide (x ∈ A)
  have ty : Tour A a (xs.filter keep) := filtered_tour anchor tx
  have er := edit_path F (join H U) (affected D)
    (fun _ _ s => (ed.safe (.inl s)).symm) a a xs
  have hv := visits_le (affected D) (a :: xs) tx.1
  have cb := affected_bound D
  have sh := contract (join H U) keep a a xs
  rw [old_tour H dis ty] at sh
  have len := tx.size
  rw [Finset.card_union_of_disjoint dis] at len
  have ly := ty.size
  exact ⟨xs.filter keep, ty, by omega⟩

#print axioms robust_yes
#print axioms robust_decode

end SidestepLinear
