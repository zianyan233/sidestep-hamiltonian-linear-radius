import Join
import Radius

/-!
The linear-radius gap reduction, using actual loopless adjacency tables.
The only external complexity input is the standard gap theorem for
symmetric (1,2)-TSP. The graph reduction itself is proved here, not assumed.
-/

namespace SidestepLinear

variable {V : Type*} [DecidableEq V]

def IsSimple (G : Adj V) : Prop :=
  (∀ x, G x x = false) ∧ (∀ x y, G x y = G y x)

def graphJoin (H : Adj V) (U : Finset V) : Adj V :=
  fun x y => if x = y then false else join H U x y

theorem simple_join (H : Adj V) (U : Finset V) (s : IsSimple H) :
    IsSimple (graphJoin H U) := by
  constructor
  · intro x; simp [graphJoin]
  · intro x y
    by_cases h : x = y
    · subst x; rfl
    · simp only [graphJoin, if_neg h, if_neg (Ne.symm h), join]
      simp only [or_comm, s.2 x y]

def pad (F J : Adj V) : Adj V :=
  fun x y => if x = y then J x y else F x y

theorem pad_edited {H F : Adj V} {U : Finset V} {D : Finset (V × V)}
    (ed : Edited (graphJoin H U) F D) :
    Edited (join H U) (pad F (join H U)) D := by
  intro x y ne
  by_cases eq : x = y
  · exact False.elim (ne (by simp [pad,eq]))
  · exact ed x y (by simpa [pad,graphJoin,eq] using ne)

theorem pad_path (F J : Adj V) (z x : V) (xs : List V)
    (nd : (x :: xs).Nodup) (end_notin : z ∉ xs)
    (nontrivial : xs = [] → x ≠ z) :
    holes (pad F J) z x xs = holes F z x xs := by
  induction xs generalizing x with
  | nil => simp [holes,toll,pad,nontrivial rfl]
  | cons y ys ih =>
    obtain ⟨hx,rest⟩ := List.nodup_cons.mp nd
    have ne : x ≠ y := fun e => hx (by simp [e])
    have ztail : z ∉ ys := fun e => end_notin (List.mem_cons_of_mem _ e)
    have yz : y ≠ z := fun e => end_notin (by simp [e])
    rw [holes, holes, ih y rest ztail (fun _ => yz)]
    simp [toll,pad,ne]

theorem pad_ham (F J : Adj V) (S : Finset V) (a : V) (size : 2 ≤ S.card) :
    Ham (pad F J) S a ↔ Ham F S a := by
  have eq (xs : List V) (h : Tour S a xs) :
      holes (pad F J) a a xs = holes F a a xs := by
    apply pad_path F J _ _ _ h.1 (List.nodup_cons.mp h.1).1
    intro nil
    have q := h.size
    rw [nil, List.length_nil] at q
    omega
  constructor
  · rintro ⟨xs,h,c⟩
    rw [eq xs h] at c
    exact ⟨xs,h,c⟩
  · rintro ⟨xs,h,c⟩
    exact ⟨xs,h,by rwa [eq xs h]⟩

/-- A tour of (1,2)-TSP cost at most A, with edges of H assigned cost 1. -/
def Short (H : Adj V) (S : Finset V) (a : V) (A : ℕ) : Prop :=
  ∃ xs, Tour S a xs ∧ S.card + holes H a a xs ≤ A

/-- Every tour of (1,2)-TSP costs at least B. -/
def Long (H : Adj V) (S : Finset V) (a : V) (B : ℕ) : Prop :=
  ∀ xs, Tour S a xs → B ≤ S.card + holes H a a xs

/-- For the hard branch of the gap reduction, every legal edited instance
    is Hamiltonian in the YES case and non-Hamiltonian in the NO case.
    The number of edits is measured on the *output* order, not the input
    order of the (1,2)-TSP instance. The original anchor can be chosen
    arbitrarily, since every cyclic permutation can start there. -/
theorem linear_gap {H F : Adj V} {S U : Finset V} {a : V} {D : Finset (V × V)}
    {A B nu : ℕ} (anchor : a ∈ S) (dis : Disjoint S U)
    (size : 20000 ≤ S.card) (low : S.card ≤ A) (hi : A ≤ 2*S.card)
    (hA : 4*A ≤ 2137*nu) (hB : 2139*nu ≤ 4*B)
    (join_size : U.card = A - S.card + 4*(S.card/20000) + 1)
    (ed : Edited (graphJoin H U) F D)
    (radius : D.card ≤ (S ∪ U).card / 60000) :
    (Short H S a A → Ham F (S ∪ U) a) ∧
    (Long H S a B → ¬ Ham F (S ∪ U) a) := by
  let d := S.card / 20000
  let t := A - S.card
  have ng := radius_gap S.card t nu A B size low rfl
    (by unfold t; omega) hA hB
  dsimp only at ng
  have sz := Finset.card_union_of_disjoint dis
  have big : 2 ≤ (S ∪ U).card := by omega
  have alg : D.card ≤ d := by unfold d t at *; omega
  have oldbig : 4*d < S.card := by unfold d t at *; omega
  have budget : t + 4*d ≤ U.card := by unfold d t; omega
  have strict : U.card + 2*d < B - S.card := by unfold d t at *; omega
  have eq := pad_ham F (join H U) (S ∪ U) a big
  constructor
  · rintro ⟨xs,tx,cost⟩
    have short : Cheap H S a t := ⟨xs,tx,by unfold t; omega⟩
    exact eq.mp (robust_yes dis oldbig budget (pad_edited ed) alg short)
  · intro long h
    obtain ⟨xs,tx,cost⟩ := robust_decode anchor dis (pad_edited ed) alg (eq.mpr h)
    have := long xs tx
    omega

#print axioms simple_join
#print axioms linear_gap

end SidestepLinear
