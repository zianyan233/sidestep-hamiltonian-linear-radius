import Mathlib.Data.Nat.Basic

namespace SidestepLinear

/-- Enough room to spare for integral rounding and the conservative edit counts. -/
theorem join_parameters (m t : ℕ) (hm : 20000 ≤ m) (ht : t ≤ m) :
    let d := m / 20000
    let k := t + 4*d + 1
    let N := m + k
    0 < k ∧ 4*d + 3 ≤ m ∧ N / 60000 ≤ d ∧ 1070 * (6*d + 1) < m := by
  dsimp
  omega

/-- Integer thresholds from the explicit multiplicative TSP gap. -/
theorem gap_parameters (m nu A B : ℕ)
    (hm : m ≤ A) (hA : 4 * A ≤ 2137 * nu) (hB : 2139 * nu ≤ 4 * B) :
    A ≤ B ∧ m ≤ 1070 * (B-A) := by
  omega

/-- The two robust cases cannot overlap, even after radius rounding. -/
theorem radius_gap (m t nu A B : ℕ) (hm : 20000 ≤ m)
    (hmA : m ≤ A) (ht : t = A-m) (htm : t ≤ m)
    (hA : 4 * A ≤ 2137 * nu) (hB : 2139 * nu ≤ 4 * B) :
    let d := m / 20000
    let k := t + 4*d + 1
    let N := m + k
    0 < k ∧ 4*d + 3 ≤ m ∧ N/60000 ≤ d ∧ k + 2*d < B-m := by
  dsimp
  have h1 := join_parameters m t hm htm
  have h2 := gap_parameters m nu A B hmA hA hB
  dsimp at h1
  omega

#print axioms join_parameters
#print axioms gap_parameters
#print axioms radius_gap

end SidestepLinear
