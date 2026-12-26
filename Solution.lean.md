# Solution.lean

Lean source. `DiscoMath.singleton_route_blocked` is the kernel-checked sublemma kept under its own
identity; `DiscoMath.solution` is the frozen target, left as an explicit `sorry` because the question
remains open.

```lean
import Mathlib
open scoped BigOperators

namespace DiscoMath

/-- Costs of agents 0 and 1 (agent 2's costs are arbitrary in `singleton_route_blocked`). -/
def cost : Fin 3 → Fin 10 → ℕ :=
  ![![1, 151, 225, 10, 9, 167, 153, 152, 226, 567],
    ![1, 302, 287, 288, 2, 100, 79, 80, 258, 436],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Explicit ten-term bundle cost of agent `j`'s bundle as valued by `i`. -/
def tot (a : Fin 10 → Fin 3) (i j : Fin 3) : ℕ :=
  (if a 0 = j then cost i 0 else 0) + (if a 1 = j then cost i 1 else 0) +
  (if a 2 = j then cost i 2 else 0) + (if a 3 = j then cost i 3 else 0) +
  (if a 4 = j then cost i 4 else 0) + (if a 5 = j then cost i 5 else 0) +
  (if a 6 = j then cost i 6 else 0) + (if a 7 = j then cost i 7 else 0) +
  (if a 8 = j then cost i 8 else 0) + (if a 9 = j then cost i 9 else 0)

/-- Bundle cost of agent `i`'s own bundle after deleting chore `g`. -/
def totE (a : Fin 10 → Fin 3) (i : Fin 3) (g : Fin 10) : ℕ :=
  (if 0 ≠ g ∧ a 0 = i then cost i 0 else 0) + (if 1 ≠ g ∧ a 1 = i then cost i 1 else 0) +
  (if 2 ≠ g ∧ a 2 = i then cost i 2 else 0) + (if 3 ≠ g ∧ a 3 = i then cost i 3 else 0) +
  (if 4 ≠ g ∧ a 4 = i then cost i 4 else 0) + (if 5 ≠ g ∧ a 5 = i then cost i 5 else 0) +
  (if 6 ≠ g ∧ a 6 = i then cost i 6 else 0) + (if 7 ≠ g ∧ a 7 = i then cost i 7 else 0) +
  (if 8 ≠ g ∧ a 8 = i then cost i 8 else 0) + (if 9 ≠ g ∧ a 9 = i then cost i 9 else 0)

/-- Embedding of agents `{0, 1}` into the three agents. -/
def up (x : Fin 2) : Fin 3 := ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩

/-- The assignment giving chore `s` to agent 2 and chore `h ≠ s` to agent `b h ∈ {0, 1}`. -/
def asg (s : Fin 10) (b : Fin 10 → Fin 2) : Fin 10 → Fin 3 :=
  fun h => if h = s then 2 else up (b h)

/-- Exhaustive kernel check (cheap tuple enumeration, kernel-computable ten-term sums): for every chore
`s` and every split of the other nine chores between agents 0 and 1, one of agents 0, 1 rejects. -/
theorem pair_blocks (s : Fin 10) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Fin 2) :
    ∃ i : Fin 2, ∃ j : Fin 3, ∃ _h : up i ≠ j, ∃ g : Fin 10,
      asg s ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9] g = up i ∧
        totE (asg s ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9]) (up i) g >
          tot (asg s ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9]) (up i) j := by
  decide +kernel +revert

lemma expand (p : Fin 10 → Prop) [DecidablePred p] (f : Fin 10 → ℝ) :
    (∑ k : Fin 10, if p k then f k else 0) =
      (if p 0 then f 0 else 0) + (if p 1 then f 1 else 0) + (if p 2 then f 2 else 0) +
      (if p 3 then f 3 else 0) + (if p 4 then f 4 else 0) + (if p 5 then f 5 else 0) +
      (if p 6 then f 6 else 0) + (if p 7 then f 7 else 0) + (if p 8 then f 8 else 0) +
      (if p 9 then f 9 else 0) := by
  simp [Fin.sum_univ_succ, add_assoc]

lemma tot_eq (a : Fin 10 → Fin 3) (i j : Fin 3) :
    tot a i j = ∑ k : Fin 10, if a k = j then cost i k else 0 := by
  simp [tot, Fin.sum_univ_succ, add_assoc]

lemma totE_eq (a : Fin 10 → Fin 3) (i : Fin 3) (g : Fin 10) :
    totE a i g = ∑ k : Fin 10, if k ≠ g ∧ a k = i then cost i k else 0 := by
  simp [totE, Fin.sum_univ_succ, add_assoc]

lemma sum_filter (a : Fin 10 → Fin 3) (j : Fin 3) (f : Fin 10 → ℝ) :
    (∑ h ∈ Finset.univ.filter (fun h => a h = j), f h) = ∑ k : Fin 10, if a k = j then f k else 0 := by
  simp [Finset.sum_filter]

lemma sum_erase (a : Fin 10 → Fin 3) (i : Fin 3) (g : Fin 10) (f : Fin 10 → ℝ) :
    (∑ h ∈ (Finset.univ.filter (fun h => a h = i)).erase g, f h) =
      ∑ k : Fin 10, if k ≠ g ∧ a k = i then f k else 0 := by
  have hs : (Finset.univ.filter (fun h => a h = i)).erase g =
      Finset.univ.filter (fun k => k ∈ (Finset.univ.filter (fun h => a h = i)).erase g) := by
    ext k; simp
  rw [hs, Finset.sum_filter]
  simp [and_comm]

lemma cast_tot (a : Fin 10 → Fin 3) (i j : Fin 3) :
    ((tot a i j : ℕ) : ℝ) = ∑ k : Fin 10, if a k = j then ((cost i k : ℕ) : ℝ) else 0 := by
  rw [tot_eq, Nat.cast_sum]; simp

lemma cast_totE (a : Fin 10 → Fin 3) (i : Fin 3) (g : Fin 10) :
    ((totE a i g : ℕ) : ℝ) = ∑ k : Fin 10, if k ≠ g ∧ a k = i then ((cost i k : ℕ) : ℝ) else 0 := by
  rw [totE_eq, Nat.cast_sum]; simp

/-- **The singleton route is blocked at ten chores.** Give agent 2 the single chore `s` and every other
chore to agent 0 or 1 (the bits). For the costs `cost 0`, `cost 1` of agents 0 and 1 and *arbitrary*
nonnegative costs of agent 2, the resulting complete allocation is not EFX: agent 0 or agent 1 still
prefers a rival's bundle after deleting some owned chore. This rules out fixing agent 2 as the singleton recipient for these two cost rows. -/
theorem singleton_route_blocked (s : Fin 10) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Fin 2) :
    ∀ (c : Fin 3 → Fin 10 → ℝ), (∀ i g, 0 ≤ c i g) →
      (∀ g, c 0 g = (cost 0 g : ℝ)) → (∀ g, c 1 g = (cost 1 g : ℝ)) →
      ¬ ∀ (i j : Fin 3) (g : Fin 10), asg s ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9] g = i →
        (∑ h ∈ (Finset.univ.filter (fun h => asg s ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9] h = i)).erase g, c i h) ≤
          (∑ h ∈ Finset.univ.filter (fun h => asg s ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9] h = j), c i h) := by
  intro c hn h0 h1 h
  obtain ⟨i, j, hij, g, hg, hgt⟩ := pair_blocks s b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  -- the same failure inside the real-valued statement
  have key := h (up i) j g hg
  rw [sum_erase, sum_filter] at key
  have hall : ∀ i : Fin 2, ∀ k, c (up i) k = ((cost (up i) k : ℕ) : ℝ) := by
    rw [Fin.forall_fin_two]; exact ⟨h0, h1⟩
  have hci := hall i
  simp only [hci] at key
  rw [← cast_totE, ← cast_tot] at key
  have hle := Nat.cast_le.mp key
  omega

/-- **Unresolved obligation (the frozen target).** The statement below is exactly the frozen
proposition. It is *not* proved in this run; the `sorry` is deliberate and marks the open task.
See `floor-four-conjecture.md` for the proposed next step. -/
theorem solution :
    ∀ (c : Fin 3 → Fin 10 → ℝ), (∀ i g, 0 ≤ c i g) →
      ∃ (a : Fin 10 → Fin 3), ∀ (i j : Fin 3) (g : Fin 10), a g = i →
        (∑ h ∈ (Finset.univ.filter (fun h => a h = i)).erase g, c i h) ≤
          (∑ h ∈ Finset.univ.filter (fun h => a h = j), c i h) := by
  sorry

end DiscoMath
```
