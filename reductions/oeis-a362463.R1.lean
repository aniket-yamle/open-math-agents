import OMAStatements.S_oeis_a362463

-- Credit: @aniket-yamle
-- OEIS A362463 prepends 1 to the primes. Columns 1, 2, and 3 below
-- are columns 0, 1, and 2 of the ordinary prime difference array.
namespace OMA.R_oeis_a362463_R1
open OMA.S_oeis_a362463

/-- If the second prime-array entry vanishes, the next entry is at most two. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → row k 2 = 0 → row k 3 ≤ 2

/-- If the second prime-array entry is two, the next entry is at most four. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → row k 2 = 2 → row k 3 ≤ 4

section

private theorem parity_sub (a b : ℕ) :
    (Int.natAbs ((a : ℤ) - b)) % 2 = (a+b)%2 := by
  rcases le_total a b with h|h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h]
    omega
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h]
    omega

private theorem later_prime_odd (n : ℕ) : (Nat.nth Nat.Prime (n+1)) % 2 = 1 := by
  have hb := Nat.add_two_le_nth_prime (n+1)
  obtain ⟨j,hj⟩ := (Nat.prime_nth_prime (n+1)).odd_of_ne_two (by omega)
  omega


private theorem tail_even (k n : ℕ) : row (k+1) (n+2) % 2 = 0 := by
  induction k generalizing n with
  | zero =>
    simp only [row, p, parity_sub]
    rw [Nat.add_mod, later_prime_odd, later_prime_odd]
  | succ k ih =>
    rw [row, parity_sub, Nat.add_mod, ih (n+1), ih n]

private theorem stable (hz : H1) (ht : H2) (k : ℕ) :
    row (k+1) 1 = 1 ∧ row (k+1) 2 ≤ 2 := by
  induction k with
  | zero =>
    norm_num [row, p, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five]
  | succ k ih =>
    obtain ⟨h1,h2⟩ := ih
    have e2 := tail_even k 0
    have e3 := tail_even k 1
    change row (k+1) 2 % 2 = 0 at e2
    change row (k+1) 3 % 2 = 0 at e3
    change Int.natAbs ((row (k+1) 2 : ℤ) - row (k+1) 1) = 1 ∧
      Int.natAbs ((row (k+1) 3 : ℤ) - row (k+1) 2) ≤ 2
    have hb : row (k+1) 2 = 0 ∨ row (k+1) 2 = 2 := by omega
    rcases hb with hb|hb
    · have bound := hz _ (by omega) hb
      have hc : row (k+1) 3 = 0 ∨ row (k+1) 3 = 2 := by omega
      rcases hc with hc|hc <;> norm_num [hc,hb,h1]
    · have bound := ht _ (by omega) hb
      have hc : row (k+1) 3 = 0 ∨ row (k+1) 3 = 2 ∨ row (k+1) 3 = 4 := by omega
      rcases hc with hc|hc|hc <;> norm_num [hc,hb,h1]

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362463.main := by
  intro hz ht k
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simp [row,p,Nat.nth_prime_zero_eq_two]
    | succ k =>
      rw [row, (stable hz ht k).1, ih]
      by_cases hodd : (k+1)%2 = 1
      · have he : (k+1+1)%2 ≠ 1 := by omega
        simp [hodd, he]
      · have he : (k+1+1)%2 = 1 := by omega
        simp [hodd, he]

/-- The two bounds are also necessary. Each entry is bounded by the sum
of the entry immediately to its left and that entry in the next row. -/
theorem exact_criterion : (type_of% @OMA.S_oeis_a362463.main) ↔ H1 ∧ H2 := by
  refine ⟨?_, fun h => main h.1 h.2⟩
  intro pattern
  have firstPrime : ∀ k : ℕ, 0 < k → row k 1 = 1 := by
    intro k hk
    have step := pattern (k+1)
    rw [row, pattern k] at step
    by_cases hodd : k % 2 = 1
    · have he : ¬ ((k+1 = 0) ∨ (k+1)%2 = 1) := by omega
      rw [if_pos (Or.inr hodd), if_neg he] at step
      have hz := Int.natAbs_eq_zero.mp step
      change (row k 1 : ℤ) - 1 = 0 at hz
      omega
    · have he : (k+1)%2 = 1 := by omega
      simpa [Nat.ne_of_gt hk, hodd, he] using step
  have neighbor (k i : ℕ) : row k (i+1) ≤ row k i + row (k+1) i := by
    rw [row]
    rcases le_total (row k i) (row k (i+1)) with h|h
    · rw [Int.natAbs_natCast_sub_natCast_of_ge h]
      omega
    · omega
  have second (k : ℕ) (hk : 0 < k) : row k 2 ≤ 2 := by
    have hb := neighbor k 1
    rw [firstPrime k hk, firstPrime (k+1) (by omega)] at hb
    exact hb
  constructor <;> intro k hk h
  · have hb : row k 3 ≤ row k 2 + row (k+1) 2 := neighbor k 2
    have hn := second (k+1) (by omega)
    omega
  · have hb : row k 3 ≤ row k 2 + row (k+1) 2 := neighbor k 2
    have hn := second (k+1) (by omega)
    omega

end OMA.R_oeis_a362463_R1
