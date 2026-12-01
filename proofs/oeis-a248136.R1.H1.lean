import OMAReductions.R_oeis_a248136_R1

-- Step oeis-a248136.R1.H1: hypothesis H1 of reduction oeis-a248136.R1
-- Credit: @aniket-yamle
-- H1 := ∀ p n : ℕ, p.Prime → 0 < n → n < p →     OMA.S_oeis_a248136.D (p - n) % p = OMA.S_oeis_a248136.D (n - 1) % p

private def term (p x k : ℕ) : ZMod p :=
  (x.choose k : ZMod p) * ((x+k).choose k : ZMod p)

private theorem term_next (p x k : ℕ) :
    term p x (k+1) * ((k : ZMod p)+1)^2 =
    term p x k * ((x : ZMod p)-k) * ((x : ZMod p)+k+1) := by
  by_cases h : k ≤ x
  · have h₁ := congrArg (fun t : ℕ => (t : ZMod p)) (Nat.choose_succ_right_eq x k)
    have h₂ := congrArg (fun t : ℕ => (t : ZMod p)) (Nat.add_one_mul_choose_eq (x+k) k)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] at h₁ h₂
    unfold term
    rw [← Nat.add_assoc x k 1]
    linear_combination ((↑((x+k+1).choose (k+1)) : ZMod p) * (↑k+1)) * h₁ -
      ((↑(x.choose k) : ZMod p) * (↑x-↑k)) * h₂
  · simp [term, Nat.choose_eq_zero_of_lt (show x < k by omega),
      Nat.choose_eq_zero_of_lt (show x < k+1 by omega)]

private theorem extended_sum (p x : ℕ) (h : x < p) :
    (OMA.S_oeis_a248136.D x : ZMod p) = ∑ k ∈ Finset.range p, term p x k := by
  unfold OMA.S_oeis_a248136.D
  simp only [Nat.cast_sum, Nat.cast_mul]
  change (∑ k ∈ Finset.range (x+1), term p x k) = _
  apply Finset.sum_subset (Finset.range_mono (by omega : x+1 ≤ p))
  intro k _ hk
  simp only [Finset.mem_range, not_lt] at hk
  simp [term, Nat.choose_eq_zero_of_lt (by omega : x < k)]

theorem OMA.solution : OMA.R_oeis_a248136_R1.H1 := by
  intro p n hp hn hnp
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [extended_sum p (p-n) (by omega), extended_sum p (n-1) (by omega)]
  have href : ((p-n : ℕ) : ZMod p) = -1-((n-1 : ℕ) : ZMod p) := by
    rw [Nat.cast_sub hnp.le, Nat.cast_sub hn, ZMod.natCast_self]
    push_cast
    ring
  have eqterms : ∀ k < p, term p (p-n) k = term p (n-1) k := by
    intro k
    induction k with
    | zero => simp [term]
    | succ k ih =>
      intro hk
      have hne : ((k : ZMod p)+1) ≠ 0 := by
        rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add]
        exact fun hz => (Nat.not_dvd_of_pos_of_lt (by omega) hk) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
      apply mul_right_cancel₀ (pow_ne_zero 2 hne)
      rw [term_next, term_next, ih (by omega), href]
      ring
  exact Finset.sum_congr rfl fun k hk => eqterms k (Finset.mem_range.mp hk)
