import OMAReductions.R_oeis_a294730_R1

-- Step oeis-a294730.R1.H1: hypothesis H1 of reduction oeis-a294730.R1
-- Credit: @aniket-yamle
-- H1 := ∀ m n : ℕ, 0 < m → 6 ∣ m → n.Prime →     m.divisors.card = 2*n → m = 3*2^(n-1) ∨ m = 2*3^(n-1)

private theorem force_pair {a b n : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hn : n.Prime) (h : a*b = 2*n) :
    (a = n ∧ b = 2) ∨ (a = 2 ∧ b = n) := by
  have key (x y : ℕ) (hy : 2 ≤ y) (he : x*y = 2*n) (hd : n ∣ x) :
      x = n ∧ y = 2 := by
    obtain ⟨j, rfl⟩ := hd
    have hj : j*y = 2 := Nat.eq_of_mul_eq_mul_left hn.pos (by nlinarith only [he])
    have hjpos : 0 < j := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hj
    have hj1 : j = 1 := by nlinarith only [hj, hy, hjpos, Nat.mul_le_mul_left j hy]
    simp_all
  have hd : n ∣ a*b := h ▸ dvd_mul_left n 2
  rcases hn.dvd_mul.mp hd with h' | h'
  · exact Or.inl (key a b hb h h')
  · exact Or.inr (key b a ha (by simpa [Nat.mul_comm] using h) h').symm

private theorem prime_power_card {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p ^ a).divisors.card = a + 1 := by
  simp [Nat.divisors_prime_pow hp]

theorem OMA.solution : OMA.R_oeis_a294730_R1.H1 := by
  intro m n hm h6 hn hc
  obtain ⟨a, u, h2, hu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 2 (by decide)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu; omega
  obtain ⟨b, v, h3, hv⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu0 3 (by decide)
  have ha : 0 < a := by
    by_contra! h
    have : 2 ∣ m := dvd_trans (by decide : 2 ∣ 6) h6
    exact h2 (by simpa [hu, show a = 0 by omega] using this)
  have h3u : 3 ∣ u := by
    have hd : 3 ∣ 2^a*u := hu ▸ dvd_trans (by decide : 3 ∣ 6) h6
    exact ((show Nat.Coprime 3 (2^a) from (by decide : Nat.Coprime 3 2).pow_right a)).dvd_of_dvd_mul_left hd
  have hb : 0 < b := by
    by_contra! h
    simp_all
  have hv0 : v ≠ 0 := by rintro rfl; simp_all
  have hvpos : 0 < v.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hv0⟩
  rw [hu, ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left a).card_divisors_mul,
      hv, ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left b).card_divisors_mul,
      prime_power_card Nat.prime_two, prime_power_card Nat.prime_three] at hc
  have hbc : b+1 ≤ (b+1)*v.divisors.card := by
    simpa using Nat.mul_le_mul_left (b+1) (show 1 ≤ v.divisors.card from hvpos)
  rcases force_pair (by omega : 2 ≤ a+1) (by omega : 2 ≤ (b+1)*v.divisors.card) hn hc with h | h
  · obtain ⟨ha', he⟩ := h
    have hb' : b = 1 := by omega
    have hvc : v.divisors.card = 1 := by subst b; omega
    have hv' := (Nat.divisors_card_eq_one_iff v).mp hvc
    have ha'' : a = n-1 := by omega
    simp [hu, hv, hv', hb', ha'', Nat.mul_comm]
  · obtain ⟨ha', he⟩ := h
    have hd : b+1 ∣ n := ⟨_, he.symm⟩
    have hb' := (Nat.dvd_prime hn).mp hd
    have hb'' : b+1 = n := by omega
    have hvc : v.divisors.card = 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < b+1) (by simpa using he.trans hb''.symm)
    have hv' := (Nat.divisors_card_eq_one_iff v).mp hvc
    have ha'' : a = 1 := by omega
    have hb''' : b = n-1 := by omega
    simp [hu, hv, hv', ha'', hb''']
