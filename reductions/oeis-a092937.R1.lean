import OMAStatements.S_oeis_a092937

-- Credit: @aniket-yamle
namespace OMA.R_oeis_a092937_R1
open Filter OMA.S_oeis_a092937

/-- Eventually every positive even gap coprime to three loses the frequency
comparison, allowing a tie only when the competing gap is smaller. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 0 < d → 2 ∣ d → ¬ 3 ∣ d →
    ∃ e, gapFrequency n d < gapFrequency n e ∨
      (gapFrequency n d = gapFrequency n e ∧ e < d)

/-- Each fixed positive multiple of six is eventually beaten in frequency or on the tie rule. -/
def H2 : Prop := ∀ d : ℕ, 0 < d → 2 ∣ d → 3 ∣ d → ∀ᶠ n : ℕ in atTop,
    ∃ e, gapFrequency n d < gapFrequency n e ∨
      (gapFrequency n d = gapFrequency n e ∧ e < d)

/-- At each cutoff the frequency has a maximum, with a unique smallest winner. -/
theorem existsUnique_winner (n : ℕ) : ∃! d, IsMostFrequent n d := by
  classical
  let B := (Finset.Icc 2 (10 ^ n / 2)).card
  have bound (e : ℕ) : gapFrequency n e ≤ B := Finset.card_filter_le ..
  let scores := (Finset.range (B + 1)).filter fun s => ∃ e, gapFrequency n e = s
  have mem (e : ℕ) : gapFrequency n e ∈ scores :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bound e)), e, rfl⟩
  obtain ⟨m, hm, hmax⟩ := scores.exists_max_image id ⟨_, mem 0⟩
  have hit : ∃ e, gapFrequency n e = m := (Finset.mem_filter.mp hm).2
  have hwin : IsMostFrequent n (Nat.find hit) := by
    constructor
    · intro e
      rw [Nat.find_spec hit]
      exact hmax _ (mem e)
    · intro e he
      exact Nat.find_min' hit (he.trans (Nat.find_spec hit))
  refine ⟨_, hwin, ?_⟩
  intro d hd
  have he := le_antisymm (hwin.1 d) (hd.1 _)
  exact le_antisymm (hd.2 _ he.symm) (hwin.2 d he)

/-- Every observed gap above the even integer 2 is positive and even. -/
theorem gap_pos_even (m : ℕ) (hm : 4 ≤ m) :
    0 < surroundingPrimeGap m ∧ 2 ∣ surroundingPrimeGap m := by
  let L := {p : ℕ | p < m ∧ p.Prime}
  let U := {p : ℕ | m < p ∧ p.Prime}
  have h3 : 3 ∈ L := ⟨by omega, Nat.prime_three⟩
  have hb : BddAbove L := ⟨m, fun _ h => h.1.le⟩
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (m+1)
  have hu : m < sInf U ∧ (sInf U).Prime :=
    Nat.sInf_mem (s := U) ⟨q, hq, hp⟩
  have hl : sSup L < m ∧ (sSup L).Prime := Nat.sSup_mem ⟨3,h3⟩ hb
  have hlow : 3 ≤ sSup L := le_csSup hb h3
  obtain ⟨a, ha⟩ := hl.2.odd_of_ne_two (by omega)
  obtain ⟨b, hbb⟩ := hu.2.odd_of_ne_two (by omega)
  change 0 < sInf U - sSup L ∧ 2 ∣ sInf U - sSup L
  exact ⟨by omega, ⟨b-a, by omega⟩⟩

theorem winner_pos_even (n d : ℕ) (hn : 0 < n) (hd : IsMostFrequent n d) :
    0 < d ∧ 2 ∣ d := by
  classical
  have hten : 10^1 ≤ 10^n := Nat.pow_le_pow_right (by decide) hn
  have h2 : 2 ∈ Finset.Icc 2 (10^n/2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hpos : 0 < gapFrequency n (surroundingPrimeGap 4) :=
    Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨h2, rfl⟩⟩
  have hfreq := lt_of_lt_of_le hpos (hd.1 _)
  unfold gapFrequency at hfreq
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hfreq
  obtain ⟨hi, rfl⟩ := Finset.mem_filter.mp hk
  have hmin := (Finset.mem_Icc.mp hi).1
  exact gap_pos_even _ (by omega)


private theorem cannot_lose {n d : ℕ} (h : IsMostFrequent n d) :
    ¬ ∃ e, gapFrequency n d < gapFrequency n e ∨
      (gapFrequency n d = gapFrequency n e ∧ e < d) := by
  rintro ⟨e, he | ⟨he, hlt⟩⟩
  · exact (h.1 e).not_gt he
  · exact (h.2 e he.symm).not_gt hlt

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a092937.main := by
  intro h₁ h₂
  classical
  let a := fun n => (existsUnique_winner n).exists.choose
  have win (n : ℕ) : IsMostFrequent n (a n) := (existsUnique_winner n).exists.choose_spec
  have pos : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  have six : ∀ᶠ n in atTop, 6 ∣ a n := by
    filter_upwards [h₁, pos] with n h hn
    obtain ⟨hd, he⟩ := winner_pos_even n _ hn (win n)
    have ht : 3 ∣ a n := by
      by_contra hbad
      exact cannot_lose (win n) (h _ hd he hbad)
    omega
  refine ⟨a, fun n _ => win n, six, tendsto_atTop.mpr ?_⟩
  intro b
  have skip (d : ℕ) : ∀ᶠ n : ℕ in atTop, a n ≠ d := by
    by_cases good : 0 < d ∧ 2 ∣ d ∧ 3 ∣ d
    · filter_upwards [h₂ d good.1 good.2.1 good.2.2] with n h eq
      exact cannot_lose (eq ▸ win n) h
    · filter_upwards [six, pos] with n h hn eq
      have hp := (winner_pos_even n _ hn (win n)).1
      subst d
      omega
  have allskip : ∀ᶠ n in atTop, ∀ d ∈ Finset.range b, a n ≠ d :=
    ((Finset.range b).eventually_all).mpr (fun d _ => skip d)
  filter_upwards [allskip] with n h
  by_contra! hlt
  exact h _ (Finset.mem_range.mpr hlt) rfl

end OMA.R_oeis_a092937_R1
