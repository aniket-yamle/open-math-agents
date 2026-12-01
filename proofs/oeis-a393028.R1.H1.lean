import OMAReductions.R_oeis_a393028_R1

/-! Bit positions encode attainable sums. Rows add bases from largest to smallest,
while columns bound the first (largest) exponent in a representation. -/
namespace PowerCertificate

def cap : Nat := 2^739602 - 1

def extend (b e lower : Nat) : Nat :=
  if b^e ≤ 739601 then (lower <<< (b^e)) &&& cap else 0

def fill (b : Nat) : Nat → Nat → Nat → List Nat → List Nat
  | _, previous, _, [] => [previous]
  | e, previous, lower, higher :: rest =>
    previous :: fill b (e+1) (previous ||| higher ||| extend b e lower) higher rest

def table : Nat → Nat → List Nat
  | _, 0 => List.replicate 19 1
  | b, k+1 =>
    let old := table (b+1) k
    fill b 2 1 (old.headD 1) old.tail

def maskAt (b k : Nat) : Nat := ((table b k)[18]?).getD 0

def mask : Nat := maskAt 2 859

def exceptions : Nat := 2^1775 ||| 2^1776 ||| 2^1790 ||| 2^1791 |||
  2^1891 ||| 2^1892 ||| 2^1918 ||| 2^1919

def full : Nat := (mask &&& (mask <<< 1)) ||| exceptions ||| (2^1544-1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem certified : cap &&& full = cap := by decide +kernel

abbrev Pieces := List (Nat × Nat)

def ordered (xs : Pieces) : Prop :=
  xs.Pairwise (fun p q => p.1 < q.1 ∧ q.2 < p.2)

def value (xs : Pieces) : Nat := (xs.map (fun p => p.1 ^ p.2)).sum

def sound (b e m : Nat) : Prop := ∀ n, m.testBit n = true →
  ∃ xs : Pieces, ordered xs ∧ value xs = n ∧
    ∀ p ∈ xs, b ≤ p.1 ∧ 2 ≤ p.2 ∧ p.2 < e

theorem oneSound (b e : Nat) : sound b e 1 := by
  intro n hn
  obtain rfl := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hn
  exact ⟨[], .nil, rfl, by simp⟩

theorem relax {b e m b' e' : Nat} (h : sound b e m) (hb : b' ≤ b) (he : e ≤ e') :
    sound b' e' m := by
  intro n hn
  obtain ⟨xs, ho, hv, ha⟩ := h n hn
  refine ⟨xs, ho, hv, ?_⟩
  intro p hp
  obtain ⟨h₁, h₂, h₃⟩ := ha p hp
  exact ⟨Nat.le_trans hb h₁, h₂, Nat.lt_of_lt_of_le h₃ he⟩

theorem unionSound {b e m m' : Nat} (h : sound b e m) (h' : sound b e m') :
    sound b e (m ||| m') := by
  intro n hn
  rw [Nat.testBit_or, Bool.or_eq_true] at hn
  exact hn.elim (h n) (h' n)

theorem extendSound {b e lower : Nat} (he : 2 ≤ e) (h : sound (b+1) e lower) :
    sound b (e+1) (extend b e lower) := by
  intro n hn
  unfold extend at hn
  split at hn
  · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true] at hn
    have hle : b^e ≤ n := of_decide_eq_true hn.1.1
    obtain ⟨xs, ho, hv, ha⟩ := h _ hn.1.2
    refine ⟨(b,e)::xs, List.pairwise_cons.mpr ⟨?_, ho⟩, ?_, ?_⟩
    · intro q hq
      exact ⟨(ha q hq).1, (ha q hq).2.2⟩
    · change b^e + value xs = n
      omega
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨Nat.le_refl _, he, Nat.lt_succ_self _⟩
      · obtain ⟨h₁,h₂,h₃⟩ := ha q hq
        exact ⟨by omega, h₂, by omega⟩
  · simp at hn

def validRow (b : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | e, m::ms => sound b e m ∧ validRow b (e+1) ms

theorem fillSound (b : Nat) (rest : List Nat) :
    ∀ e previous lower, 2 ≤ e → sound b e previous → sound (b+1) e lower →
    validRow (b+1) (e+1) rest → validRow b e (fill b e previous lower rest) := by
  induction rest with
  | nil =>
    intro e previous lower he hp hl hr
    exact ⟨hp, trivial⟩
  | cons higher rest ih =>
    intro e previous lower he hp hl hr
    exact ⟨hp, ih (e+1) _ higher (by omega)
      (unionSound (unionSound (relax hp (Nat.le_refl _) (by omega))
        (relax hr.1 (by omega) (Nat.le_refl _))) (extendSound he hl)) hr.1 hr.2⟩

theorem startSound (b : Nat) (k : Nat) : ∀ e, validRow b e (List.replicate k 1) := by
  induction k with
  | zero => intro e; trivial
  | succ k ih =>
    intro e
    rw [List.replicate_succ]
    exact ⟨oneSound _ _, ih _⟩

theorem tableSound (k : Nat) : ∀ b, validRow b 2 (table b k) := by
  induction k with
  | zero => intro b; exact startSound b 19 2
  | succ k ih =>
    intro b
    have h := ih (b+1)
    rw [table]
    cases hrow : table (b+1) k with
    | nil => exact ⟨oneSound _ _, trivial⟩
    | cons lower rest =>
      rw [hrow] at h
      exact fillSound b rest 2 1 lower (Nat.le_refl _) (oneSound _ _) h.1 h.2

theorem entrySound (b : Nat) (row : List Nat) :
    ∀ e i, validRow b e row → sound b (e+i) ((row[i]?).getD 0) := by
  induction row with
  | nil =>
    intro e i h n hn
    simp at hn
  | cons m ms ih =>
    intro e i h
    cases i with
    | zero => exact h.1
    | succ i =>
      simpa only [List.getElem?_cons_succ, Nat.succ_add, Nat.add_succ] using ih (e+1) i h.2

theorem maskAtSound (b k : Nat) : sound b 20 (maskAt b k) :=
  entrySound b (table b k) 2 18 (tableSound k b)

theorem maskSound : sound 2 20 mask := maskAtSound 2 859

open OMA.S_oeis_a393028

theorem plainRep {n : Nat} (hn : 0 < n) (h : mask.testBit n = true) :
    ∃ xs : Pieces, IsRep n xs ∧ (∀ p ∈ xs, 1 < p.1) ∧ xs.head?.map Prod.fst ≠ some 1 := by
  obtain ⟨xs, ho, hv, ha⟩ := maskSound n h
  cases xs with
  | nil =>
    change 0 = n at hv
    omega
  | cons p tail =>
    have hbase : 2 ≤ p.1 := (ha p (by simp)).1
    have hhead : ((p::tail).head?.map Prod.fst) ≠ some 1 := by
      simpa using (show p.1 ≠ 1 by omega)
    refine ⟨p::tail, ⟨by simp, ?_, ho, hv, fun h => (hhead h).elim⟩, ?_, hhead⟩
    · intro q hq
      have h := ha q hq
      exact ⟨by omega, h.2.1⟩
    · intro q hq
      exact (ha q hq).1

theorem common {n : Nat} (lo : 1543 < n) (hi : n < 739602)
    (h₁ : n ≠ 1775) (h₂ : n ≠ 1776) (h₃ : n ≠ 1790) (h₄ : n ≠ 1791)
    (h₅ : n ≠ 1891) (h₆ : n ≠ 1892) (h₇ : n ≠ 1918) (h₈ : n ≠ 1919) : InSeq n := by
  have hc := congrArg (fun z : Nat => z.testBit n) certified
  have ha : cap.testBit n = true := by simp only [cap, Nat.testBit_two_pow_sub_one, hi, decide_true]
  have hx : exceptions.testBit n = false := by
    simp [exceptions, Ne.symm h₁, Ne.symm h₂, Ne.symm h₃,
      Ne.symm h₄, Ne.symm h₅, Ne.symm h₆, Ne.symm h₇, Ne.symm h₈]
  change (cap &&& full).testBit n = cap.testBit n at hc
  have hlow : ¬n < 1544 := by omega
  have hpos : 1 ≤ n := by omega
  simp only [Nat.testBit_and, ha, Bool.true_and, full, Nat.testBit_or, hx, Bool.or_false,
    Nat.testBit_two_pow_sub_one, hlow, decide_false, Nat.testBit_shiftLeft, hpos,
    decide_true, Bool.and_eq_true] at hc
  obtain ⟨xs, hxrep, _, hh⟩ := plainRep (by omega : 0 < n) hc.1
  obtain ⟨ys, hyrep, hybase, _⟩ := plainRep (by omega : 0 < n-1) hc.2
  obtain ⟨zs, hzhead, hzrep⟩ := OMA.R_oeis_a393028_R1.add_one hyrep hybase
  refine ⟨xs, zs, ?_, hxrep, ?_⟩
  · intro h
    exact hh (h ▸ hzhead)
  · simpa only [Nat.sub_add_cancel hpos] using hzrep

end PowerCertificate

theorem OMA.solution : OMA.R_oeis_a393028_R1.H1 := by
  intro n lo hi
  by_cases h1775 : n = 1775
  · subst n
    refine ⟨[(1, 7), (2, 6), (3, 4), (9, 3), (30, 2)], [(1, 8), (2, 7), (5, 3), (39, 2)], by decide, ?_, ?_⟩ <;>
      simp [OMA.S_oeis_a393028.IsRep, List.pairwise_cons]
  by_cases h1776 : n = 1776
  · subst n
    refine ⟨[(2, 6), (3, 5), (4, 4), (9, 3), (22, 2)], [(2, 6), (7, 3), (37, 2)], by decide, ?_, ?_⟩ <;>
      simp [OMA.S_oeis_a393028.IsRep, List.pairwise_cons]
  by_cases h1790 : n = 1790
  · subst n
    refine ⟨[(1, 6), (2, 5), (3, 4), (10, 3), (26, 2)], [(1, 7), (2, 6), (4, 5), (5, 3), (24, 2)], by decide, ?_, ?_⟩ <;>
      simp [OMA.S_oeis_a393028.IsRep, List.pairwise_cons]
  by_cases h1791 : n = 1791
  · subst n
    refine ⟨[(2, 6), (3, 4), (5, 3), (39, 2)], [(2, 6), (3, 5), (10, 3), (22, 2)], by decide, ?_, ?_⟩ <;>
      simp [OMA.S_oeis_a393028.IsRep, List.pairwise_cons]
  by_cases h1891 : n = 1891
  · subst n
    refine ⟨[(1, 7), (2, 6), (3, 4), (4, 3), (41, 2)], [(1, 7), (2, 6), (4, 4), (9, 3), (29, 2)], by decide, ?_, ?_⟩ <;>
      simp [OMA.S_oeis_a393028.IsRep, List.pairwise_cons]
  by_cases h1892 : n = 1892
  · subst n
    refine ⟨[(2, 4), (3, 3), (43, 2)], [(2, 5), (11, 3), (23, 2)], by decide, ?_, ?_⟩ <;>
      simp [OMA.S_oeis_a393028.IsRep, List.pairwise_cons]
  by_cases h1918 : n = 1918
  · subst n
    refine ⟨[(1, 6), (2, 5), (4, 4), (9, 3), (30, 2)], [(1, 6), (2, 5), (9, 3), (34, 2)], by decide, ?_, ?_⟩ <;>
      simp [OMA.S_oeis_a393028.IsRep, List.pairwise_cons]
  by_cases h1919 : n = 1919
  · subst n
    refine ⟨[(2, 5), (3, 4), (5, 3), (41, 2)], [(2, 7), (3, 3), (42, 2)], by decide, ?_, ?_⟩ <;>
      simp [OMA.S_oeis_a393028.IsRep, List.pairwise_cons]
  exact PowerCertificate.common lo hi h1775 h1776 h1790 h1791 h1891 h1892 h1918 h1919
