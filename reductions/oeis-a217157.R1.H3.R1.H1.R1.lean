import OMAReductions.R_oeis_a217157_R1_H3_R1
-- Credit: @aniket-yamle
namespace OMA.R_oeis_a217157_R1_H3_R1_H1_R1
open OMA.S_oeis_a217157 (HasRepeatedDigit)
open OMA.R_oeis_a217157_R1_H3_R1 (digit_eq low_digit)

/-- The two even endings left in this step. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n % 1000 ∈ ([568,624] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

/-- The three odd endings left in this step. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → n % 1000 ∈ ([545,547,581] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k)

section

/-- A fixed pair of digit positions is controlled modulo a power of ten.
Factoring u out of the base multiplies the available modulus by u^k. -/
private theorem leaf (u v a k i : ℕ)
    (h : 1 ≤ k ∧ k ≤ 15 ∧ 10^(i+2) ∣ u^k*v ∧ 10^(i+1) ≤ (u * max a 1)^k ∧
      (u*a)^k / 10^i % 10 = (u*a)^k / 10^(i+1) % 10) :
    ∀ t : ℕ, 0 < u*(a+v*t) → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧
      HasRepeatedDigit ((u*(a+v*t))^k) := by
  intro t ht
  obtain ⟨h1, h15, hd, hl, he⟩ := h
  have hm : a+v*t ≡ a [MOD v] := by simp [Nat.ModEq]
  have hc : (u*(a+v*t))^k ≡ (u*a)^k [MOD 10^(i+2)] := by
    rw [mul_pow, mul_pow]
    exact ((hm.pow k).mul_left' (u^k)).of_dvd hd
  have pos : 0 < a+v*t := Nat.pos_of_mul_pos_left ht
  have lower : max a 1 ≤ a+v*t := by omega
  have len : i+1 < (Nat.digits 10 ((u*(a+v*t))^k)).length := by
    rw [Nat.lt_digits_length_iff (by decide)]
    exact hl.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ lower) _)
  refine ⟨k,h1,h15,i,len,?_⟩
  rw [digit_eq _ _ (by omega), digit_eq _ _ len,
    low_digit _ _ (i+2) i hc (by omega), low_digit _ _ (i+2) (i+1) hc (by omega)]
  exact he

private theorem split_progression (P : ℕ → Prop) (a v : ℕ)
    (left : ∀ t, P (a+(2*v)*t)) (right : ∀ t, P ((a+v)+(2*v)*t)) :
    ∀ t, P (a+v*t) := by
  intro t
  by_cases h : t%2 = 0
  · have he : t = 2*(t/2) := by omega
    have eq : a+v*t = a+(2*v)*(t/2) := by
      conv_lhs => rw [he]
      ring
    rw [eq]
    exact left _
  · have he : t = 2*(t/2)+1 := by omega
    have eq : a+v*t = (a+v)+(2*v)*(t/2) := by
      conv_lhs => rw [he]
      ring
    rw [eq]
    exact right _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem multiple_125 (n : ℕ) (hn : 0 < n) (hr : 125 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  let P := fun m : ℕ => 0 < 125*m → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((125*m)^k)
  have covers : ∀ t, P (0+1*t) :=
    split_progression P 0 1
      (split_progression P 0 2
        (leaf 125 4 0 1 0 (by decide +kernel))
        (leaf 125 4 2 2 0 (by decide +kernel)))
      (split_progression P 1 2
        (split_progression P 1 4
          (split_progression P 1 8
            (split_progression P 1 16
              (split_progression P 1 32
                (split_progression P 1 64
                  (leaf 125 128 1 11 5 (by decide +kernel))
                  (leaf 125 128 65 9 5 (by decide +kernel)))
                (split_progression P 33 64
                  (leaf 125 128 33 5 5 (by decide +kernel))
                  (leaf 125 128 97 3 5 (by decide +kernel))))
              (split_progression P 17 32
                (split_progression P 17 64
                  (split_progression P 17 128
                    (leaf 125 256 17 9 6 (by decide +kernel))
                    (split_progression P 145 256
                      (split_progression P 145 512
                        (split_progression P 145 1024
                          (leaf 125 2048 145 7 9 (by decide +kernel))
                          (leaf 125 2048 1169 15 9 (by decide +kernel)))
                        (split_progression P 657 1024
                          (leaf 125 2048 657 6 9 (by decide +kernel))
                          (leaf 125 2048 1681 6 9 (by decide +kernel))))
                      (split_progression P 401 512
                        (split_progression P 401 1024
                          (split_progression P 401 2048
                            (leaf 125 4096 401 7 10 (by decide +kernel))
                            (leaf 125 4096 2449 13 10 (by decide +kernel)))
                          (leaf 125 2048 1425 9 9 (by decide +kernel)))
                        (leaf 125 1024 913 9 8 (by decide +kernel)))))
                  (leaf 125 128 81 5 5 (by decide +kernel)))
                (split_progression P 49 64
                  (leaf 125 128 49 7 5 (by decide +kernel))
                  (leaf 125 128 113 14 5 (by decide +kernel)))))
            (split_progression P 9 16
              (split_progression P 9 32
                (split_progression P 9 64
                  (leaf 125 128 9 4 5 (by decide +kernel))
                  (leaf 125 128 73 3 5 (by decide +kernel)))
                (split_progression P 41 64
                  (leaf 125 128 41 4 5 (by decide +kernel))
                  (leaf 125 128 105 4 5 (by decide +kernel))))
              (split_progression P 25 32
                (split_progression P 25 64
                  (leaf 125 128 25 13 5 (by decide +kernel))
                  (leaf 125 128 89 11 5 (by decide +kernel)))
                (split_progression P 57 64
                  (leaf 125 128 57 7 5 (by decide +kernel))
                  (leaf 125 128 121 3 5 (by decide +kernel))))))
          (split_progression P 5 8
            (split_progression P 5 16
              (split_progression P 5 32
                (split_progression P 5 64
                  (leaf 125 128 5 9 5 (by decide +kernel))
                  (leaf 125 128 69 5 5 (by decide +kernel)))
                (split_progression P 37 64
                  (leaf 125 128 37 7 5 (by decide +kernel))
                  (leaf 125 128 101 3 5 (by decide +kernel))))
              (split_progression P 21 32
                (split_progression P 21 64
                  (split_progression P 21 128
                    (split_progression P 21 256
                      (leaf 125 512 21 5 7 (by decide +kernel))
                      (leaf 125 512 277 9 7 (by decide +kernel)))
                    (split_progression P 149 256
                      (leaf 125 512 149 7 7 (by decide +kernel))
                      (leaf 125 512 405 3 7 (by decide +kernel))))
                  (split_progression P 85 128
                    (split_progression P 85 256
                      (split_progression P 85 512
                        (leaf 125 1024 85 7 8 (by decide +kernel))
                        (leaf 125 1024 597 11 8 (by decide +kernel)))
                      (split_progression P 341 512
                        (leaf 125 1024 341 9 8 (by decide +kernel))
                        (leaf 125 1024 853 5 8 (by decide +kernel))))
                    (split_progression P 213 256
                      (split_progression P 213 512
                        (split_progression P 213 1024
                          (split_progression P 213 2048
                            (split_progression P 213 4096
                              (leaf 125 8192 213 8 11 (by decide +kernel))
                              (leaf 125 8192 4309 8 11 (by decide +kernel)))
                            (split_progression P 2261 4096
                              (leaf 125 8192 2261 6 11 (by decide +kernel))
                              (leaf 125 8192 6357 5 11 (by decide +kernel))))
                          (split_progression P 1237 2048
                            (leaf 125 4096 1237 5 10 (by decide +kernel))
                            (leaf 125 4096 3285 7 10 (by decide +kernel))))
                        (split_progression P 725 1024
                          (split_progression P 725 2048
                            (leaf 125 4096 725 6 10 (by decide +kernel))
                            (leaf 125 4096 2773 6 10 (by decide +kernel)))
                          (split_progression P 1749 2048
                            (leaf 125 4096 1749 10 10 (by decide +kernel))
                            (leaf 125 4096 3797 10 10 (by decide +kernel)))))
                      (split_progression P 469 512
                        (split_progression P 469 1024
                          (leaf 125 2048 469 11 9 (by decide +kernel))
                          (leaf 125 2048 1493 7 9 (by decide +kernel)))
                        (split_progression P 981 1024
                          (leaf 125 2048 981 9 9 (by decide +kernel))
                          (leaf 125 2048 2005 5 9 (by decide +kernel)))))))
                (split_progression P 53 64
                  (split_progression P 53 128
                    (leaf 125 256 53 9 6 (by decide +kernel))
                    (leaf 125 256 181 5 6 (by decide +kernel)))
                  (split_progression P 117 128
                    (leaf 125 256 117 7 6 (by decide +kernel))
                    (leaf 125 256 245 3 6 (by decide +kernel))))))
            (split_progression P 13 16
              (split_progression P 13 32
                (split_progression P 13 64
                  (leaf 125 128 13 9 5 (by decide +kernel))
                  (split_progression P 77 128
                    (leaf 125 256 77 3 6 (by decide +kernel))
                    (leaf 125 256 205 4 6 (by decide +kernel))))
                (split_progression P 45 64
                  (leaf 125 128 45 10 5 (by decide +kernel))
                  (leaf 125 128 109 5 5 (by decide +kernel))))
              (split_progression P 29 32
                (split_progression P 29 64
                  (leaf 125 128 29 14 5 (by decide +kernel))
                  (leaf 125 128 93 7 5 (by decide +kernel)))
                (split_progression P 61 64
                  (leaf 125 128 61 3 5 (by decide +kernel))
                  (leaf 125 128 125 6 5 (by decide +kernel)))))))
        (split_progression P 3 4
          (split_progression P 3 8
            (split_progression P 3 16
              (split_progression P 3 32
                (split_progression P 3 64
                  (leaf 125 128 3 6 5 (by decide +kernel))
                  (leaf 125 128 67 3 5 (by decide +kernel)))
                (split_progression P 35 64
                  (leaf 125 128 35 7 5 (by decide +kernel))
                  (leaf 125 128 99 14 5 (by decide +kernel))))
              (split_progression P 19 32
                (split_progression P 19 64
                  (leaf 125 128 19 5 5 (by decide +kernel))
                  (leaf 125 128 83 10 5 (by decide +kernel)))
                (split_progression P 51 64
                  (split_progression P 51 128
                    (leaf 125 256 51 4 6 (by decide +kernel))
                    (leaf 125 256 179 3 6 (by decide +kernel)))
                  (leaf 125 128 115 9 5 (by decide +kernel)))))
            (split_progression P 11 16
              (split_progression P 11 32
                (split_progression P 11 64
                  (split_progression P 11 128
                    (leaf 125 256 11 3 6 (by decide +kernel))
                    (leaf 125 256 139 7 6 (by decide +kernel)))
                  (split_progression P 75 128
                    (leaf 125 256 75 5 6 (by decide +kernel))
                    (leaf 125 256 203 9 6 (by decide +kernel))))
                (split_progression P 43 64
                  (split_progression P 43 128
                    (split_progression P 43 256
                      (split_progression P 43 512
                        (split_progression P 43 1024
                          (leaf 125 2048 43 5 9 (by decide +kernel))
                          (leaf 125 2048 1067 9 9 (by decide +kernel)))
                        (split_progression P 555 1024
                          (leaf 125 2048 555 7 9 (by decide +kernel))
                          (leaf 125 2048 1579 11 9 (by decide +kernel))))
                      (split_progression P 299 512
                        (split_progression P 299 1024
                          (split_progression P 299 2048
                            (leaf 125 4096 299 10 10 (by decide +kernel))
                            (leaf 125 4096 2347 10 10 (by decide +kernel)))
                          (split_progression P 1323 2048
                            (leaf 125 4096 1323 6 10 (by decide +kernel))
                            (leaf 125 4096 3371 6 10 (by decide +kernel))))
                        (split_progression P 811 1024
                          (split_progression P 811 2048
                            (leaf 125 4096 811 7 10 (by decide +kernel))
                            (leaf 125 4096 2859 5 10 (by decide +kernel)))
                          (split_progression P 1835 2048
                            (split_progression P 1835 4096
                              (leaf 125 8192 1835 5 11 (by decide +kernel))
                              (leaf 125 8192 5931 6 11 (by decide +kernel)))
                            (split_progression P 3883 4096
                              (leaf 125 8192 3883 8 11 (by decide +kernel))
                              (leaf 125 8192 7979 8 11 (by decide +kernel)))))))
                    (split_progression P 171 256
                      (split_progression P 171 512
                        (leaf 125 1024 171 5 8 (by decide +kernel))
                        (leaf 125 1024 683 9 8 (by decide +kernel)))
                      (split_progression P 427 512
                        (leaf 125 1024 427 11 8 (by decide +kernel))
                        (leaf 125 1024 939 7 8 (by decide +kernel)))))
                  (split_progression P 107 128
                    (split_progression P 107 256
                      (leaf 125 512 107 3 7 (by decide +kernel))
                      (leaf 125 512 363 7 7 (by decide +kernel)))
                    (split_progression P 235 256
                      (leaf 125 512 235 9 7 (by decide +kernel))
                      (leaf 125 512 491 5 7 (by decide +kernel))))))
              (split_progression P 27 32
                (split_progression P 27 64
                  (leaf 125 128 27 3 5 (by decide +kernel))
                  (leaf 125 128 91 7 5 (by decide +kernel)))
                (split_progression P 59 64
                  (leaf 125 128 59 5 5 (by decide +kernel))
                  (leaf 125 128 123 9 5 (by decide +kernel))))))
          (split_progression P 7 8
            (split_progression P 7 16
              (split_progression P 7 32
                (split_progression P 7 64
                  (leaf 125 128 7 3 5 (by decide +kernel))
                  (leaf 125 128 71 7 5 (by decide +kernel)))
                (split_progression P 39 64
                  (leaf 125 128 39 11 5 (by decide +kernel))
                  (leaf 125 128 103 13 5 (by decide +kernel))))
              (split_progression P 23 32
                (split_progression P 23 64
                  (leaf 125 128 23 4 5 (by decide +kernel))
                  (leaf 125 128 87 4 5 (by decide +kernel)))
                (split_progression P 55 64
                  (leaf 125 128 55 3 5 (by decide +kernel))
                  (leaf 125 128 119 4 5 (by decide +kernel)))))
            (split_progression P 15 16
              (split_progression P 15 32
                (split_progression P 15 64
                  (leaf 125 128 15 14 5 (by decide +kernel))
                  (leaf 125 128 79 7 5 (by decide +kernel)))
                (split_progression P 47 64
                  (leaf 125 128 47 5 5 (by decide +kernel))
                  (split_progression P 111 128
                    (split_progression P 111 256
                      (split_progression P 111 512
                        (leaf 125 1024 111 9 8 (by decide +kernel))
                        (split_progression P 623 1024
                          (leaf 125 2048 623 9 9 (by decide +kernel))
                          (split_progression P 1647 2048
                            (leaf 125 4096 1647 13 10 (by decide +kernel))
                            (leaf 125 4096 3695 7 10 (by decide +kernel)))))
                      (split_progression P 367 512
                        (split_progression P 367 1024
                          (leaf 125 2048 367 6 9 (by decide +kernel))
                          (leaf 125 2048 1391 6 9 (by decide +kernel)))
                        (split_progression P 879 1024
                          (leaf 125 2048 879 15 9 (by decide +kernel))
                          (leaf 125 2048 1903 7 9 (by decide +kernel)))))
                    (leaf 125 256 239 9 6 (by decide +kernel)))))
              (split_progression P 31 32
                (split_progression P 31 64
                  (leaf 125 128 31 3 5 (by decide +kernel))
                  (leaf 125 128 95 5 5 (by decide +kernel)))
                (split_progression P 63 64
                  (leaf 125 128 63 9 5 (by decide +kernel))
                  (leaf 125 128 127 11 5 (by decide +kernel))))))))
  have eq : n = 125*(0+1*(n/125)) := by omega
  rw [eq] at hn ⊢
  exact covers _ hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem ending_525 (n : ℕ) (hn : 0 < n) (hr : n % 1000 = 525) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  let P := fun m : ℕ => 0 < 25*m → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((25*m)^k)
  have covers : ∀ t, P (21+40*t) :=
    split_progression P 21 40
      (split_progression P 21 80
        (split_progression P 21 160
          (split_progression P 21 320
            (leaf 25 640 21 5 5 (by decide +kernel))
            (split_progression P 341 640
              (leaf 25 1280 341 9 6 (by decide +kernel))
              (split_progression P 981 1280
                (split_progression P 981 2560
                  (split_progression P 981 5120
                    (leaf 25 10240 981 9 9 (by decide +kernel))
                    (split_progression P 6101 10240
                      (leaf 25 20480 6101 7 10 (by decide +kernel))
                      (leaf 25 20480 16341 13 10 (by decide +kernel))))
                  (leaf 25 5120 3541 9 8 (by decide +kernel)))
                (split_progression P 2261 2560
                  (split_progression P 2261 5120
                    (leaf 25 10240 2261 6 9 (by decide +kernel))
                    (leaf 25 10240 7381 6 9 (by decide +kernel)))
                  (split_progression P 4821 5120
                    (leaf 25 10240 4821 7 9 (by decide +kernel))
                    (leaf 25 10240 9941 15 9 (by decide +kernel)))))))
          (split_progression P 181 320
            (leaf 25 640 181 3 5 (by decide +kernel))
            (leaf 25 640 501 7 5 (by decide +kernel))))
        (split_progression P 101 160
          (split_progression P 101 320
            (leaf 25 640 101 6 5 (by decide +kernel))
            (leaf 25 640 421 5 5 (by decide +kernel)))
          (split_progression P 261 320
            (leaf 25 640 261 11 5 (by decide +kernel))
            (leaf 25 640 581 9 5 (by decide +kernel)))))
      (split_progression P 61 80
        (split_progression P 61 160
          (split_progression P 61 320
            (leaf 25 640 61 11 5 (by decide +kernel))
            (leaf 25 640 381 13 5 (by decide +kernel)))
          (split_progression P 221 320
            (leaf 25 640 221 5 5 (by decide +kernel))
            (leaf 25 640 541 7 5 (by decide +kernel))))
        (split_progression P 141 160
          (split_progression P 141 320
            (leaf 25 640 141 4 5 (by decide +kernel))
            (leaf 25 640 461 4 5 (by decide +kernel)))
          (split_progression P 301 320
            (leaf 25 640 301 4 5 (by decide +kernel))
            (leaf 25 640 621 4 5 (by decide +kernel)))))
  have eq : n = 25*(21+40*(n/1000)) := by omega
  rw [eq] at hn ⊢
  exact covers _ hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem ending_575 (n : ℕ) (hn : 0 < n) (hr : n % 1000 = 575) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n^k) := by
  let P := fun m : ℕ => 0 < 25*m → ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((25*m)^k)
  have covers : ∀ t, P (23+40*t) :=
    split_progression P 23 40
      (split_progression P 23 80
        (split_progression P 23 160
          (split_progression P 23 320
            (split_progression P 23 640
              (split_progression P 23 1280
                (leaf 25 2560 23 11 7 (by decide +kernel))
                (leaf 25 2560 1303 7 7 (by decide +kernel)))
              (split_progression P 663 1280
                (leaf 25 2560 663 9 7 (by decide +kernel))
                (leaf 25 2560 1943 5 7 (by decide +kernel))))
            (split_progression P 343 640
              (split_progression P 343 1280
                (split_progression P 343 2560
                  (leaf 25 5120 343 9 8 (by decide +kernel))
                  (leaf 25 5120 2903 5 8 (by decide +kernel)))
                (split_progression P 1623 2560
                  (leaf 25 5120 1623 7 8 (by decide +kernel))
                  (leaf 25 5120 4183 11 8 (by decide +kernel))))
              (split_progression P 983 1280
                (split_progression P 983 2560
                  (split_progression P 983 5120
                    (split_progression P 983 10240
                      (split_progression P 983 20480
                        (leaf 25 40960 983 7 11 (by decide +kernel))
                        (leaf 25 40960 21463 8 11 (by decide +kernel)))
                      (split_progression P 11223 20480
                        (leaf 25 40960 11223 8 11 (by decide +kernel))
                        (leaf 25 40960 31703 8 11 (by decide +kernel))))
                    (split_progression P 6103 10240
                      (leaf 25 20480 6103 9 10 (by decide +kernel))
                      (leaf 25 20480 16343 7 10 (by decide +kernel))))
                  (split_progression P 3543 5120
                    (split_progression P 3543 10240
                      (leaf 25 20480 3543 10 10 (by decide +kernel))
                      (leaf 25 20480 13783 10 10 (by decide +kernel)))
                    (split_progression P 8663 10240
                      (leaf 25 20480 8663 6 10 (by decide +kernel))
                      (leaf 25 20480 18903 6 10 (by decide +kernel)))))
                (split_progression P 2263 2560
                  (split_progression P 2263 5120
                    (leaf 25 10240 2263 13 9 (by decide +kernel))
                    (leaf 25 10240 7383 9 9 (by decide +kernel)))
                  (split_progression P 4823 5120
                    (leaf 25 10240 4823 7 9 (by decide +kernel))
                    (leaf 25 10240 9943 11 9 (by decide +kernel)))))))
          (split_progression P 183 320
            (split_progression P 183 640
              (leaf 25 1280 183 7 6 (by decide +kernel))
              (leaf 25 1280 823 11 6 (by decide +kernel)))
            (split_progression P 503 640
              (leaf 25 1280 503 9 6 (by decide +kernel))
              (leaf 25 1280 1143 5 6 (by decide +kernel)))))
        (split_progression P 103 160
          (split_progression P 103 320
            (leaf 25 640 103 9 5 (by decide +kernel))
            (leaf 25 640 423 3 5 (by decide +kernel)))
          (split_progression P 263 320
            (leaf 25 640 263 11 5 (by decide +kernel))
            (leaf 25 640 583 7 5 (by decide +kernel)))))
      (split_progression P 63 80
        (split_progression P 63 160
          (split_progression P 63 320
            (leaf 25 640 63 9 5 (by decide +kernel))
            (split_progression P 383 640
              (leaf 25 1280 383 4 6 (by decide +kernel))
              (leaf 25 1280 1023 4 6 (by decide +kernel))))
          (split_progression P 223 320
            (leaf 25 640 223 3 5 (by decide +kernel))
            (leaf 25 640 543 10 5 (by decide +kernel))))
        (split_progression P 143 160
          (split_progression P 143 320
            (leaf 25 640 143 6 5 (by decide +kernel))
            (leaf 25 640 463 6 5 (by decide +kernel)))
          (split_progression P 303 320
            (leaf 25 640 303 7 5 (by decide +kernel))
            (leaf 25 640 623 14 5 (by decide +kernel)))))
  have eq : n = 25*(23+40*(n/1000)) := by omega
  rw [eq] at hn ⊢
  exact covers _ hn

end

theorem main : H1 → H2 → OMA.R_oeis_a217157_R1_H3_R1.H1 := by
  intro evenCase oddCase n hn h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h|h|h|h|h
  · exact ending_525 n (by omega) h
  · exact oddCase n hn (by simp [h])
  · exact oddCase n hn (by simp [h])
  · exact evenCase n hn (by simp [h])
  · exact ending_575 n (by omega) h
  · exact oddCase n hn (by simp [h])
  · exact evenCase n hn (by simp [h])
  · exact multiple_125 n (by omega) (by omega)
end OMA.R_oeis_a217157_R1_H3_R1_H1_R1
