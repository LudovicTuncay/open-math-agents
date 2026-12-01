import OMAReductions.R_mo_239499_R2_H1_R1

-- Credit: @LudovicTuncay
namespace OMA.MO239499Bound


/-- An odd square at distance four from a product of odd primes forces the half-gcd to be
twice an odd integer. -/
theorem half_gcd_mod_four {p q k n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hbig : 73 < p) (hle : p ≤ q) (hk : Nat.gcd ((p-1)/2) ((q-1)/2) = k)
    (hn : n % 2 = 1) (he : p*q = 4+n^2) : k % 4 = 2 := by
  have hs : IsSquare (-1 : ZMod (p*q)) :=
    ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime (x := 2) (y := n) he
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hn))
  have prime_mod {r : ℕ} (hr : r.Prime) (hr2 : 2 < r) (hd : r ∣ p*q) : r % 4 = 1 := by
    let : Fact r.Prime := ⟨hr⟩
    have h3 := ZMod.exists_sq_eq_neg_one_iff.mp (ZMod.isSquare_neg_one_of_dvd hd hs)
    have hodd := hr.eq_two_or_odd
    omega
  have hp4 := prime_mod hp (by omega) (dvd_mul_right p q)
  have hq4 := prime_mod hq (by omega) (dvd_mul_left q p)
  have heven : 2 ∣ k := hk ▸ Nat.dvd_gcd (by omega) (by omega)
  have hn8 : n^2 % 8 = 1 := by
    rw [sq, Nat.mul_mod]
    have hn' : n%8 = 1 ∨ n%8 = 3 ∨ n%8 = 5 ∨ n%8 = 7 := by omega
    rcases hn' with h|h|h|h <;> rw [h]
  have hprod8 : (p%8 * (q%8)) % 8 = 5 := by
    rw [← Nat.mul_mod, he, Nat.add_mod, hn8]
  have hnot : ¬4 ∣ k := by
    intro h4
    have ha := h4.trans (hk ▸ Nat.gcd_dvd_left ((p-1)/2) ((q-1)/2))
    have hb := h4.trans (hk ▸ Nat.gcd_dvd_right ((p-1)/2) ((q-1)/2))
    rw [show p%8 = 1 by omega, show q%8 = 1 by omega] at hprod8
    norm_num at hprod8
  omega




/-- Binary exponentiation with reduction after every multiplication. -/
private def powResidue : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | f + 1, n, a, e =>
    let x := powResidue f n ((a*a)%n) (e/2)
    if e%2 = 0 then x else (a*x)%n

private theorem powResidue_cast (f n a e : ℕ) (he : e < 2^f) :
    (powResidue f n a e : ZMod n) = (a : ZMod n)^e := by
  induction f generalizing a e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [this,powResidue]
  | succ f ih =>
    have he' : e/2 < 2^f := by rw [pow_succ] at he; omega
    have hx := ih ((a*a)%n) (e/2) he'
    rw [ZMod.natCast_mod, Nat.cast_mul, ← pow_two (a : ZMod n), ← pow_mul] at hx
    rw [powResidue]
    split_ifs with h
    · rw [hx, show 2*(e/2) = e by omega]
    · rw [ZMod.natCast_mod, Nat.cast_mul, hx, ← pow_succ', show 2*(e/2)+1 = e by omega]

private def listedPrimes : List ℕ → Prop
  | [] => True
  | a::r => a.Prime ∧ listedPrimes r

private theorem listed_prime {l : List ℕ} (h : listedPrimes l) {q : ℕ} (hq : q ∈ l) : q.Prime := by
  induction l with
  | nil => simp at hq
  | cons a r ih =>
    rcases List.mem_cons.mp hq with rfl | hr
    · exact h.1
    · exact ih h.2 hr

private theorem lucasList (n a f : ℕ) (l : List ℕ)
    (hl : listedPrimes l) (hn : l.prod = n-1) (hf : n-1 < 2^f)
    (h₁ : powResidue f n a (n-1) = 1)
    (h₂ : l.all (fun q => (powResidue f n a ((n-1)/q) % n) != 1 % n) = true) : n.Prime := by
  apply lucas_primality n (a : ZMod n)
  · rw [← powResidue_cast f n a (n-1) hf, h₁, Nat.cast_one]
  · intro q hq hd
    rw [← hn] at hd
    obtain ⟨b,hb,hqb⟩ := hq.prime.dvd_prod_iff.mp hd
    have h := (Nat.dvd_prime (listed_prime hl hb)).mp hqb
    have he : q = b := h.resolve_left hq.ne_one
    subst b
    have htest := List.all_eq_true.mp h₂ q hb
    rw [← powResidue_cast f n a _ ((Nat.div_le_self _ _).trans_lt hf)]
    intro ht
    have hh := congrArg ZMod.val ht
    rw [ZMod.val_natCast, ← Nat.cast_one (R := ZMod n), ZMod.val_natCast] at hh
    simp [hh] at htest


private theorem prime_2 : Nat.Prime 2 :=
  by norm_num

private theorem prime_3 : Nat.Prime 3 :=
  by norm_num

private theorem prime_5 : Nat.Prime 5 :=
  by norm_num

private theorem prime_7 : Nat.Prime 7 :=
  by norm_num

private theorem prime_11 : Nat.Prime 11 :=
  by norm_num

private theorem prime_13 : Nat.Prime 13 :=
  by norm_num

private theorem prime_17 : Nat.Prime 17 :=
  by norm_num

private theorem prime_19 : Nat.Prime 19 :=
  by norm_num

private theorem prime_23 : Nat.Prime 23 :=
  by norm_num

private theorem prime_29 : Nat.Prime 29 :=
  by norm_num

private theorem prime_31 : Nat.Prime 31 :=
  by norm_num

private theorem prime_37 : Nat.Prime 37 :=
  by norm_num

private theorem prime_41 : Nat.Prime 41 :=
  by norm_num

private theorem prime_43 : Nat.Prime 43 :=
  by norm_num

private theorem prime_47 : Nat.Prime 47 :=
  by norm_num

private theorem prime_53 : Nat.Prime 53 :=
  by norm_num

private theorem prime_59 : Nat.Prime 59 :=
  by norm_num

private theorem prime_61 : Nat.Prime 61 :=
  by norm_num

private theorem prime_67 : Nat.Prime 67 :=
  by norm_num

private theorem prime_71 : Nat.Prime 71 :=
  by norm_num

private theorem prime_73 : Nat.Prime 73 :=
  by norm_num

private theorem prime_79 : Nat.Prime 79 :=
  by norm_num

private theorem prime_83 : Nat.Prime 83 :=
  by norm_num

private theorem prime_89 : Nat.Prime 89 :=
  by norm_num

private theorem prime_97 : Nat.Prime 97 :=
  by norm_num

private theorem prime_101 : Nat.Prime 101 :=
  by norm_num

private theorem prime_103 : Nat.Prime 103 :=
  by norm_num

private theorem prime_107 : Nat.Prime 107 :=
  by norm_num

private theorem prime_109 : Nat.Prime 109 :=
  by norm_num

private theorem prime_113 : Nat.Prime 113 :=
  by norm_num

private theorem prime_127 : Nat.Prime 127 :=
  by norm_num

private theorem prime_131 : Nat.Prime 131 :=
  by norm_num

private theorem prime_137 : Nat.Prime 137 :=
  by norm_num

private theorem prime_139 : Nat.Prime 139 :=
  by norm_num

private theorem prime_149 : Nat.Prime 149 :=
  by norm_num

private theorem prime_151 : Nat.Prime 151 :=
  by norm_num

private theorem prime_157 : Nat.Prime 157 :=
  by norm_num

private theorem prime_167 : Nat.Prime 167 :=
  by norm_num

private theorem prime_173 : Nat.Prime 173 :=
  by norm_num

private theorem prime_179 : Nat.Prime 179 :=
  by norm_num

private theorem prime_181 : Nat.Prime 181 :=
  by norm_num

private theorem prime_191 : Nat.Prime 191 :=
  by norm_num

private theorem prime_197 : Nat.Prime 197 :=
  by norm_num

private theorem prime_199 : Nat.Prime 199 :=
  by norm_num

private theorem prime_223 : Nat.Prime 223 :=
  by norm_num

private theorem prime_227 : Nat.Prime 227 :=
  by norm_num

private theorem prime_229 : Nat.Prime 229 :=
  by norm_num

private theorem prime_239 : Nat.Prime 239 :=
  by norm_num

private theorem prime_241 : Nat.Prime 241 :=
  by norm_num

private theorem prime_251 : Nat.Prime 251 :=
  by norm_num

private theorem prime_269 : Nat.Prime 269 :=
  by norm_num

private theorem prime_277 : Nat.Prime 277 :=
  by norm_num

private theorem prime_281 : Nat.Prime 281 :=
  by norm_num

private theorem prime_283 : Nat.Prime 283 :=
  by norm_num

private theorem prime_293 : Nat.Prime 293 :=
  by norm_num

private theorem prime_311 : Nat.Prime 311 :=
  by norm_num

private theorem prime_313 : Nat.Prime 313 :=
  by norm_num

private theorem prime_317 : Nat.Prime 317 :=
  by norm_num

private theorem prime_331 : Nat.Prime 331 :=
  by norm_num

private theorem prime_337 : Nat.Prime 337 :=
  by norm_num

private theorem prime_349 : Nat.Prime 349 :=
  by norm_num

private theorem prime_353 : Nat.Prime 353 :=
  by norm_num

private theorem prime_373 : Nat.Prime 373 :=
  by norm_num

private theorem prime_379 : Nat.Prime 379 :=
  by norm_num

private theorem prime_389 : Nat.Prime 389 :=
  by norm_num

private theorem prime_397 : Nat.Prime 397 :=
  by norm_num

private theorem prime_409 : Nat.Prime 409 :=
  by norm_num

private theorem prime_421 : Nat.Prime 421 :=
  by norm_num

private theorem prime_431 : Nat.Prime 431 :=
  by norm_num

private theorem prime_457 : Nat.Prime 457 :=
  by norm_num

private theorem prime_463 : Nat.Prime 463 :=
  by norm_num

private theorem prime_499 : Nat.Prime 499 :=
  by norm_num

private theorem prime_503 : Nat.Prime 503 :=
  by norm_num

private theorem prime_509 : Nat.Prime 509 :=
  by norm_num

private theorem prime_521 : Nat.Prime 521 :=
  by norm_num

private theorem prime_523 : Nat.Prime 523 :=
  by norm_num

private theorem prime_547 : Nat.Prime 547 :=
  by norm_num

private theorem prime_569 : Nat.Prime 569 :=
  by norm_num

private theorem prime_593 : Nat.Prime 593 :=
  by norm_num

private theorem prime_601 : Nat.Prime 601 :=
  by norm_num

private theorem prime_661 : Nat.Prime 661 :=
  by norm_num

private theorem prime_683 : Nat.Prime 683 :=
  by norm_num

private theorem prime_709 : Nat.Prime 709 :=
  by norm_num

private theorem prime_727 : Nat.Prime 727 :=
  by norm_num

private theorem prime_733 : Nat.Prime 733 :=
  by norm_num

private theorem prime_761 : Nat.Prime 761 :=
  by norm_num

private theorem prime_769 : Nat.Prime 769 :=
  by norm_num

private theorem prime_809 : Nat.Prime 809 :=
  by norm_num

private theorem prime_823 : Nat.Prime 823 :=
  by norm_num

private theorem prime_827 : Nat.Prime 827 :=
  by norm_num

private theorem prime_829 : Nat.Prime 829 :=
  by norm_num

private theorem prime_857 : Nat.Prime 857 :=
  by norm_num

private theorem prime_953 : Nat.Prime 953 :=
  by norm_num

private theorem prime_997 : Nat.Prime 997 :=
  by norm_num

private theorem prime_1013 : Nat.Prime 1013 :=
  by norm_num

private theorem prime_1021 : Nat.Prime 1021 :=
  by norm_num

private theorem prime_1033 : Nat.Prime 1033 :=
  by norm_num

private theorem prime_1049 : Nat.Prime 1049 :=
  by norm_num

private theorem prime_1069 : Nat.Prime 1069 :=
  by norm_num

private theorem prime_1093 : Nat.Prime 1093 :=
  by norm_num

private theorem prime_1103 : Nat.Prime 1103 :=
  by norm_num

private theorem prime_1163 : Nat.Prime 1163 :=
  by norm_num

private theorem prime_1181 : Nat.Prime 1181 :=
  by norm_num

private theorem prime_1201 : Nat.Prime 1201 :=
  by norm_num

private theorem prime_1249 : Nat.Prime 1249 :=
  by norm_num

private theorem prime_1297 : Nat.Prime 1297 :=
  by norm_num

private theorem prime_1319 : Nat.Prime 1319 :=
  by norm_num

private theorem prime_1321 : Nat.Prime 1321 :=
  by norm_num

private theorem prime_1327 : Nat.Prime 1327 :=
  by norm_num

private theorem prime_1381 : Nat.Prime 1381 :=
  by norm_num

private theorem prime_1429 : Nat.Prime 1429 :=
  by norm_num

private theorem prime_1433 : Nat.Prime 1433 :=
  by norm_num

private theorem prime_1483 : Nat.Prime 1483 :=
  by norm_num

private theorem prime_1543 : Nat.Prime 1543 :=
  by norm_num

private theorem prime_1613 : Nat.Prime 1613 :=
  by norm_num

private theorem prime_1657 : Nat.Prime 1657 :=
  by norm_num

private theorem prime_1709 : Nat.Prime 1709 :=
  by norm_num

private theorem prime_1801 : Nat.Prime 1801 :=
  by norm_num

private theorem prime_1951 : Nat.Prime 1951 :=
  by norm_num

private theorem prime_1973 : Nat.Prime 1973 :=
  by norm_num

private theorem prime_2113 : Nat.Prime 2113 :=
  lucasList 2113 5 12 [2, 2, 2, 2, 2, 2, 3, 11]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_11, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_2341 : Nat.Prime 2341 :=
  lucasList 2341 7 12 [2, 2, 3, 3, 5, 13]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_5, prime_13, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_2371 : Nat.Prime 2371 :=
  lucasList 2371 2 12 [2, 3, 5, 79]
    ⟨prime_2, prime_3, prime_5, prime_79, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_2503 : Nat.Prime 2503 :=
  lucasList 2503 3 12 [2, 3, 3, 139]
    ⟨prime_2, prime_3, prime_3, prime_139, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_2539 : Nat.Prime 2539 :=
  lucasList 2539 2 12 [2, 3, 3, 3, 47]
    ⟨prime_2, prime_3, prime_3, prime_3, prime_47, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_2621 : Nat.Prime 2621 :=
  lucasList 2621 2 12 [2, 2, 5, 131]
    ⟨prime_2, prime_2, prime_5, prime_131, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_2663 : Nat.Prime 2663 :=
  lucasList 2663 5 12 [2, 11, 11, 11]
    ⟨prime_2, prime_11, prime_11, prime_11, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_2801 : Nat.Prime 2801 :=
  lucasList 2801 3 12 [2, 2, 2, 2, 5, 5, 7]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_5, prime_5, prime_7, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_2953 : Nat.Prime 2953 :=
  lucasList 2953 13 12 [2, 2, 2, 3, 3, 41]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_3, prime_41, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3041 : Nat.Prime 3041 :=
  lucasList 3041 3 12 [2, 2, 2, 2, 2, 5, 19]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_5, prime_19, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3061 : Nat.Prime 3061 :=
  lucasList 3061 6 12 [2, 2, 3, 3, 5, 17]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_5, prime_17, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3121 : Nat.Prime 3121 :=
  lucasList 3121 7 12 [2, 2, 2, 2, 3, 5, 13]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_5, prime_13, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3461 : Nat.Prime 3461 :=
  lucasList 3461 2 12 [2, 2, 5, 173]
    ⟨prime_2, prime_2, prime_5, prime_173, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3517 : Nat.Prime 3517 :=
  lucasList 3517 2 12 [2, 2, 3, 293]
    ⟨prime_2, prime_2, prime_3, prime_293, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3539 : Nat.Prime 3539 :=
  lucasList 3539 2 12 [2, 29, 61]
    ⟨prime_2, prime_29, prime_61, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3541 : Nat.Prime 3541 :=
  lucasList 3541 7 12 [2, 2, 3, 5, 59]
    ⟨prime_2, prime_2, prime_3, prime_5, prime_59, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3739 : Nat.Prime 3739 :=
  lucasList 3739 7 12 [2, 3, 7, 89]
    ⟨prime_2, prime_3, prime_7, prime_89, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3761 : Nat.Prime 3761 :=
  lucasList 3761 3 12 [2, 2, 2, 2, 5, 47]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_5, prime_47, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3821 : Nat.Prime 3821 :=
  lucasList 3821 3 12 [2, 2, 5, 191]
    ⟨prime_2, prime_2, prime_5, prime_191, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3851 : Nat.Prime 3851 :=
  lucasList 3851 2 12 [2, 5, 5, 7, 11]
    ⟨prime_2, prime_5, prime_5, prime_7, prime_11, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3881 : Nat.Prime 3881 :=
  lucasList 3881 13 12 [2, 2, 2, 5, 97]
    ⟨prime_2, prime_2, prime_2, prime_5, prime_97, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3947 : Nat.Prime 3947 :=
  lucasList 3947 2 12 [2, 1973]
    ⟨prime_2, prime_1973, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_4001 : Nat.Prime 4001 :=
  lucasList 4001 3 12 [2, 2, 2, 2, 2, 5, 5, 5]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_5, prime_5, prime_5, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_4027 : Nat.Prime 4027 :=
  lucasList 4027 3 12 [2, 3, 11, 61]
    ⟨prime_2, prime_3, prime_11, prime_61, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_4211 : Nat.Prime 4211 :=
  lucasList 4211 6 13 [2, 5, 421]
    ⟨prime_2, prime_5, prime_421, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_4421 : Nat.Prime 4421 :=
  lucasList 4421 3 13 [2, 2, 5, 13, 17]
    ⟨prime_2, prime_2, prime_5, prime_13, prime_17, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_4637 : Nat.Prime 4637 :=
  lucasList 4637 2 13 [2, 2, 19, 61]
    ⟨prime_2, prime_2, prime_19, prime_61, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_4657 : Nat.Prime 4657 :=
  lucasList 4657 15 13 [2, 2, 2, 2, 3, 97]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_97, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_4733 : Nat.Prime 4733 :=
  lucasList 4733 5 13 [2, 2, 7, 13, 13]
    ⟨prime_2, prime_2, prime_7, prime_13, prime_13, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_5231 : Nat.Prime 5231 :=
  lucasList 5231 7 13 [2, 5, 523]
    ⟨prime_2, prime_5, prime_523, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_5233 : Nat.Prime 5233 :=
  lucasList 5233 10 13 [2, 2, 2, 2, 3, 109]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_109, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_5303 : Nat.Prime 5303 :=
  lucasList 5303 5 13 [2, 11, 241]
    ⟨prime_2, prime_11, prime_241, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_5309 : Nat.Prime 5309 :=
  lucasList 5309 2 13 [2, 2, 1327]
    ⟨prime_2, prime_2, prime_1327, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_5419 : Nat.Prime 5419 :=
  lucasList 5419 3 13 [2, 3, 3, 7, 43]
    ⟨prime_2, prime_3, prime_3, prime_7, prime_43, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_5503 : Nat.Prime 5503 :=
  lucasList 5503 3 13 [2, 3, 7, 131]
    ⟨prime_2, prime_3, prime_7, prime_131, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_5581 : Nat.Prime 5581 :=
  lucasList 5581 6 13 [2, 2, 3, 3, 5, 31]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_5, prime_31, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_5821 : Nat.Prime 5821 :=
  lucasList 5821 6 13 [2, 2, 3, 5, 97]
    ⟨prime_2, prime_2, prime_3, prime_5, prime_97, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_5861 : Nat.Prime 5861 :=
  lucasList 5861 3 13 [2, 2, 5, 293]
    ⟨prime_2, prime_2, prime_5, prime_293, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_6037 : Nat.Prime 6037 :=
  lucasList 6037 5 13 [2, 2, 3, 503]
    ⟨prime_2, prime_2, prime_3, prime_503, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_6121 : Nat.Prime 6121 :=
  lucasList 6121 7 13 [2, 2, 2, 3, 3, 5, 17]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_3, prime_5, prime_17, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_6199 : Nat.Prime 6199 :=
  lucasList 6199 3 13 [2, 3, 1033]
    ⟨prime_2, prime_3, prime_1033, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_6829 : Nat.Prime 6829 :=
  lucasList 6829 2 13 [2, 2, 3, 569]
    ⟨prime_2, prime_2, prime_3, prime_569, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_7079 : Nat.Prime 7079 :=
  lucasList 7079 7 13 [2, 3539]
    ⟨prime_2, prime_3539, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_7703 : Nat.Prime 7703 :=
  lucasList 7703 5 13 [2, 3851]
    ⟨prime_2, prime_3851, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_8101 : Nat.Prime 8101 :=
  lucasList 8101 6 13 [2, 2, 3, 3, 3, 3, 5, 5]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_3, prime_5, prime_5, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_8191 : Nat.Prime 8191 :=
  lucasList 8191 17 13 [2, 3, 3, 5, 7, 13]
    ⟨prime_2, prime_3, prime_3, prime_5, prime_7, prime_13, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_8317 : Nat.Prime 8317 :=
  lucasList 8317 6 14 [2, 2, 3, 3, 3, 7, 11]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_7, prime_11, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_8681 : Nat.Prime 8681 :=
  lucasList 8681 15 14 [2, 2, 2, 5, 7, 31]
    ⟨prime_2, prime_2, prime_2, prime_5, prime_7, prime_31, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_8999 : Nat.Prime 8999 :=
  lucasList 8999 7 14 [2, 11, 409]
    ⟨prime_2, prime_11, prime_409, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_9463 : Nat.Prime 9463 :=
  lucasList 9463 3 14 [2, 3, 19, 83]
    ⟨prime_2, prime_3, prime_19, prime_83, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_9929 : Nat.Prime 9929 :=
  lucasList 9929 3 14 [2, 2, 2, 17, 73]
    ⟨prime_2, prime_2, prime_2, prime_17, prime_73, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_9949 : Nat.Prime 9949 :=
  lucasList 9949 2 14 [2, 2, 3, 829]
    ⟨prime_2, prime_2, prime_3, prime_829, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_10169 : Nat.Prime 10169 :=
  lucasList 10169 3 14 [2, 2, 2, 31, 41]
    ⟨prime_2, prime_2, prime_2, prime_31, prime_41, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_10607 : Nat.Prime 10607 :=
  lucasList 10607 5 14 [2, 5303]
    ⟨prime_2, prime_5303, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_11177 : Nat.Prime 11177 :=
  lucasList 11177 3 14 [2, 2, 2, 11, 127]
    ⟨prime_2, prime_2, prime_2, prime_11, prime_127, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_12503 : Nat.Prime 12503 :=
  lucasList 12503 5 14 [2, 7, 19, 47]
    ⟨prime_2, prime_7, prime_19, prime_47, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_12973 : Nat.Prime 12973 :=
  lucasList 12973 14 14 [2, 2, 3, 23, 47]
    ⟨prime_2, prime_2, prime_3, prime_23, prime_47, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_13669 : Nat.Prime 13669 :=
  lucasList 13669 6 14 [2, 2, 3, 17, 67]
    ⟨prime_2, prime_2, prime_3, prime_17, prime_67, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_14159 : Nat.Prime 14159 :=
  lucasList 14159 13 14 [2, 7079]
    ⟨prime_2, prime_7079, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_14449 : Nat.Prime 14449 :=
  lucasList 14449 22 14 [2, 2, 2, 2, 3, 7, 43]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_7, prime_43, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_14831 : Nat.Prime 14831 :=
  lucasList 14831 11 14 [2, 5, 1483]
    ⟨prime_2, prime_5, prime_1483, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_15727 : Nat.Prime 15727 :=
  lucasList 15727 3 14 [2, 3, 2621]
    ⟨prime_2, prime_3, prime_2621, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_19603 : Nat.Prime 19603 :=
  lucasList 19603 2 15 [2, 3, 3, 3, 3, 11, 11]
    ⟨prime_2, prime_3, prime_3, prime_3, prime_3, prime_11, prime_11, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_21841 : Nat.Prime 21841 :=
  lucasList 21841 11 15 [2, 2, 2, 2, 3, 5, 7, 13]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_5, prime_7, prime_13, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_23609 : Nat.Prime 23609 :=
  lucasList 23609 6 15 [2, 2, 2, 13, 227]
    ⟨prime_2, prime_2, prime_2, prime_13, prime_227, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_25391 : Nat.Prime 25391 :=
  lucasList 25391 7 15 [2, 5, 2539]
    ⟨prime_2, prime_5, prime_2539, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_26317 : Nat.Prime 26317 :=
  lucasList 26317 6 15 [2, 2, 3, 3, 17, 43]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_17, prime_43, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_29581 : Nat.Prime 29581 :=
  lucasList 29581 10 15 [2, 2, 3, 5, 17, 29]
    ⟨prime_2, prime_2, prime_3, prime_5, prime_17, prime_29, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_30269 : Nat.Prime 30269 :=
  lucasList 30269 3 15 [2, 2, 7, 23, 47]
    ⟨prime_2, prime_2, prime_7, prime_23, prime_47, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_34283 : Nat.Prime 34283 :=
  lucasList 34283 2 16 [2, 61, 281]
    ⟨prime_2, prime_61, prime_281, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_36913 : Nat.Prime 36913 :=
  lucasList 36913 5 16 [2, 2, 2, 2, 3, 769]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_769, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_37853 : Nat.Prime 37853 :=
  lucasList 37853 2 16 [2, 2, 9463]
    ⟨prime_2, prime_2, prime_9463, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_38767 : Nat.Prime 38767 :=
  lucasList 38767 5 16 [2, 3, 7, 13, 71]
    ⟨prime_2, prime_3, prime_7, prime_13, prime_71, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_41201 : Nat.Prime 41201 :=
  lucasList 41201 3 16 [2, 2, 2, 2, 5, 5, 103]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_5, prime_5, prime_103, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_41231 : Nat.Prime 41231 :=
  lucasList 41231 7 16 [2, 5, 7, 19, 31]
    ⟨prime_2, prime_5, prime_7, prime_19, prime_31, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_42373 : Nat.Prime 42373 :=
  lucasList 42373 5 16 [2, 2, 3, 3, 11, 107]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_11, prime_107, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_44449 : Nat.Prime 44449 :=
  lucasList 44449 13 16 [2, 2, 2, 2, 2, 3, 463]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_463, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_46889 : Nat.Prime 46889 :=
  lucasList 46889 3 16 [2, 2, 2, 5861]
    ⟨prime_2, prime_2, prime_2, prime_5861, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_49477 : Nat.Prime 49477 :=
  lucasList 49477 11 16 [2, 2, 3, 7, 19, 31]
    ⟨prime_2, prime_2, prime_3, prime_7, prime_19, prime_31, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_51481 : Nat.Prime 51481 :=
  lucasList 51481 17 16 [2, 2, 2, 3, 3, 5, 11, 13]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_3, prime_5, prime_11, prime_13, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_51503 : Nat.Prime 51503 :=
  lucasList 51503 5 16 [2, 11, 2341]
    ⟨prime_2, prime_11, prime_2341, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_53951 : Nat.Prime 53951 :=
  lucasList 53951 7 16 [2, 5, 5, 13, 83]
    ⟨prime_2, prime_5, prime_5, prime_13, prime_83, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_54001 : Nat.Prime 54001 :=
  lucasList 54001 11 16 [2, 2, 2, 2, 3, 3, 3, 5, 5, 5]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_3, prime_5, prime_5, prime_5, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_54721 : Nat.Prime 54721 :=
  lucasList 54721 11 16 [2, 2, 2, 2, 2, 2, 3, 3, 5, 19]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_5, prime_19, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_57149 : Nat.Prime 57149 :=
  lucasList 57149 2 16 [2, 2, 7, 13, 157]
    ⟨prime_2, prime_2, prime_7, prime_13, prime_157, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_63901 : Nat.Prime 63901 :=
  lucasList 63901 7 16 [2, 2, 3, 3, 5, 5, 71]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_5, prime_5, prime_71, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_63913 : Nat.Prime 63913 :=
  lucasList 63913 13 16 [2, 2, 2, 3, 2663]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_2663, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_66037 : Nat.Prime 66037 :=
  lucasList 66037 2 17 [2, 2, 3, 5503]
    ⟨prime_2, prime_2, prime_3, prime_5503, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_68567 : Nat.Prime 68567 :=
  lucasList 68567 5 17 [2, 34283]
    ⟨prime_2, prime_34283, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_75707 : Nat.Prime 75707 :=
  lucasList 75707 2 17 [2, 37853]
    ⟨prime_2, prime_37853, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_76511 : Nat.Prime 76511 :=
  lucasList 76511 7 17 [2, 5, 7, 1093]
    ⟨prime_2, prime_5, prime_7, prime_1093, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_78697 : Nat.Prime 78697 :=
  lucasList 78697 5 17 [2, 2, 2, 3, 3, 1093]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_3, prime_1093, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_78941 : Nat.Prime 78941 :=
  lucasList 78941 2 17 [2, 2, 5, 3947]
    ⟨prime_2, prime_2, prime_5, prime_3947, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_83761 : Nat.Prime 83761 :=
  lucasList 83761 11 17 [2, 2, 2, 2, 3, 5, 349]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_5, prime_349, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_87959 : Nat.Prime 87959 :=
  lucasList 87959 7 17 [2, 13, 17, 199]
    ⟨prime_2, prime_13, prime_17, prime_199, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_91813 : Nat.Prime 91813 :=
  lucasList 91813 2 17 [2, 2, 3, 7, 1093]
    ⟨prime_2, prime_2, prime_3, prime_7, prime_1093, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_100297 : Nat.Prime 100297 :=
  lucasList 100297 13 17 [2, 2, 2, 3, 3, 7, 199]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_3, prime_7, prime_199, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_101653 : Nat.Prime 101653 :=
  lucasList 101653 5 17 [2, 2, 3, 43, 197]
    ⟨prime_2, prime_2, prime_3, prime_43, prime_197, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_107843 : Nat.Prime 107843 :=
  lucasList 107843 2 17 [2, 7, 7703]
    ⟨prime_2, prime_7, prime_7703, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_107903 : Nat.Prime 107903 :=
  lucasList 107903 5 17 [2, 53951]
    ⟨prime_2, prime_53951, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_109097 : Nat.Prime 109097 :=
  lucasList 109097 3 17 [2, 2, 2, 13, 1049]
    ⟨prime_2, prime_2, prime_2, prime_13, prime_1049, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_109717 : Nat.Prime 109717 :=
  lucasList 109717 5 17 [2, 2, 3, 41, 223]
    ⟨prime_2, prime_2, prime_3, prime_41, prime_223, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_121369 : Nat.Prime 121369 :=
  lucasList 121369 7 17 [2, 2, 2, 3, 13, 389]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_13, prime_389, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_127549 : Nat.Prime 127549 :=
  lucasList 127549 2 17 [2, 2, 3, 3, 3, 1181]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_1181, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_131101 : Nat.Prime 131101 :=
  lucasList 131101 17 18 [2, 2, 3, 5, 5, 19, 23]
    ⟨prime_2, prime_2, prime_3, prime_5, prime_5, prime_19, prime_23, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_148471 : Nat.Prime 148471 :=
  lucasList 148471 3 18 [2, 3, 5, 7, 7, 101]
    ⟨prime_2, prime_3, prime_5, prime_7, prime_7, prime_101, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_157649 : Nat.Prime 157649 :=
  lucasList 157649 3 18 [2, 2, 2, 2, 59, 167]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_59, prime_167, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_160969 : Nat.Prime 160969 :=
  lucasList 160969 11 18 [2, 2, 2, 3, 19, 353]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_19, prime_353, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_162917 : Nat.Prime 162917 :=
  lucasList 162917 2 18 [2, 2, 13, 13, 241]
    ⟨prime_2, prime_2, prime_13, prime_13, prime_241, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_174763 : Nat.Prime 174763 :=
  lucasList 174763 17 18 [2, 3, 3, 7, 19, 73]
    ⟨prime_2, prime_3, prime_3, prime_7, prime_19, prime_73, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_174877 : Nat.Prime 174877 :=
  lucasList 174877 5 18 [2, 2, 3, 13, 19, 59]
    ⟨prime_2, prime_2, prime_3, prime_13, prime_19, prime_59, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_175919 : Nat.Prime 175919 :=
  lucasList 175919 7 18 [2, 87959]
    ⟨prime_2, prime_87959, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_178481 : Nat.Prime 178481 :=
  lucasList 178481 3 18 [2, 2, 2, 2, 5, 23, 97]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_5, prime_23, prime_97, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_181549 : Nat.Prime 181549 :=
  lucasList 181549 6 18 [2, 2, 3, 3, 3, 41, 41]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_41, prime_41, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_185243 : Nat.Prime 185243 :=
  lucasList 185243 2 18 [2, 23, 4027]
    ⟨prime_2, prime_23, prime_4027, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_192817 : Nat.Prime 192817 :=
  lucasList 192817 5 18 [2, 2, 2, 2, 3, 3, 13, 103]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_13, prime_103, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_215687 : Nat.Prime 215687 :=
  lucasList 215687 5 18 [2, 107843]
    ⟨prime_2, prime_107843, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_235621 : Nat.Prime 235621 :=
  lucasList 235621 10 18 [2, 2, 3, 3, 5, 7, 11, 17]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_5, prime_7, prime_11, prime_17, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_246241 : Nat.Prime 246241 :=
  lucasList 246241 11 18 [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 19]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_3, prime_3, prime_5, prime_19, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_265261 : Nat.Prime 265261 :=
  lucasList 265261 6 19 [2, 2, 3, 5, 4421]
    ⟨prime_2, prime_2, prime_3, prime_5, prime_4421, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_268501 : Nat.Prime 268501 :=
  lucasList 268501 6 19 [2, 2, 3, 5, 5, 5, 179]
    ⟨prime_2, prime_2, prime_3, prime_5, prime_5, prime_5, prime_179, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_279073 : Nat.Prime 279073 :=
  lucasList 279073 10 19 [2, 2, 2, 2, 2, 3, 3, 3, 17, 19]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_3, prime_17, prime_19, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_281651 : Nat.Prime 281651 :=
  lucasList 281651 6 19 [2, 5, 5, 43, 131]
    ⟨prime_2, prime_5, prime_5, prime_43, prime_131, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_312709 : Nat.Prime 312709 :=
  lucasList 312709 7 19 [2, 2, 3, 11, 23, 103]
    ⟨prime_2, prime_2, prime_3, prime_11, prime_23, prime_103, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_384773 : Nat.Prime 384773 :=
  lucasList 384773 3 19 [2, 2, 29, 31, 107]
    ⟨prime_2, prime_2, prime_29, prime_31, prime_107, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_408209 : Nat.Prime 408209 :=
  lucasList 408209 3 19 [2, 2, 2, 2, 31, 823]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_31, prime_823, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_451177 : Nat.Prime 451177 :=
  lucasList 451177 5 19 [2, 2, 2, 3, 11, 1709]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_11, prime_1709, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_500177 : Nat.Prime 500177 :=
  lucasList 500177 3 19 [2, 2, 2, 2, 43, 727]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_43, prime_727, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_519787 : Nat.Prime 519787 :=
  lucasList 519787 2 19 [2, 3, 3, 67, 431]
    ⟨prime_2, prime_3, prime_3, prime_67, prime_431, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_525313 : Nat.Prime 525313 :=
  lucasList 525313 5 20 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_3, prime_19, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_550801 : Nat.Prime 550801 :=
  lucasList 550801 19 20 [2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 17]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_3, prime_3, prime_5, prime_5, prime_17, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_567863 : Nat.Prime 567863 :=
  lucasList 567863 5 20 [2, 499, 569]
    ⟨prime_2, prime_499, prime_569, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_577043 : Nat.Prime 577043 :=
  lucasList 577043 2 20 [2, 29, 9949]
    ⟨prime_2, prime_29, prime_9949, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_593627 : Nat.Prime 593627 :=
  lucasList 593627 2 20 [2, 11, 11, 11, 223]
    ⟨prime_2, prime_11, prime_11, prime_11, prime_223, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_612671 : Nat.Prime 612671 :=
  lucasList 612671 11 20 [2, 5, 197, 311]
    ⟨prime_2, prime_5, prime_197, prime_311, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_631529 : Nat.Prime 631529 :=
  lucasList 631529 3 20 [2, 2, 2, 78941]
    ⟨prime_2, prime_2, prime_2, prime_78941, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_658303 : Nat.Prime 658303 :=
  lucasList 658303 6 20 [2, 3, 109717]
    ⟨prime_2, prime_3, prime_109717, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_839323 : Nat.Prime 839323 :=
  lucasList 839323 3 20 [2, 3, 3, 3, 3, 3, 11, 157]
    ⟨prime_2, prime_3, prime_3, prime_3, prime_3, prime_3, prime_11, prime_157, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_843589 : Nat.Prime 843589 :=
  lucasList 843589 6 20 [2, 2, 3, 3, 3, 73, 107]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_73, prime_107, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_855739 : Nat.Prime 855739 :=
  lucasList 855739 2 20 [2, 3, 3, 3, 13, 23, 53]
    ⟨prime_2, prime_3, prime_3, prime_3, prime_13, prime_23, prime_53, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_1054267 : Nat.Prime 1054267 :=
  lucasList 1054267 2 21 [2, 3, 29, 73, 83]
    ⟨prime_2, prime_3, prime_29, prime_73, prime_83, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_1067851 : Nat.Prime 1067851 :=
  lucasList 1067851 3 21 [2, 3, 3, 3, 5, 5, 7, 113]
    ⟨prime_2, prime_3, prime_3, prime_3, prime_5, prime_5, prime_7, prime_113, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_1084219 : Nat.Prime 1084219 :=
  lucasList 1084219 2 21 [2, 3, 137, 1319]
    ⟨prime_2, prime_3, prime_137, prime_1319, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_1725497 : Nat.Prime 1725497 :=
  lucasList 1725497 3 21 [2, 2, 2, 215687]
    ⟨prime_2, prime_2, prime_2, prime_215687, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_2796203 : Nat.Prime 2796203 :=
  lucasList 2796203 5 22 [2, 23, 89, 683]
    ⟨prime_2, prime_23, prime_89, prime_683, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_2852249 : Nat.Prime 2852249 :=
  lucasList 2852249 3 22 [2, 2, 2, 7, 31, 31, 53]
    ⟨prime_2, prime_2, prime_2, prime_7, prime_31, prime_31, prime_53, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3265673 : Nat.Prime 3265673 :=
  lucasList 3265673 3 22 [2, 2, 2, 408209]
    ⟨prime_2, prime_2, prime_2, prime_408209, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3456749 : Nat.Prime 3456749 :=
  lucasList 3456749 3 22 [2, 2, 31, 61, 457]
    ⟨prime_2, prime_2, prime_31, prime_61, prime_457, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3618757 : Nat.Prime 3618757 :=
  lucasList 3618757 11 22 [2, 2, 3, 3, 3, 3, 3, 3, 17, 73]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_17, prime_73, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_4327489 : Nat.Prime 4327489 :=
  lucasList 4327489 7 23 [2, 2, 2, 2, 2, 2, 3, 3, 11, 683]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_11, prime_683, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_5521693 : Nat.Prime 5521693 :=
  lucasList 5521693 5 23 [2, 2, 3, 11, 59, 709]
    ⟨prime_2, prime_2, prime_3, prime_11, prime_59, prime_709, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_5704499 : Nat.Prime 5704499 :=
  lucasList 5704499 2 23 [2, 2852249]
    ⟨prime_2, prime_2852249, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_5826763 : Nat.Prime 5826763 :=
  lucasList 5826763 2 23 [2, 3, 3, 3, 107903]
    ⟨prime_2, prime_3, prime_3, prime_3, prime_107903, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_7416361 : Nat.Prime 7416361 :=
  lucasList 7416361 11 23 [2, 2, 2, 3, 3, 3, 3, 3, 5, 7, 109]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_3, prime_3, prime_3, prime_3, prime_5, prime_7, prime_109, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_11540861 : Nat.Prime 11540861 :=
  lucasList 11540861 2 24 [2, 2, 5, 577043]
    ⟨prime_2, prime_2, prime_5, prime_577043, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_12112549 : Nat.Prime 12112549 :=
  lucasList 12112549 6 24 [2, 2, 3, 7, 41, 3517]
    ⟨prime_2, prime_2, prime_3, prime_7, prime_41, prime_3517, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_12968821 : Nat.Prime 12968821 :=
  lucasList 12968821 2 24 [2, 2, 3, 3, 5, 109, 661]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_5, prime_109, prime_661, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_13063537 : Nat.Prime 13063537 :=
  lucasList 13063537 5 24 [2, 2, 2, 2, 3, 3, 83, 1093]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_83, prime_1093, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_13235309 : Nat.Prime 13235309 :=
  lucasList 13235309 2 24 [2, 2, 827, 4001]
    ⟨prime_2, prime_2, prime_827, prime_4001, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_13334701 : Nat.Prime 13334701 :=
  lucasList 13334701 6 24 [2, 2, 3, 5, 5, 44449]
    ⟨prime_2, prime_2, prime_3, prime_5, prime_5, prime_44449, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_15152453 : Nat.Prime 15152453 :=
  lucasList 15152453 11 24 [2, 2, 7, 41, 67, 197]
    ⟨prime_2, prime_2, prime_7, prime_41, prime_67, prime_197, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_15358129 : Nat.Prime 15358129 :=
  lucasList 15358129 7 24 [2, 2, 2, 2, 3, 53, 6037]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_53, prime_6037, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_16412467 : Nat.Prime 16412467 :=
  lucasList 16412467 3 24 [2, 3, 7, 19, 131, 157]
    ⟨prime_2, prime_3, prime_7, prime_19, prime_131, prime_157, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_16452031 : Nat.Prime 16452031 :=
  lucasList 16452031 13 24 [2, 3, 5, 7, 157, 499]
    ⟨prime_2, prime_3, prime_5, prime_7, prime_157, prime_499, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_17325013 : Nat.Prime 17325013 :=
  lucasList 17325013 7 25 [2, 2, 3, 103, 107, 131]
    ⟨prime_2, prime_2, prime_3, prime_103, prime_107, prime_131, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_20054767 : Nat.Prime 20054767 :=
  lucasList 20054767 3 25 [2, 3, 19, 175919]
    ⟨prime_2, prime_3, prime_19, prime_175919, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_23492723 : Nat.Prime 23492723 :=
  lucasList 23492723 2 25 [2, 11, 1067851]
    ⟨prime_2, prime_11, prime_1067851, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_23650061 : Nat.Prime 23650061 :=
  lucasList 23650061 3 25 [2, 2, 5, 7, 17, 19, 523]
    ⟨prime_2, prime_2, prime_5, prime_7, prime_17, prime_19, prime_523, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_25173179 : Nat.Prime 25173179 :=
  lucasList 25173179 2 25 [2, 23, 31, 127, 139]
    ⟨prime_2, prime_23, prime_31, prime_127, prime_139, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_29247661 : Nat.Prime 29247661 :=
  lucasList 29247661 14 25 [2, 2, 3, 3, 5, 13, 29, 431]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_5, prime_13, prime_29, prime_431, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_29491321 : Nat.Prime 29491321 :=
  lucasList 29491321 17 25 [2, 2, 2, 3, 5, 53, 4637]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_5, prime_53, prime_4637, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_34110701 : Nat.Prime 34110701 :=
  lucasList 34110701 15 26 [2, 2, 5, 5, 13, 19, 1381]
    ⟨prime_2, prime_2, prime_5, prime_5, prime_13, prime_19, prime_1381, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_36558773 : Nat.Prime 36558773 :=
  lucasList 36558773 2 26 [2, 2, 17, 43, 12503]
    ⟨prime_2, prime_2, prime_17, prime_43, prime_12503, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_42875177 : Nat.Prime 42875177 :=
  lucasList 42875177 3 26 [2, 2, 2, 41, 67, 1951]
    ⟨prime_2, prime_2, prime_2, prime_41, prime_67, prime_1951, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_43249589 : Nat.Prime 43249589 :=
  lucasList 43249589 3 26 [2, 2, 31, 41, 47, 181]
    ⟨prime_2, prime_2, prime_31, prime_41, prime_47, prime_181, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_45008489 : Nat.Prime 45008489 :=
  lucasList 45008489 6 26 [2, 2, 2, 7, 41, 19603]
    ⟨prime_2, prime_2, prime_2, prime_7, prime_41, prime_19603, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_47392381 : Nat.Prime 47392381 :=
  lucasList 47392381 6 26 [2, 2, 3, 3, 5, 7, 29, 1297]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_5, prime_7, prime_29, prime_1297, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_69394447 : Nat.Prime 69394447 :=
  lucasList 69394447 3 27 [2, 3, 3, 11, 67, 5231]
    ⟨prime_2, prime_3, prime_3, prime_11, prime_67, prime_5231, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_69581623 : Nat.Prime 69581623 :=
  lucasList 69581623 5 27 [2, 3, 11, 1054267]
    ⟨prime_2, prime_3, prime_11, prime_1054267, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_106979941 : Nat.Prime 106979941 :=
  lucasList 106979941 6 27 [2, 2, 3, 3, 3, 3, 5, 66037]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_3, prime_5, prime_66037, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_107367629 : Nat.Prime 107367629 :=
  lucasList 107367629 3 27 [2, 2, 29, 113, 8191]
    ⟨prime_2, prime_2, prime_29, prime_113, prime_8191, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_148587949 : Nat.Prime 148587949 :=
  lucasList 148587949 6 28 [2, 2, 3, 3, 61, 71, 953]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_61, prime_71, prime_953, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_168410989 : Nat.Prime 168410989 :=
  lucasList 168410989 7 28 [2, 2, 3, 3, 3, 3, 519787]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_3, prime_519787, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_178978823 : Nat.Prime 178978823 :=
  lucasList 178978823 5 28 [2, 11, 17, 19, 89, 283]
    ⟨prime_2, prime_11, prime_17, prime_19, prime_89, prime_283, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_184481113 : Nat.Prime 184481113 :=
  lucasList 184481113 15 28 [2, 2, 2, 3, 37, 83, 2503]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_37, prime_83, prime_2503, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_231769777 : Nat.Prime 231769777 :=
  lucasList 231769777 5 28 [2, 2, 2, 2, 3, 7, 37, 103, 181]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_7, prime_37, prime_103, prime_181, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_248055361 : Nat.Prime 248055361 :=
  lucasList 248055361 13 28 [2, 2, 2, 2, 2, 2, 3, 5, 7, 36913]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_5, prime_7, prime_36913, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_311570027 : Nat.Prime 311570027 :=
  lucasList 311570027 2 29 [2, 29, 31, 149, 1163]
    ⟨prime_2, prime_29, prime_31, prime_149, prime_1163, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_369307553 : Nat.Prime 369307553 :=
  lucasList 369307553 3 29 [2, 2, 2, 2, 2, 11540861]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_11540861, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_520379897 : Nat.Prime 520379897 :=
  lucasList 520379897 3 29 [2, 2, 2, 103, 631529]
    ⟨prime_2, prime_2, prime_2, prime_103, prime_631529, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_536903681 : Nat.Prime 536903681 :=
  lucasList 536903681 7 30 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 29, 113]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_5, prime_29, prime_113, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_568210697 : Nat.Prime 568210697 :=
  lucasList 568210697 3 30 [2, 2, 2, 83, 855739]
    ⟨prime_2, prime_2, prime_2, prime_83, prime_855739, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_586477649 : Nat.Prime 586477649 :=
  lucasList 586477649 3 30 [2, 2, 2, 2, 53, 181, 3821]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_53, prime_181, prime_3821, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_715827883 : Nat.Prime 715827883 :=
  lucasList 715827883 5 30 [2, 3, 7, 11, 31, 151, 331]
    ⟨prime_2, prime_3, prime_7, prime_11, prime_31, prime_151, prime_331, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_869467061 : Nat.Prime 869467061 :=
  lucasList 869467061 3 30 [2, 2, 5, 7, 11, 151, 3739]
    ⟨prime_2, prime_2, prime_5, prime_7, prime_11, prime_151, prime_3739, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_916978591 : Nat.Prime 916978591 :=
  lucasList 916978591 11 30 [2, 3, 3, 3, 5, 11, 59, 5233]
    ⟨prime_2, prime_3, prime_3, prime_3, prime_5, prime_11, prime_59, prime_5233, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_1182468601 : Nat.Prime 1182468601 :=
  lucasList 1182468601 14 31 [2, 2, 2, 3, 3, 5, 5, 73, 8999]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_3, prime_5, prime_5, prime_73, prime_8999, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_1326700741 : Nat.Prime 1326700741 :=
  lucasList 1326700741 13 31 [2, 2, 3, 5, 17, 17, 76511]
    ⟨prime_2, prime_2, prime_3, prime_5, prime_17, prime_17, prime_76511, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_1653701519 : Nat.Prime 1653701519 :=
  lucasList 1653701519 7 31 [2, 7, 19, 23, 137, 1973]
    ⟨prime_2, prime_7, prime_19, prime_23, prime_137, prime_1973, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_2559066073 : Nat.Prime 2559066073 :=
  lucasList 2559066073 15 32 [2, 2, 2, 3, 19, 67, 83761]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_19, prime_67, prime_83761, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3019242689 : Nat.Prime 3019242689 :=
  lucasList 3019242689 6 32 [2, 2, 2, 2, 2, 2, 7, 11, 612671]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_7, prime_11, prime_612671, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3555339061 : Nat.Prime 3555339061 :=
  lucasList 3555339061 6 32 [2, 2, 3, 5, 7, 7, 7, 13, 97, 137]
    ⟨prime_2, prime_2, prime_3, prime_5, prime_7, prime_7, prime_7, prime_13, prime_97, prime_137, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_4959325597 : Nat.Prime 4959325597 :=
  lucasList 4959325597 6 33 [2, 2, 3, 23, 97, 185243]
    ⟨prime_2, prime_2, prime_3, prime_23, prime_97, prime_185243, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_4977454861 : Nat.Prime 4977454861 :=
  lucasList 4977454861 13 33 [2, 2, 3, 3, 3, 3, 5, 7, 31, 14159]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_3, prime_5, prime_7, prime_31, prime_14159, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_4999465853 : Nat.Prime 4999465853 :=
  lucasList 4999465853 3 33 [2, 2, 31, 71, 567863]
    ⟨prime_2, prime_2, prime_31, prime_71, prime_567863, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_5585522857 : Nat.Prime 5585522857 :=
  lucasList 5585522857 5 33 [2, 2, 2, 3, 17, 71, 192817]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_17, prime_71, prime_192817, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_7484047069 : Nat.Prime 7484047069 :=
  lucasList 7484047069 10 33 [2, 2, 3, 47, 283, 46889]
    ⟨prime_2, prime_2, prime_3, prime_47, prime_283, prime_46889, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_9491060093 : Nat.Prime 9491060093 :=
  lucasList 9491060093 3 34 [2, 2, 101, 23492723]
    ⟨prime_2, prime_2, prime_101, prime_23492723, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_10686744839 : Nat.Prime 10686744839 :=
  lucasList 10686744839 7 34 [2, 7, 11, 69394447]
    ⟨prime_2, prime_7, prime_11, prime_69394447, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_19707683773 : Nat.Prime 19707683773 :=
  lucasList 19707683773 5 35 [2, 2, 3, 7, 7, 7, 17, 281651]
    ⟨prime_2, prime_2, prime_3, prime_7, prime_7, prime_7, prime_17, prime_281651, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_27920807689 : Nat.Prime 27920807689 :=
  lucasList 27920807689 7 35 [2, 2, 2, 3, 29, 37, 1084219]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_29, prime_37, prime_1084219, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_40388473189 : Nat.Prime 40388473189 :=
  lucasList 40388473189 10 36 [2, 2, 3, 3, 7, 29, 73, 75707]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_7, prime_29, prime_73, prime_75707, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_46202197673 : Nat.Prime 46202197673 :=
  lucasList 46202197673 3 36 [2, 2, 2, 83, 69581623]
    ⟨prime_2, prime_2, prime_2, prime_83, prime_69581623, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_53567812937 : Nat.Prime 53567812937 :=
  lucasList 53567812937 3 36 [2, 2, 2, 11, 37, 16452031]
    ⟨prime_2, prime_2, prime_2, prime_11, prime_37, prime_16452031, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_104399276341 : Nat.Prime 104399276341 :=
  lucasList 104399276341 6 37 [2, 2, 3, 5, 59, 29491321]
    ⟨prime_2, prime_2, prime_3, prime_5, prime_59, prime_29491321, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_112756658491 : Nat.Prime 112756658491 :=
  lucasList 112756658491 2 37 [2, 3, 3, 5, 7, 178978823]
    ⟨prime_2, prime_3, prime_3, prime_5, prime_7, prime_178978823, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_118750098349 : Nat.Prime 118750098349 :=
  lucasList 118750098349 6 37 [2, 2, 3, 3, 7, 73, 101, 63913]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_7, prime_73, prime_101, prime_63913, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_146919792181 : Nat.Prime 146919792181 :=
  lucasList 146919792181 10 38 [2, 2, 3, 5, 7, 6121, 57149]
    ⟨prime_2, prime_2, prime_3, prime_5, prime_7, prime_6121, prime_57149, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_209957719973 : Nat.Prime 209957719973 :=
  lucasList 209957719973 14 38 [2, 2, 7, 7, 11, 13, 17, 83, 5309]
    ⟨prime_2, prime_2, prime_7, prime_7, prime_11, prime_13, prime_17, prime_83, prime_5309, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_275415303169 : Nat.Prime 275415303169 :=
  lucasList 275415303169 7 39 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 19, 174763]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_3, prime_3, prime_19, prime_174763, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_368140581013 : Nat.Prime 368140581013 :=
  lucasList 368140581013 6 39 [2, 2, 3, 61, 12973, 38767]
    ⟨prime_2, prime_2, prime_3, prime_61, prime_12973, prime_38767, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_394563864677 : Nat.Prime 394563864677 :=
  lucasList 394563864677 3 39 [2, 2, 97, 14831, 68567]
    ⟨prime_2, prime_2, prime_97, prime_14831, prime_68567, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_415878438361 : Nat.Prime 415878438361 :=
  lucasList 415878438361 17 39 [2, 2, 2, 3, 5, 7, 11, 45008489]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_5, prime_7, prime_11, prime_45008489, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_472287102421 : Nat.Prime 472287102421 :=
  lucasList 472287102421 10 39 [2, 2, 3, 5, 7, 17, 31, 41, 71, 733]
    ⟨prime_2, prime_2, prime_3, prime_5, prime_7, prime_17, prime_31, prime_41, prime_71, prime_733, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_667055378149 : Nat.Prime 667055378149 :=
  lucasList 667055378149 6 40 [2, 2, 3, 61, 251, 1049, 3461]
    ⟨prime_2, prime_2, prime_3, prime_61, prime_251, prime_1049, prime_3461, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_1100639243449 : Nat.Prime 1100639243449 :=
  lucasList 1100639243449 13 41 [2, 2, 2, 3, 3, 3, 3, 113, 191, 78697]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_3, prime_3, prime_3, prime_113, prime_191, prime_78697, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_1759217765581 : Nat.Prime 1759217765581 :=
  lucasList 1759217765581 6 41 [2, 2, 3, 3, 3, 5, 11, 31, 41, 43, 5419]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_5, prime_11, prime_31, prime_41, prime_43, prime_5419, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_2932031007403 : Nat.Prime 2932031007403 :=
  lucasList 2932031007403 3 42 [2, 3, 7, 7, 43, 127, 337, 5419]
    ⟨prime_2, prime_3, prime_7, prime_7, prime_43, prime_127, prime_337, prime_5419, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_3630105520141 : Nat.Prime 3630105520141 :=
  lucasList 3630105520141 6 42 [2, 2, 3, 5, 11, 269, 397, 51503]
    ⟨prime_2, prime_2, prime_3, prime_5, prime_11, prime_269, prime_397, prime_51503, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_4981857697937 : Nat.Prime 4981857697937 :=
  lucasList 4981857697937 5 43 [2, 2, 2, 2, 7, 7, 127, 337, 148471]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_7, prime_7, prime_127, prime_337, prime_148471, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_5218735279937 : Nat.Prime 5218735279937 :=
  lucasList 5218735279937 3 43 [2, 2, 2, 2, 2, 2, 61, 101, 13235309]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_61, prime_101, prime_13235309, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_5364759977671 : Nat.Prime 5364759977671 :=
  lucasList 5364759977671 6 43 [2, 3, 5, 37, 2801, 1725497]
    ⟨prime_2, prime_3, prime_5, prime_37, prime_2801, prime_1725497, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_5415624023749 : Nat.Prime 5415624023749 :=
  lucasList 5415624023749 6 43 [2, 2, 3, 17, 23, 89, 12968821]
    ⟨prime_2, prime_2, prime_3, prime_17, prime_23, prime_89, prime_12968821, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_7390441040441 : Nat.Prime 7390441040441 :=
  lucasList 7390441040441 3 43 [2, 2, 2, 5, 593, 311570027]
    ⟨prime_2, prime_2, prime_2, prime_5, prime_593, prime_311570027, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_8174912477117 : Nat.Prime 8174912477117 :=
  lucasList 8174912477117 3 43 [2, 2, 7, 11, 107, 248055361]
    ⟨prime_2, prime_2, prime_7, prime_11, prime_107, prime_248055361, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_8463901912489 : Nat.Prime 8463901912489 :=
  lucasList 8463901912489 17 43 [2, 2, 2, 3, 3, 11, 10686744839]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_3, prime_11, prime_10686744839, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_9739278030221 : Nat.Prime 9739278030221 :=
  lucasList 9739278030221 3 44 [2, 2, 5, 17, 17, 67, 2371, 10607]
    ⟨prime_2, prime_2, prime_5, prime_17, prime_17, prime_67, prime_2371, prime_10607, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_10772254113289 : Nat.Prime 10772254113289 :=
  lucasList 10772254113289 19 44 [2, 2, 2, 3, 17, 83, 379, 839323]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_17, prime_83, prime_379, prime_839323, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_14780882080883 : Nat.Prime 14780882080883 :=
  lucasList 14780882080883 2 44 [2, 7390441040441]
    ⟨prime_2, prime_7390441040441, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_15975607282273 : Nat.Prime 15975607282273 :=
  lucasList 15975607282273 5 44 [2, 2, 2, 2, 2, 3, 3, 11, 11177, 451177]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_11, prime_11177, prime_451177, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_17637260034881 : Nat.Prime 17637260034881 :=
  lucasList 17637260034881 3 45 [2, 2, 2, 2, 2, 2, 5, 97, 568210697]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_5, prime_97, prime_568210697, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_23528569104401 : Nat.Prime 23528569104401 :=
  lucasList 23528569104401 3 45 [2, 2, 2, 2, 5, 5, 67, 107, 199, 41231]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_5, prime_5, prime_67, prime_107, prime_199, prime_41231, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_70334392823809 : Nat.Prime 70334392823809 :=
  lucasList 70334392823809 19 46 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 23, 89, 2796203]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_23, prime_89, prime_2796203, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_76096559910757 : Nat.Prime 76096559910757 :=
  lucasList 76096559910757 5 47 [2, 2, 3, 7, 11, 223, 369307553]
    ⟨prime_2, prime_2, prime_3, prime_7, prime_11, prime_223, prime_369307553, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_108140989558681 : Nat.Prime 108140989558681 :=
  lucasList 108140989558681 17 47 [2, 2, 2, 3, 3, 5, 13, 683, 1433, 23609]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_3, prime_5, prime_13, prime_683, prime_1433, prime_23609, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_140737471578113 : Nat.Prime 140737471578113 :=
  lucasList 140737471578113 3 47 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 47, 178481]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_47, prime_178481, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_159008132938211 : Nat.Prime 159008132938211 :=
  lucasList 159008132938211 2 48 [2, 5, 23, 31, 6829, 3265673]
    ⟨prime_2, prime_5, prime_23, prime_31, prime_6829, prime_3265673, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_600503817460697 : Nat.Prime 600503817460697 :=
  lucasList 600503817460697 3 50 [2, 2, 2, 101, 127549, 5826763]
    ⟨prime_2, prime_2, prime_2, prime_101, prime_127549, prime_5826763, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_649301712182209 : Nat.Prime 649301712182209 :=
  lucasList 649301712182209 13 50 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 73, 15727, 109097]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_3, prime_3, prime_73, prime_15727, prime_109097, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_951088215727633 : Nat.Prime 951088215727633 :=
  lucasList 951088215727633 5 50 [2, 2, 2, 2, 3, 31, 25391, 25173179]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_31, prime_25391, prime_25173179, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_1041815865690181 : Nat.Prime 1041815865690181 :=
  lucasList 1041815865690181 10 50 [2, 2, 3, 3, 3, 3, 3, 3, 5, 7, 509, 20054767]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_5, prime_7, prime_509, prime_20054767, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_1801439824104653 : Nat.Prime 1801439824104653 :=
  lucasList 1801439824104653 3 51 [2, 2, 31, 53, 157, 601, 1613, 1801]
    ⟨prime_2, prime_2, prime_31, prime_53, prime_157, prime_601, prime_1613, prime_1801, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_8861085190774909 : Nat.Prime 8861085190774909 :=
  lucasList 8861085190774909 6 53 [2, 2, 3, 3, 7, 13, 1543, 2953, 593627]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_7, prime_13, prime_1543, prime_2953, prime_593627, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_22170214192500421 : Nat.Prime 22170214192500421 :=
  lucasList 22170214192500421 6 55 [2, 2, 3, 5, 29, 113, 112756658491]
    ⟨prime_2, prime_2, prime_3, prime_5, prime_29, prime_113, prime_112756658491, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_143675413657196977 : Nat.Prime 143675413657196977 :=
  lucasList 143675413657196977 5 57 [2, 2, 2, 2, 3, 3, 547, 1103, 1653701519]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_547, prime_1103, prime_1653701519, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_148067197374074653 : Nat.Prime 148067197374074653 :=
  lucasList 148067197374074653 5 58 [2, 2, 3, 3, 3, 83, 239, 4211, 16412467]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_83, prime_239, prime_4211, prime_16412467, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_276696631250953741 : Nat.Prime 276696631250953741 :=
  lucasList 276696631250953741 6 58 [2, 2, 3, 3, 5, 19, 3041, 100297, 265261]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_5, prime_19, prime_3041, prime_100297, prime_265261, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_473000157711296729 : Nat.Prime 473000157711296729 :=
  lucasList 473000157711296729 3 59 [2, 2, 2, 103, 107, 5364759977671]
    ⟨prime_2, prime_2, prime_2, prime_103, prime_107, prime_5364759977671, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_556338525912325157 : Nat.Prime 556338525912325157 :=
  lucasList 556338525912325157 3 59 [2, 2, 7, 11, 13, 37, 658303, 5704499]
    ⟨prime_2, prime_2, prime_7, prime_11, prime_13, prime_37, prime_658303, prime_5704499, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_2416923620660807201 : Nat.Prime 2416923620660807201 :=
  lucasList 2416923620660807201 3 62 [2, 2, 2, 2, 2, 5, 5, 19, 159008132938211]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_5, prime_5, prime_19, prime_159008132938211, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_4611545283086450689 : Nat.Prime 4611545283086450689 :=
  lucasList 4611545283086450689 11 62 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 31, 151, 715827883]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_7, prime_31, prime_151, prime_715827883, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_7226904352843746841 : Nat.Prime 7226904352843746841 :=
  lucasList 7226904352843746841 11 63 [2, 2, 2, 3, 5, 17, 41, 1613, 53567812937]
    ⟨prime_2, prime_2, prime_2, prime_3, prime_5, prime_17, prime_41, prime_1613, prime_53567812937, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_53425037363873248657 : Nat.Prime 53425037363873248657 :=
  lucasList 53425037363873248657 5 66 [2, 2, 2, 2, 3, 3, 11, 31, 101, 10772254113289]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_11, prime_31, prime_101, prime_10772254113289, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_381364611866507317969 : Nat.Prime 381364611866507317969 :=
  lucasList 381364611866507317969 11 69 [2, 2, 2, 2, 3, 3, 79, 36558773, 916978591]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_79, prime_36558773, prime_916978591, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_9444732965601851473921 : Nat.Prime 9444732965601851473921 :=
  lucasList 9444732965601851473921 23 73 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 13, 19, 37, 73, 109]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_3, prime_3, prime_3, prime_5, prime_7, prime_13, prime_19, prime_37, prime_73, prime_109, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_117070097457656623005977 : Nat.Prime 117070097457656623005977 :=
  lucasList 117070097457656623005977 3 77 [2, 2, 2, 59, 103, 162917, 14780882080883]
    ⟨prime_2, prime_2, prime_2, prime_59, prime_103, prime_162917, prime_14780882080883, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_579017791994999956106149 : Nat.Prime 579017791994999956106149 :=
  lucasList 579017791994999956106149 6 79 [2, 2, 3, 3, 3, 3, 3, 3, 3, 89, 109, 6199, 1100639243449]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_3, prime_89, prime_109, prime_6199, prime_1100639243449, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

private theorem prime_604462909806215075725313 : Nat.Prime 604462909806215075725313 :=
  lucasList 604462909806215075725313 3 79 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 79, 8191, 121369]
    ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_7, prime_79, prime_8191, prime_121369, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
private theorem prime_123794003928545064364330189 : Nat.Prime 123794003928545064364330189 :=
  lucasList 123794003928545064364330189 6 87 [2, 2, 3, 3, 23, 89, 397, 683, 2113, 2932031007403]
    ⟨prime_2, prime_2, prime_3, prime_3, prime_23, prime_89, prime_397, prime_683, prime_2113, prime_2932031007403, trivial⟩
    (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
private theorem prime_37866809061660057264219253397 : Nat.Prime 37866809061660057264219253397 :=
  lucasList 37866809061660057264219253397 3 95 [2, 2, 19, 107, 353, 91813, 143675413657196977]
    ⟨prime_2, prime_2, prime_19, prime_107, prime_353, prime_91813, prime_143675413657196977, trivial⟩
    (by decide) (by decide) (by decide) (by decide)


private def BoundsCase (k : ℕ) : Prop :=
  ∀ p ∈ (2^k+1 : ℕ).primeFactors, ∀ q ∈ (2^k+1 : ℕ).primeFactors,
    73 < p → p ≤ q → Nat.gcd ((p-1)/2) ((q-1)/2) = k →
    ∀ n : ℕ, n % 2 = 1 → p*q ≠ 4+n^2

private def pairsChecked (k : ℕ) (xs : List ℕ) : Bool :=
  xs.all fun p => xs.all fun q => decide (73 < p → p ≤ q →
    Nat.gcd ((p-1)/2) ((q-1)/2) = k →
      (p*q-4).sqrt ^ 2 ≠ p*q-4)

private theorem checkedBoundsCase (k : ℕ) (xs : List ℕ)
    (product_eq : xs.prod = 2^k+1)
    (primes : ∀ a ∈ xs, Nat.Prime a)
    (checked : pairsChecked k xs = true) : BoundsCase k := by
  intro p hp q hq h73 hpq hg n _hn he
  have covers (v : ℕ) (hv : v ∈ (2^k+1 : ℕ).primeFactors) : v ∈ xs := by
    obtain ⟨hvprime, hvdvd, _⟩ := Nat.mem_primeFactors.mp hv
    exact mem_list_primes_of_dvd_prod hvprime.prime
      (fun a ha => (primes a ha).prime) (product_eq.symm ▸ hvdvd)
  simp only [pairsChecked, List.all_eq_true, decide_eq_true_eq] at checked
  have hbad := checked p (covers p hp) q (covers q hq) h73 hpq hg
  have hsq : p*q-4 = n^2 := by omega
  exact hbad (by rw [hsq, Nat.sqrt_eq'])

private theorem boundsCase_10 : BoundsCase 10 := by
  apply checkedBoundsCase 10 [5, 5, 41]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_5, prime_41⟩
  · decide +kernel

private theorem boundsCase_14 : BoundsCase 14 := by
  apply checkedBoundsCase 14 [5, 29, 113]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_29, prime_113⟩
  · decide +kernel

private theorem boundsCase_18 : BoundsCase 18 := by
  apply checkedBoundsCase 18 [5, 13, 37, 109]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_13, prime_37, prime_109⟩
  · decide +kernel

private theorem boundsCase_22 : BoundsCase 22 := by
  apply checkedBoundsCase 22 [5, 397, 2113]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_397, prime_2113⟩
  · decide +kernel

private theorem boundsCase_26 : BoundsCase 26 := by
  apply checkedBoundsCase 26 [5, 53, 157, 1613]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_53, prime_157, prime_1613⟩
  · decide +kernel

private theorem boundsCase_30 : BoundsCase 30 := by
  apply checkedBoundsCase 30 [5, 5, 13, 41, 61, 1321]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_5, prime_13, prime_41, prime_61, prime_1321⟩
  · decide +kernel

private theorem boundsCase_34 : BoundsCase 34 := by
  apply checkedBoundsCase 34 [5, 137, 953, 26317]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_137, prime_953, prime_26317⟩
  · decide +kernel

private theorem boundsCase_38 : BoundsCase 38 := by
  apply checkedBoundsCase 38 [5, 229, 457, 525313]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_229, prime_457, prime_525313⟩
  · decide +kernel

private theorem boundsCase_42 : BoundsCase 42 := by
  apply checkedBoundsCase 42 [5, 13, 29, 113, 1429, 14449]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_13, prime_29, prime_113, prime_1429, prime_14449⟩
  · decide +kernel

private theorem boundsCase_46 : BoundsCase 46 := by
  apply checkedBoundsCase 46 [5, 277, 1013, 1657, 30269]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_277, prime_1013, prime_1657, prime_30269⟩
  · decide +kernel

private theorem boundsCase_50 : BoundsCase 50 := by
  apply checkedBoundsCase 50 [5, 5, 5, 41, 101, 8101, 268501]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_5, prime_5, prime_41, prime_101, prime_8101, prime_268501⟩
  · decide +kernel

private theorem boundsCase_54 : BoundsCase 54 := by
  apply checkedBoundsCase 54 [5, 13, 37, 109, 246241, 279073]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_13, prime_37, prime_109, prime_246241, prime_279073⟩
  · decide +kernel

private theorem boundsCase_58 : BoundsCase 58 := by
  apply checkedBoundsCase 58 [5, 107367629, 536903681]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_107367629, prime_536903681⟩
  · decide +kernel

private theorem boundsCase_62 : BoundsCase 62 := by
  apply checkedBoundsCase 62 [5, 5581, 8681, 49477, 384773]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_5581, prime_8681, prime_49477, prime_384773⟩
  · decide +kernel

private theorem boundsCase_66 : BoundsCase 66 := by
  apply checkedBoundsCase 66 [5, 13, 397, 2113, 312709, 4327489]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_13, prime_397, prime_2113, prime_312709, prime_4327489⟩
  · decide +kernel

private theorem boundsCase_70 : BoundsCase 70 := by
  apply checkedBoundsCase 70 [5, 5, 29, 41, 113, 7416361, 47392381]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_5, prime_29, prime_41, prime_113, prime_7416361, prime_47392381⟩
  · decide +kernel

private theorem boundsCase_74 : BoundsCase 74 := by
  apply checkedBoundsCase 74 [5, 149, 593, 184481113, 231769777]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_149, prime_593, prime_184481113, prime_231769777⟩
  · decide +kernel

private theorem boundsCase_78 : BoundsCase 78 := by
  apply checkedBoundsCase 78 [5, 13, 13, 53, 157, 313, 1249, 1613, 3121, 21841]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_13, prime_13, prime_53, prime_157, prime_313, prime_1249, prime_1613, prime_3121, prime_21841⟩
  · decide +kernel

private theorem boundsCase_82 : BoundsCase 82 := by
  apply checkedBoundsCase 82 [5, 10169, 181549, 12112549, 43249589]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_10169, prime_181549, prime_12112549, prime_43249589⟩
  · decide +kernel

private theorem boundsCase_86 : BoundsCase 86 := by
  apply checkedBoundsCase 86 [5, 173, 101653, 500177, 1759217765581]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_173, prime_101653, prime_500177, prime_1759217765581⟩
  · decide +kernel

private theorem boundsCase_90 : BoundsCase 90 := by
  apply checkedBoundsCase 90 [5, 5, 13, 37, 41, 61, 109, 181, 1321, 54001, 29247661]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_5, prime_13, prime_37, prime_41, prime_61, prime_109, prime_181, prime_1321, prime_54001, prime_29247661⟩
  · decide +kernel

private theorem boundsCase_94 : BoundsCase 94 := by
  apply checkedBoundsCase 94 [5, 3761, 7484047069, 140737471578113]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_3761, prime_7484047069, prime_140737471578113⟩
  · decide +kernel

private theorem boundsCase_98 : BoundsCase 98 := by
  apply checkedBoundsCase 98 [5, 29, 113, 197, 19707683773, 4981857697937]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_29, prime_113, prime_197, prime_19707683773, prime_4981857697937⟩
  · decide +kernel

private theorem boundsCase_102 : BoundsCase 102 := by
  apply checkedBoundsCase 102 [5, 13, 137, 409, 953, 3061, 13669, 26317, 1326700741]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_13, prime_137, prime_409, prime_953, prime_3061, prime_13669, prime_26317, prime_1326700741⟩
  · decide +kernel

private theorem boundsCase_106 : BoundsCase 106 := by
  apply checkedBoundsCase 106 [5, 15358129, 586477649, 1801439824104653]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_15358129, prime_586477649, prime_1801439824104653⟩
  · decide +kernel

private theorem boundsCase_110 : BoundsCase 110 := by
  apply checkedBoundsCase 110 [5, 5, 41, 397, 2113, 415878438361, 3630105520141]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_5, prime_41, prime_397, prime_2113, prime_415878438361, prime_3630105520141⟩
  · decide +kernel

private theorem boundsCase_114 : BoundsCase 114 := by
  apply checkedBoundsCase 114 [5, 13, 229, 457, 131101, 160969, 525313, 275415303169]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_13, prime_229, prime_457, prime_131101, prime_160969, prime_525313, prime_275415303169⟩
  · decide +kernel

private theorem boundsCase_118 : BoundsCase 118 := by
  apply checkedBoundsCase 118 [5, 1181, 3541, 157649, 174877, 5521693, 104399276341]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_1181, prime_3541, prime_157649, prime_174877, prime_5521693, prime_104399276341⟩
  · decide +kernel

private theorem boundsCase_122 : BoundsCase 122 := by
  apply checkedBoundsCase 122 [5, 733, 1709, 3456749, 368140581013, 667055378149]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_733, prime_1709, prime_3456749, prime_368140581013, prime_667055378149⟩
  · decide +kernel

private theorem boundsCase_126 : BoundsCase 126 := by
  apply checkedBoundsCase 126 [5, 13, 29, 37, 109, 113, 1429, 14449, 40388473189, 118750098349]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_13, prime_29, prime_37, prime_109, prime_113, prime_1429, prime_14449, prime_40388473189, prime_118750098349⟩
  · decide +kernel

private theorem boundsCase_130 : BoundsCase 130 := by
  apply checkedBoundsCase 130 [5, 5, 41, 53, 157, 521, 1613, 51481, 34110701, 108140989558681]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_5, prime_41, prime_53, prime_157, prime_521, prime_1613, prime_51481, prime_34110701, prime_108140989558681⟩
  · decide +kernel

private theorem boundsCase_134 : BoundsCase 134 := by
  apply checkedBoundsCase 134 [5, 269, 15152453, 42875177, 2559066073, 9739278030221]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_269, prime_15152453, prime_42875177, prime_2559066073, prime_9739278030221⟩
  · decide +kernel

private theorem boundsCase_138 : BoundsCase 138 := by
  apply checkedBoundsCase 138 [5, 13, 277, 1013, 1657, 30269, 5415624023749, 70334392823809]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_13, prime_277, prime_1013, prime_1657, prime_30269, prime_5415624023749, prime_70334392823809⟩
  · decide +kernel

private theorem boundsCase_142 : BoundsCase 142 := by
  apply checkedBoundsCase 142 [5, 569, 148587949, 4999465853, 5585522857, 472287102421]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_569, prime_148587949, prime_4999465853, prime_5585522857, prime_472287102421⟩
  · decide +kernel

private theorem boundsCase_146 : BoundsCase 146 := by
  apply checkedBoundsCase 146 [5, 293, 9929, 649301712182209, 9444732965601851473921]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_293, prime_9929, prime_649301712182209, prime_9444732965601851473921⟩
  · decide +kernel

private theorem boundsCase_150 : BoundsCase 150 := by
  apply checkedBoundsCase 150 [5, 5, 5, 13, 41, 61, 101, 1201, 1321, 8101, 63901, 268501, 13334701, 1182468601]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_5, prime_5, prime_13, prime_41, prime_61, prime_101, prime_1201, prime_1321, prime_8101, prime_63901, prime_268501, prime_13334701, prime_1182468601⟩
  · decide +kernel

private theorem boundsCase_154 : BoundsCase 154 := by
  apply checkedBoundsCase 154 [5, 29, 113, 397, 2113, 8317, 869467061, 3019242689, 76096559910757]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_29, prime_113, prime_397, prime_2113, prime_8317, prime_869467061, prime_3019242689, prime_76096559910757⟩
  · decide +kernel

private theorem boundsCase_158 : BoundsCase 158 := by
  apply checkedBoundsCase 158 [5, 317, 381364611866507317969, 604462909806215075725313]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_317, prime_381364611866507317969, prime_604462909806215075725313⟩
  · decide +kernel

private theorem boundsCase_162 : BoundsCase 162 := by
  apply checkedBoundsCase 162 [5, 13, 37, 109, 246241, 279073, 3618757, 106979941, 168410989, 4977454861]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_13, prime_37, prime_109, prime_246241, prime_279073, prime_3618757, prime_106979941, prime_168410989, prime_4977454861⟩
  · decide +kernel

private theorem boundsCase_166 : BoundsCase 166 := by
  apply checkedBoundsCase 166 [5, 997, 13063537, 46202197673, 209957719973, 148067197374074653]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_997, prime_13063537, prime_46202197673, prime_209957719973, prime_148067197374074653⟩
  · decide +kernel

private theorem boundsCase_170 : BoundsCase 170 := by
  apply checkedBoundsCase 170 [5, 5, 41, 137, 953, 1021, 4421, 26317, 550801, 23650061, 7226904352843746841]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_5, prime_41, prime_137, prime_953, prime_1021, prime_4421, prime_26317, prime_550801, prime_23650061, prime_7226904352843746841⟩
  · decide +kernel

private theorem boundsCase_174 : BoundsCase 174 := by
  apply checkedBoundsCase 174 [5, 13, 349, 29581, 107367629, 536903681, 27920807689, 22170214192500421]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_13, prime_349, prime_29581, prime_107367629, prime_536903681, prime_27920807689, prime_22170214192500421⟩
  · decide +kernel

private theorem boundsCase_178 : BoundsCase 178 := by
  apply checkedBoundsCase 178 [5, 1069, 579017791994999956106149, 123794003928545064364330189]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_1069, prime_579017791994999956106149, prime_123794003928545064364330189⟩
  · decide +kernel

private theorem boundsCase_182 : BoundsCase 182 := by
  apply checkedBoundsCase 182 [5, 29, 53, 113, 157, 1093, 1093, 1613, 4733, 8861085190774909, 556338525912325157]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_29, prime_53, prime_113, prime_157, prime_1093, prime_1093, prime_1613, prime_4733, prime_8861085190774909, prime_556338525912325157⟩
  · decide +kernel

private theorem boundsCase_186 : BoundsCase 186 := by
  apply checkedBoundsCase 186 [5, 13, 373, 5581, 8681, 49477, 384773, 951088215727633, 4611545283086450689]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_13, prime_373, prime_5581, prime_8681, prime_49477, prime_384773, prime_951088215727633, prime_4611545283086450689⟩
  · decide +kernel

private theorem boundsCase_190 : BoundsCase 190 := by
  apply checkedBoundsCase 190 [5, 5, 41, 229, 457, 761, 54721, 525313, 276696631250953741, 2416923620660807201]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_5, prime_41, prime_229, prime_457, prime_761, prime_54721, prime_525313, prime_276696631250953741, prime_2416923620660807201⟩
  · decide +kernel

private theorem boundsCase_194 : BoundsCase 194 := by
  apply checkedBoundsCase 194 [5, 389, 3881, 4657, 5821, 3555339061, 4959325597, 394563864677, 17637260034881]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_389, prime_3881, prime_4657, prime_5821, prime_3555339061, prime_4959325597, prime_394563864677, prime_17637260034881⟩
  · decide +kernel

private theorem boundsCase_198 : BoundsCase 198 := by
  apply checkedBoundsCase 198 [5, 13, 37, 109, 397, 2113, 42373, 235621, 312709, 4327489, 8463901912489, 15975607282273]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_13, prime_37, prime_109, prime_397, prime_2113, prime_42373, prime_235621, prime_312709, prime_4327489, prime_8463901912489, prime_15975607282273⟩
  · decide +kernel

private theorem boundsCase_202 : BoundsCase 202 := by
  apply checkedBoundsCase 202 [5, 809, 9491060093, 5218735279937, 600503817460697, 53425037363873248657]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_809, prime_9491060093, prime_5218735279937, prime_600503817460697, prime_53425037363873248657⟩
  · decide +kernel

private theorem boundsCase_206 : BoundsCase 206 := by
  apply checkedBoundsCase 206 [5, 41201, 17325013, 520379897, 473000157711296729, 117070097457656623005977]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_41201, prime_17325013, prime_520379897, prime_473000157711296729, prime_117070097457656623005977⟩
  · decide +kernel

private theorem boundsCase_210 : BoundsCase 210 := by
  apply checkedBoundsCase 210 [5, 5, 13, 29, 41, 61, 113, 421, 1321, 1429, 14449, 7416361, 47392381, 146919792181, 1041815865690181]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_5, prime_13, prime_29, prime_41, prime_61, prime_113, prime_421, prime_1321, prime_1429, prime_14449, prime_7416361, prime_47392381, prime_146919792181, prime_1041815865690181⟩
  · decide +kernel

private theorem boundsCase_214 : BoundsCase 214 := by
  apply checkedBoundsCase 214 [5, 857, 843589, 8174912477117, 23528569104401, 37866809061660057264219253397]
  · decide +kernel
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨prime_5, prime_857, prime_843589, prime_8174912477117, prime_23528569104401, prime_37866809061660057264219253397⟩
  · decide +kernel

private theorem caseOfModFour {k : ℕ} (hk : k % 4 = 2)
    (hlo : 6 < k) (hhi : k ≤ 214) : BoundsCase k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 4*j+2 := ⟨k/4, by omega⟩
  have hjlo : 2 ≤ j := by omega
  have hjhi : j ≤ 53 := by omega
  interval_cases j
  · exact boundsCase_10
  · exact boundsCase_14
  · exact boundsCase_18
  · exact boundsCase_22
  · exact boundsCase_26
  · exact boundsCase_30
  · exact boundsCase_34
  · exact boundsCase_38
  · exact boundsCase_42
  · exact boundsCase_46
  · exact boundsCase_50
  · exact boundsCase_54
  · exact boundsCase_58
  · exact boundsCase_62
  · exact boundsCase_66
  · exact boundsCase_70
  · exact boundsCase_74
  · exact boundsCase_78
  · exact boundsCase_82
  · exact boundsCase_86
  · exact boundsCase_90
  · exact boundsCase_94
  · exact boundsCase_98
  · exact boundsCase_102
  · exact boundsCase_106
  · exact boundsCase_110
  · exact boundsCase_114
  · exact boundsCase_118
  · exact boundsCase_122
  · exact boundsCase_126
  · exact boundsCase_130
  · exact boundsCase_134
  · exact boundsCase_138
  · exact boundsCase_142
  · exact boundsCase_146
  · exact boundsCase_150
  · exact boundsCase_154
  · exact boundsCase_158
  · exact boundsCase_162
  · exact boundsCase_166
  · exact boundsCase_170
  · exact boundsCase_174
  · exact boundsCase_178
  · exact boundsCase_182
  · exact boundsCase_186
  · exact boundsCase_190
  · exact boundsCase_194
  · exact boundsCase_198
  · exact boundsCase_202
  · exact boundsCase_206
  · exact boundsCase_210
  · exact boundsCase_214

end OMA.MO239499Bound

theorem OMA.solution : OMA.R_mo_239499_R2_H1_R1.H1 := by
  intro k hlo hhi p hp q hq hbig hle hk n hn he
  have hr := OMA.MO239499Bound.half_gcd_mod_four (Nat.mem_primeFactors.mp hp).1
    (Nat.mem_primeFactors.mp hq).1 hbig hle hk hn he
  exact OMA.MO239499Bound.caseOfModFour hr hlo hhi p hp q hq hbig hle hk n hn he
