import erdos_straus_lemmas

/-!
# Standalone Statement Audit (`StatementAudit.lean`)
Restates 21 flagship theorems using ONLY raw Lean `Init`/Mathlib types.
-/

namespace ErdosStrausAudit

theorem audit_mordell24_prime_reduction (N : ℕ)
    (hprimes : ∀ p : ℕ, p.Prime → p ≤ N → p % 24 = 1 →
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        4 * x * y * z = p * (x * y + x * z + y * z)) :
    ∀ n : ℕ, 2 ≤ n → n ≤ N →
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        4 * x * y * z = n * (x * y + x * z + y * z) := by
  exact ErdosStraus.erdos_straus_reduces_to_primes_1mod24 N hprimes

theorem audit_prime_typeI_or_typeII_split (p : ℕ) (hp : p.Prime) :
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4 * x * y * z = p * (x * y + x * z + y * z)) ↔
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ ¬ (p ∣ x) ∧ ¬ (p ∣ y) ∧ (p ∣ z) ∧
      4 * x * y * z = p * (x * y + x * z + y * z)) ∨
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ ¬ (p ∣ x) ∧ (p ∣ y) ∧ (p ∣ z) ∧
      4 * x * y * z = p * (x * y + x * z + y * z)) := by
  exact ErdosStraus.es_prime_iff_typeI_or_typeII p hp

theorem audit_typeI_valid_rat (p a b c d e : ℕ)
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h1 : 4 * a * b * d = p * e + 1) (h2 : a + b = c * e) :
    (4 : ℚ) / p =
      1 / (d * c * a : ℚ) + 1 / (d * c * b : ℚ) + 1 / (p * a * b * d : ℚ) := by
  exact ErdosStraus.typeI_valid_rat p a b c d e hp ha hb hc hd h1 h2

theorem audit_typeII_valid_rat (p a b c d e : ℕ)
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h1 : 4 * a * b * d = p + e) (h2 : a + b = c * e) :
    (4 : ℚ) / p =
      1 / (d * a * b : ℚ) + 1 / (p * d * c * a : ℚ) + 1 / (p * d * c * b : ℚ) := by
  exact ErdosStraus.typeII_valid_rat p a b c d e hp ha hb hc hd h1 h2

theorem audit_coppersmith_a1_strict_in_bound (M b : ℝ)
    (hu : 1 < M - 1) (huv : M - 1 < M * b - 1) :
    let u := M - 1
    let v := M * b - 1
    let N := u * v
    let β := Real.log v / Real.log N
    Real.log b / (β ^ 2 * Real.log N) < 1 := by
  exact ErdosStraus.coppersmith_a1_strict_in_bound M b hu huv

theorem audit_pure_qr_complete_obstruction {q : ℕ} [Fact q.Prime] (hq3 : q % 4 = 3)
    (M : ℕ) (hM : 0 < M)
    (hpure : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ M → ℓ ≠ q ∧ IsSquare (ℓ : ZMod q)) :
    ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * b ∣ M ∧ q ∣ (a + b) := by
  exact @ErdosStraus.pure_qr_complete_obstruction q _ hq3 M hM hpure

theorem audit_two_gen_qr_zero_additive_avoidance (q M ℓ : ℕ)
    (hq : q.Prime) (hq8 : q % 8 = 7)
    (hgen : ∀ x : ZMod q, x ≠ 0 → IsSquare x → ∃ n : ℕ, n < (q - 1) / 2 ∧ (2 : ZMod q) ^ n = x)
    (h2t : 2 ^ ((q - 3) / 4) ∣ M) (hqndvd : ¬ (q ∣ M))
    (hℓp : ℓ.Prime) (hℓdvd : ℓ ∣ M) (hqnr : ¬ IsSquare (ℓ : ZMod q)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * b ∣ M ∧ q ∣ (a + b) := by
  exact ErdosStraus.two_gen_qr_zero_additive_avoidance q M ℓ hq hq8 hgen h2t hqndvd hℓp hℓdvd hqnr

theorem audit_dahan_lemma42_prime_residues_le_half (m M : ℕ) [NeZero m] (hM : 0 < M)
    (hNoDiv : ∀ s : ℕ, s ∣ M → (s : ZMod (4 * m)) ≠ -1)
    (S : Finset (ZMod (4 * m))ˣ)
    (hS : ∀ u ∈ S, ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ (p : ZMod (4 * m)) = (u : ZMod (4 * m))) :
    2 * S.card ≤ Nat.totient (4 * m) := by
  exact @ErdosStraus.dahan_lemma42_prime_residues_le_half m M _ hM hNoDiv S hS

theorem audit_dahan_thm39_typeII_iff (n : ℕ) (hn : n.Prime) :
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ ¬ (n ∣ x) ∧ (n ∣ y) ∧ (n ∣ z) ∧
      4 * x * y * z = n * (x * y + x * z + y * z)) ↔
      ∃ u a s : ℕ, 0 < u ∧ 0 < a ∧ 0 < s ∧ Nat.Coprime u a ∧
        s ∣ a * n + u ∧ 4 * u * a ∣ s + 1 := by
  exact ErdosStraus.dahan_thm39_typeII_iff n hn

theorem audit_dahan_thm314_typeI_iff (n : ℕ) (hn : n.Prime) :
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ ¬ (n ∣ x) ∧ ¬ (n ∣ y) ∧ (n ∣ z) ∧
      4 * x * y * z = n * (x * y + x * z + y * z)) ↔
      ∃ u a s : ℕ, 0 < u ∧ 0 < a ∧ 0 < s ∧ u < n ∧ Nat.Coprime u a ∧
        s ∣ a * n + u ∧ 4 * u * a ∣ s + n := by
  exact ErdosStraus.dahan_thm314_typeI_iff n hn

theorem audit_two_three_gen_qr_zero_additive_avoidance (q M k m ℓ : ℕ)
    (hq : q.Prime) (hq4 : q % 4 = 3)
    (h2k : 2 ^ k ∣ M) (h3m : 3 ^ m ∣ M) (hqndvd : ¬ (q ∣ M))
    (h2sq : 0 < k → IsSquare (2 : ZMod q))
    (h3sq : 0 < m → IsSquare (3 : ZMod q))
    (hgen : ∀ x : ZMod q, x ≠ 0 → IsSquare x →
      ∃ j r : ℕ, j ≤ k ∧ r ≤ m ∧
        ((2 : ZMod q) ^ j * (3 : ZMod q) ^ r = x ∨
         (2 : ZMod q) ^ j * (3 : ZMod q) ^ r * x = 1 ∨
         (2 : ZMod q) ^ j = (3 : ZMod q) ^ r * x ∨
         (3 : ZMod q) ^ r = (2 : ZMod q) ^ j * x))
    (hℓp : ℓ.Prime) (hℓdvd : ℓ ∣ M) (hqnr : ¬ IsSquare (ℓ : ZMod q)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * b ∣ M ∧ q ∣ (a + b) := by
  exact ErdosStraus.two_three_gen_qr_zero_additive_avoidance q M k m ℓ
    hq hq4 h2k h3m hqndvd h2sq h3sq hgen hℓp hℓdvd hqnr

theorem audit_avoid_involution_maximal_2primary {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (ε : G) (hε1 : ε ≠ 1) (hε2 : ε ^ 2 = 1) (K : Subgroup G) (hK : ε ∉ K) :
    ∃ H : Subgroup G, K ≤ H ∧ ε ∉ H ∧
      (∀ L : Subgroup G, H < L → ε ∈ L) ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card (G ⧸ H) → p = 2) ∧
      (∀ y : G ⧸ H, orderOf y = 2 → y = QuotientGroup.mk' H ε) := by
  exact ErdosStraus.avoid_involution_maximal_2primary ε hε1 hε2 K hK

theorem audit_twisted_jacobi_crt_obstruction (q r M : ℕ)
    [Fact q.Prime] [Fact r.Prime] (hq4 : q % 4 = 3) (hr4 : r % 4 = 1)
    (hM : 0 < M) (hqM : ¬ (q ∣ M)) (hrM : ¬ (r ∣ M))
    (htwist : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ M → legendreSym q (ℓ : ℤ) = legendreSym r (ℓ : ℤ)) :
    ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * b ∣ M ∧ (q * r) ∣ (a + b) := by
  exact ErdosStraus.twisted_jacobi_crt_obstruction q r M hq4 hr4 hM hqM hrM htwist

theorem audit_dahan_thm21_modulator_free_typeII_iff (n : ℕ) (hn : n.Prime) (hn4 : n % 4 = 1) :
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ ¬ (n ∣ x) ∧ (n ∣ y) ∧ (n ∣ z) ∧
      4 * x * y * z = n * (x * y + x * z + y * z)) ↔
      ∃ α u s : ℕ, 0 < α ∧ 0 < u ∧ 0 < s ∧ ¬ (n ∣ α * u) ∧
        s ∣ n + 4 * α * u ^ 2 ∧ 4 * α * u ∣ s + 1 := by
  exact ErdosStraus.dahan_thm21_modulator_free_typeII_iff n hn hn4

theorem audit_dahan_lemma62_semicomposite_witness_valid (n u a p q : ℕ)
    (hn : 0 < n) (hu : 0 < u) (ha : 0 < a) (hp : 0 < p) (hq : 0 < q)
    (hcong : 12 * u * a ∣ p * q + 1) (hdvd : p * q ∣ a * n + u) :
    Nat.Coprime (p * q) (12 * u * a) ∧ Nat.Coprime (p * q) 24 ∧
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        4 * x * y * z = n * (x * y + x * z + y * z) := by
  exact ErdosStraus.dahan_lemma62_semicomposite_witness_valid n u a p q hn hu ha hp hq hcong hdvd

theorem audit_finite_modular_es_covering_impossible_primes (F : Finset (ℕ × ℕ))
    (hF : ∀ mr ∈ F, 0 < mr.1 ∧ ∀ n : ℕ, 0 < n → n % mr.1 = mr.2 % mr.1 →
      ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
        4 * x * y * z = n * (x * y + x * z + y * z))
    (K : ℕ) (hK : 0 < K) :
    ∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ p % K = 1 % K ∧
      ∀ mr ∈ F, p % mr.1 ≠ mr.2 % mr.1 := by
  exact ErdosStraus.finite_modular_es_covering_impossible_primes F hF K hK

theorem audit_salez_eq1a_prime_modulus_qnr_obstruction (q B C D p : ℕ) [Fact q.Prime]
    (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hq : q = 4 * B * C * D - 1) (hdvd : q ∣ p + 4 * B * B * D) :
    ¬ IsSquare (p : ZMod q) := by
  exact ErdosStraus.salez_eq1a_prime_modulus_qnr_obstruction q B C D p hB hC hD hq hdvd

theorem audit_dyachenko_ed2_sound (p δ B C : ℕ)
    (hp : 0 < p) (hδ : 0 < δ) (hB : 0 < B) (hC : 0 < C)
    (heq : (4 * B - 1) * (4 * C - 1) = 4 * p * δ + 1)
    (hdvd : δ ∣ B * C) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4 * x * y * z = p * (x * y + x * z + y * z) := by
  exact ErdosStraus.dyachenko_ed2_sound p δ B C hp hδ hB hC heq hdvd

theorem audit_mulmod128_lt_2p84_exact (a b m : ℕ)
    (hm : 0 < m) (hm_lt : m < 2 ^ 84) (ha : a < m) (hb : b < m) :
    let W := 2 ^ 128
    let a_lo := a % 2 ^ 43
    let a_hi := a / 2 ^ 43
    let t1_u := ((a_hi * b) % W) % m
    let t1s_u := ((t1_u * 2 ^ 43) % W) % m
    let t2_u := ((a_lo * b) % W) % m
    let res_u := if m - t2_u ≤ t1s_u then (t1s_u - (m - t2_u)) % W else (t1s_u + t2_u) % W
    a_hi * b < 2 ^ 125 ∧
      t1_u * 2 ^ 43 < 2 ^ 127 ∧
      a_lo * b < 2 ^ 127 ∧
      res_u = (a * b) % m := by
  exact ErdosStraus.mulmod128_lt_2p84_exact a b m hm hm_lt ha hb

theorem audit_mulmod128_sym42_lt_2p84_exact (a b m : ℕ)
    (hm : 0 < m) (hm_lt : m < 2 ^ 84) (ha : a < m) (hb : b < m) :
    let a0 := a % 2 ^ 42
    let a1 := a / 2 ^ 42
    let b0 := b % 2 ^ 42
    let b1 := b / 2 ^ 42
    let p2 := (a1 * b1) % m
    let mid := (a1 * b0 + a0 * b1) % m
    let p0 := (a0 * b0) % m
    let r1 := (p2 * 2 ^ 42) % m
    let r2 := if m ≤ r1 + mid then r1 + mid - m else r1 + mid
    let r3 := (r2 * 2 ^ 42) % m
    let r4 := if m ≤ r3 + p0 then r3 + p0 - m else r3 + p0
    a1 * b1 < 2 ^ 84 ∧
      a1 * b0 + a0 * b1 < 2 ^ 85 ∧
      a0 * b0 < 2 ^ 84 ∧
      p2 * 2 ^ 42 < 2 ^ 126 ∧
      r1 + mid < 2 ^ 85 ∧
      r2 * 2 ^ 42 < 2 ^ 126 ∧
      r3 + p0 < 2 ^ 85 ∧
      r4 = (a * b) % m := by
  exact ErdosStraus.mulmod128_sym42_lt_2p84_exact a b m hm hm_lt ha hb

theorem audit_mod128_barrett_split_exact (n_hi n_lo q : ℕ) (hq : 0 < q) (hq32 : q < 2 ^ 32) :
    let r_lo := n_lo % q
    let r_hi := n_hi % q
    let r2_64 := (2 ^ 64) % q
    r_hi * r2_64 + r_lo < 2 ^ 64 ∧
      (r_hi * r2_64 + r_lo) % q = (n_hi * 2 ^ 64 + n_lo) % q := by
  exact ErdosStraus.mod128_barrett_split_exact n_hi n_lo q hq hq32

#print axioms audit_mordell24_prime_reduction
#print axioms audit_prime_typeI_or_typeII_split
#print axioms audit_typeI_valid_rat
#print axioms audit_typeII_valid_rat
#print axioms audit_coppersmith_a1_strict_in_bound
#print axioms audit_pure_qr_complete_obstruction
#print axioms audit_two_gen_qr_zero_additive_avoidance
#print axioms audit_dahan_lemma42_prime_residues_le_half
#print axioms audit_dahan_thm39_typeII_iff
#print axioms audit_dahan_thm314_typeI_iff
#print axioms audit_two_three_gen_qr_zero_additive_avoidance
#print axioms audit_avoid_involution_maximal_2primary
#print axioms audit_twisted_jacobi_crt_obstruction
#print axioms audit_dahan_thm21_modulator_free_typeII_iff
#print axioms audit_dahan_lemma62_semicomposite_witness_valid
#print axioms audit_finite_modular_es_covering_impossible_primes
#print axioms audit_salez_eq1a_prime_modulus_qnr_obstruction
#print axioms audit_dyachenko_ed2_sound
#print axioms audit_mulmod128_lt_2p84_exact
#print axioms audit_mulmod128_sym42_lt_2p84_exact
#print axioms audit_mod128_barrett_split_exact

end ErdosStrausAudit
