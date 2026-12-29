import erdos_straus_lemmas

/-!
# Standalone Statement Audit (`StatementAudit.lean`)
Restates 10 flagship theorems using ONLY raw Lean `Init`/Mathlib types.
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

end ErdosStrausAudit
