/-!
# VerifiedChecker.Kernel — Pure Constructive Lean 4.36.0 Executable Checker

Zero Mathlib dependency, zero `sorry`, zero `admit`, zero `unsafe`, zero `native_decide`,
zero custom axioms. Compiles directly via `lake build` to native executable code
(`es_verified_checker.exe`).

Covers:
  1. Executable Type I / Type II / raw `(x, y, z)` witness checkers and soundness proofs.
  2. Universal `(mod 24, mod d)` CRT divisibility lemmas.
  3. Executable soundness checkers for ALL 7/7 Salez (2014) modular equations
     (`1a, 1b, 1c, 2a, 2b, 2c, 2d`), certifying entire infinite residue classes
     `∀ p, 0 < p → p % 24 = 1 → p % d = rem → ES p`.
-/

namespace VerifiedChecker

/-- Positive-integer Erdős–Straus solvability in cleared-denominator form. -/
def ES (n : Nat) : Prop :=
  ∃ x y z : Nat, 0 < x ∧ 0 < y ∧ 0 < z ∧
    4 * x * y * z = n * (x * y + x * z + y * z)

/-! ## 1. Core Algebraic Identities (Pure `Init`, Constructive) -/

private theorem nat_pos_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Nat.mul_pos ha hb

private theorem nat_mul_div_eq {a b : Nat} (h : a ∣ b) : a * (b / a) = b :=
  Nat.mul_div_cancel' h

private theorem nat_div_pos_of_dvd {a b : Nat} (ha : 0 < a) (hb : 0 < b) (h : a ∣ b) :
    0 < b / a :=
  Nat.div_pos (Nat.le_of_dvd hb h) ha

theorem typeI_valid_nat (p a b c d e : Nat)
    (h1 : 4 * a * b * d = p * e + 1) (h2 : a + b = c * e) :
    4 * (d * c * a) * (d * c * b) * (p * a * b * d) =
      p * ((d * c * a) * (d * c * b) +
           (d * c * a) * (p * a * b * d) +
           (d * c * b) * (p * a * b * d)) := by
  have t1 : (p * c * c * d * d * a * b) * (p * e) =
      (p * p * d * d * c * a * b) * (c * e) := by ac_rfl
  have t2 : (p * c * c * d * d * a * b) * 1 =
      p * ((d * c * a) * (d * c * b)) := by rw [Nat.mul_one]; ac_rfl
  have s1 : (p * p * d * d * c * a * b) * a =
      p * ((d * c * a) * (p * a * b * d)) := by ac_rfl
  have s2 : (p * p * d * d * c * a * b) * b =
      p * ((d * c * b) * (p * a * b * d)) := by ac_rfl
  calc 4 * (d * c * a) * (d * c * b) * (p * a * b * d)
      = (p * c * c * d * d * a * b) * (4 * a * b * d) := by ac_rfl
    _ = (p * c * c * d * d * a * b) * (p * e + 1) := by rw [h1]
    _ = (p * c * c * d * d * a * b) * (p * e) + (p * c * c * d * d * a * b) * 1 := by
          rw [Nat.mul_add]
    _ = (p * p * d * d * c * a * b) * (c * e) + p * ((d * c * a) * (d * c * b)) := by
          rw [t1, t2]
    _ = (p * p * d * d * c * a * b) * (a + b) + p * ((d * c * a) * (d * c * b)) := by
          rw [← h2]
    _ = ((p * p * d * d * c * a * b) * a + (p * p * d * d * c * a * b) * b) +
        p * ((d * c * a) * (d * c * b)) := by
          rw [Nat.mul_add]
    _ = (p * ((d * c * a) * (p * a * b * d)) + p * ((d * c * b) * (p * a * b * d))) +
        p * ((d * c * a) * (d * c * b)) := by
          rw [s1, s2]
    _ = p * ((d * c * a) * (d * c * b)) +
        (p * ((d * c * a) * (p * a * b * d)) + p * ((d * c * b) * (p * a * b * d))) := by
          rw [Nat.add_comm]
    _ = p * ((d * c * a) * (d * c * b) +
             (d * c * a) * (p * a * b * d) +
             (d * c * b) * (p * a * b * d)) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.add_assoc]

theorem typeII_valid_nat (p a b c d e : Nat)
    (h1 : 4 * a * b * d = p + e) (h2 : a + b = c * e) :
    4 * (d * a * b) * (p * d * c * a) * (p * d * c * b) =
      p * ((d * a * b) * (p * d * c * a) +
           (d * a * b) * (p * d * c * b) +
           (p * d * c * a) * (p * d * c * b)) := by
  have t1 : (p * p * d * d * c * c * a * b) * p =
      p * ((p * d * c * a) * (p * d * c * b)) := by ac_rfl
  have t2 : (p * p * d * d * c * c * a * b) * e =
      (p * p * d * d * c * a * b) * (c * e) := by ac_rfl
  have s1 : (p * p * d * d * c * a * b) * a =
      p * ((d * a * b) * (p * d * c * a)) := by ac_rfl
  have s2 : (p * p * d * d * c * a * b) * b =
      p * ((d * a * b) * (p * d * c * b)) := by ac_rfl
  calc 4 * (d * a * b) * (p * d * c * a) * (p * d * c * b)
      = (p * p * d * d * c * c * a * b) * (4 * a * b * d) := by ac_rfl
    _ = (p * p * d * d * c * c * a * b) * (p + e) := by rw [h1]
    _ = (p * p * d * d * c * c * a * b) * p + (p * p * d * d * c * c * a * b) * e := by
          rw [Nat.mul_add]
    _ = p * ((p * d * c * a) * (p * d * c * b)) + (p * p * d * d * c * a * b) * (c * e) := by
          rw [t1, t2]
    _ = p * ((p * d * c * a) * (p * d * c * b)) + (p * p * d * d * c * a * b) * (a + b) := by
          rw [← h2]
    _ = p * ((p * d * c * a) * (p * d * c * b)) +
        ((p * p * d * d * c * a * b) * a + (p * p * d * d * c * a * b) * b) := by
          rw [Nat.mul_add]
    _ = p * ((p * d * c * a) * (p * d * c * b)) +
        (p * ((d * a * b) * (p * d * c * a)) + p * ((d * a * b) * (p * d * c * b))) := by
          rw [s1, s2]
    _ = (p * ((d * a * b) * (p * d * c * a)) + p * ((d * a * b) * (p * d * c * b))) +
        p * ((p * d * c * a) * (p * d * c * b)) := by
          rw [Nat.add_comm]
    _ = p * ((d * a * b) * (p * d * c * a) +
             (d * a * b) * (p * d * c * b) +
             (p * d * c * a) * (p * d * c * b)) := by
          rw [Nat.mul_add, Nat.mul_add]

theorem rosati_typeI_valid_nat (p A B C D : Nat)
    (h : 4 * A * B * C * D = p * (A + B) + C) :
    4 * (B * C * D) * (A * C * D) * (p * A * B * D) =
      p * ((B * C * D) * (A * C * D) +
           (B * C * D) * (p * A * B * D) +
           (A * C * D) * (p * A * B * D)) := by
  have s1 : (p * A * B * C * D * D) * (p * A) =
      p * ((A * C * D) * (p * A * B * D)) := by ac_rfl
  have s2 : (p * A * B * C * D * D) * (p * B) =
      p * ((B * C * D) * (p * A * B * D)) := by ac_rfl
  have s3 : (p * A * B * C * D * D) * C =
      p * ((B * C * D) * (A * C * D)) := by ac_rfl
  calc 4 * (B * C * D) * (A * C * D) * (p * A * B * D)
      = (p * A * B * C * D * D) * (4 * A * B * C * D) := by ac_rfl
    _ = (p * A * B * C * D * D) * (p * (A + B) + C) := by rw [h]
    _ = (p * A * B * C * D * D) * (p * A + p * B) + (p * A * B * C * D * D) * C := by
          rw [Nat.mul_add, Nat.mul_add]
    _ = ((p * A * B * C * D * D) * (p * A) + (p * A * B * C * D * D) * (p * B)) +
        (p * A * B * C * D * D) * C := by
          rw [Nat.mul_add]
    _ = (p * ((A * C * D) * (p * A * B * D)) + p * ((B * C * D) * (p * A * B * D))) +
        p * ((B * C * D) * (A * C * D)) := by
          rw [s1, s2, s3]
    _ = (p * ((B * C * D) * (A * C * D)) + p * ((B * C * D) * (p * A * B * D))) +
        p * ((A * C * D) * (p * A * B * D)) := by
          ac_rfl
    _ = p * ((B * C * D) * (A * C * D) +
             (B * C * D) * (p * A * B * D) +
             (A * C * D) * (p * A * B * D)) := by
          rw [Nat.mul_add, Nat.mul_add]

theorem salez1a_valid_nat (p A B C D : Nat)
    (h : 4 * A * B * C * D = A + B + p * C) :
    4 * (p * B * C * D) * (p * A * C * D) * (A * B * D) =
      p * ((p * B * C * D) * (p * A * C * D) +
           (p * B * C * D) * (A * B * D) +
           (p * A * C * D) * (A * B * D)) := by
  have s1 : (p * p * A * B * C * D * D) * A =
      p * ((p * A * C * D) * (A * B * D)) := by ac_rfl
  have s2 : (p * p * A * B * C * D * D) * B =
      p * ((p * B * C * D) * (A * B * D)) := by ac_rfl
  have s3 : (p * p * A * B * C * D * D) * (p * C) =
      p * ((p * B * C * D) * (p * A * C * D)) := by ac_rfl
  calc 4 * (p * B * C * D) * (p * A * C * D) * (A * B * D)
      = (p * p * A * B * C * D * D) * (4 * A * B * C * D) := by ac_rfl
    _ = (p * p * A * B * C * D * D) * (A + B + p * C) := by rw [h]
    _ = ((p * p * A * B * C * D * D) * A + (p * p * A * B * C * D * D) * B) +
        (p * p * A * B * C * D * D) * (p * C) := by
          rw [Nat.mul_add, Nat.mul_add]
    _ = (p * ((p * A * C * D) * (A * B * D)) + p * ((p * B * C * D) * (A * B * D))) +
        p * ((p * B * C * D) * (p * A * C * D)) := by
          rw [s1, s2, s3]
    _ = (p * ((p * B * C * D) * (p * A * C * D)) + p * ((p * B * C * D) * (A * B * D))) +
        p * ((p * A * C * D) * (A * B * D)) := by
          ac_rfl
    _ = p * ((p * B * C * D) * (p * A * C * D) +
             (p * B * C * D) * (A * B * D) +
             (p * A * C * D) * (A * B * D)) := by
          rw [Nat.mul_add, Nat.mul_add]

/-! ## 2. Reusable `(mod 24, mod d)` CRT Divisibility Lemmas -/

def checkSplit (k d k1 k2 : Nat) : Bool :=
  (0 < k1) && (0 < k2) && (k1 * k2 == k) && (24 % k1 == 0) && (d % k2 == 0) && (Nat.gcd k1 k2 == 1)

private theorem mod_eq_of_dvd_mod_eq {m k p r : Nat} (hdvd : k ∣ m) (hpm : p % m = r) :
    p % k = r % k := by
  have h1 : p = m * (p / m) + r := by
    have := Nat.div_add_mod p m
    omega
  rcases hdvd with ⟨q, rfl⟩
  rw [h1]
  have : k * q * (p / (k * q)) + r = k * (q * (p / (k * q))) + r := by ac_rfl
  rw [this, Nat.mul_add_mod]

private theorem dvd_of_mod_lin {a b p r m : Nat}
    (hp : p % m = r % m) (hr : (a * r + b) % m = 0) :
    m ∣ (a * p + b) := by
  apply Nat.dvd_of_mod_eq_zero
  calc (a * p + b) % m
      = ((a * p) % m + b % m) % m := Nat.add_mod _ _ _
    _ = (((a % m) * (p % m)) % m + b % m) % m := by rw [Nat.mul_mod a p m]
    _ = (((a % m) * (r % m)) % m + b % m) % m := by rw [hp]
    _ = ((a * r) % m + b % m) % m := by rw [← Nat.mul_mod a r m]
    _ = (a * r + b) % m := (Nat.add_mod _ _ _).symm
    _ = 0 := hr

theorem dvd_linear_of_mod24_modd {k d k1 k2 a b p rem : Nat}
    (hs : checkSplit k d k1 k2 = true)
    (hp24 : p % 24 = 1) (hpd : p % d = rem)
    (h1 : (a * 1 + b) % k1 = 0) (h2 : (a * rem + b) % k2 = 0) :
    k ∣ (a * p + b) := by
  unfold checkSplit at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨_hk1, _hk2⟩, hmul⟩, h24⟩, hd⟩, hgcd⟩
  have hdvd1 : k1 ∣ (a * p + b) :=
    dvd_of_mod_lin (mod_eq_of_dvd_mod_eq (Nat.dvd_of_mod_eq_zero h24) hp24) h1
  have hdvd2 : k2 ∣ (a * p + b) :=
    dvd_of_mod_lin (mod_eq_of_dvd_mod_eq (Nat.dvd_of_mod_eq_zero hd) hpd) h2
  have hcop : Nat.Coprime k1 k2 := hgcd
  rw [← hmul]
  exact hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2

theorem dvd_sq_of_mod24_modd {k d k1 k2 b p rem : Nat}
    (hs : checkSplit k d k1 k2 = true)
    (hp24 : p % 24 = 1) (hpd : p % d = rem)
    (h1 : (1 + b) % k1 = 0) (h2 : (rem * rem + b) % k2 = 0) :
    k ∣ (p * p + b) := by
  unfold checkSplit at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨⟨_hk1, _hk2⟩, hmul⟩, h24⟩, hd⟩, hgcd⟩
  have hsq : ∀ {r m : Nat}, p % m = r % m → (r * r + b) % m = 0 → m ∣ (p * p + b) := by
    intro r m hp hr
    apply Nat.dvd_of_mod_eq_zero
    calc (p * p + b) % m
        = ((p * p) % m + b % m) % m := Nat.add_mod _ _ _
      _ = (((p % m) * (p % m)) % m + b % m) % m := by rw [Nat.mul_mod p p m]
      _ = (((r % m) * (r % m)) % m + b % m) % m := by rw [hp]
      _ = ((r * r) % m + b % m) % m := by rw [← Nat.mul_mod r r m]
      _ = (r * r + b) % m := (Nat.add_mod _ _ _).symm
      _ = 0 := hr
  have hdvd1 : k1 ∣ (p * p + b) :=
    hsq (mod_eq_of_dvd_mod_eq (Nat.dvd_of_mod_eq_zero h24) hp24) (by simpa using h1)
  have hdvd2 : k2 ∣ (p * p + b) :=
    hsq (mod_eq_of_dvd_mod_eq (Nat.dvd_of_mod_eq_zero hd) hpd) h2
  have hcop : Nat.Coprime k1 k2 := hgcd
  rw [← hmul]
  exact hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2

/-! ## 3. Executable Witness Checkers + Soundness Theorems -/

def checkTypeI (p e a b c d : Nat) : Bool :=
  (0 < p) && (0 < e) && (0 < a) && (0 < b) && (0 < c) && (0 < d) &&
  (4 * a * b * d == p * e + 1) && (a + b == c * e)

theorem checkTypeI_sound (p e a b c d : Nat)
    (h : checkTypeI p e a b c d = true) : ES p := by
  unfold checkTypeI at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hp, _he⟩, ha⟩, hb⟩, hc⟩, hd⟩, h1⟩, h2⟩
  refine ⟨d * c * a, d * c * b, p * a * b * d, ?_, ?_, ?_, ?_⟩
  · exact nat_pos_mul (nat_pos_mul hd hc) ha
  · exact nat_pos_mul (nat_pos_mul hd hc) hb
  · exact nat_pos_mul (nat_pos_mul (nat_pos_mul hp ha) hb) hd
  · exact typeI_valid_nat p a b c d e h1 h2

def checkTypeII (p e a b c d : Nat) : Bool :=
  (0 < p) && (0 < e) && (0 < a) && (0 < b) && (0 < c) && (0 < d) &&
  (4 * a * b * d == p + e) && (a + b == c * e)

theorem checkTypeII_sound (p e a b c d : Nat)
    (h : checkTypeII p e a b c d = true) : ES p := by
  unfold checkTypeII at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hp, _he⟩, ha⟩, hb⟩, hc⟩, hd⟩, h1⟩, h2⟩
  refine ⟨d * a * b, p * d * c * a, p * d * c * b, ?_, ?_, ?_, ?_⟩
  · exact nat_pos_mul (nat_pos_mul hd ha) hb
  · exact nat_pos_mul (nat_pos_mul (nat_pos_mul hp hd) hc) ha
  · exact nat_pos_mul (nat_pos_mul (nat_pos_mul hp hd) hc) hb
  · exact typeII_valid_nat p a b c d e h1 h2

def checkRawES (p x y z : Nat) : Bool :=
  (0 < x) && (0 < y) && (0 < z) && (4 * x * y * z == p * (x * y + x * z + y * z))

theorem checkRawES_sound (p x y z : Nat)
    (h : checkRawES p x y z = true) : ES p := by
  unfold checkRawES at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hx, hy⟩, hz⟩, heq⟩
  exact ⟨x, y, z, hx, hy, hz, heq⟩

/-! ## 4. Executable Universal Salez-7 Composite Certificate Checkers (All 7/7) -/

def checkCert_1a (d rem m1 B C _r : Nat) : Bool :=
  let D := ((m1 + 1) / 4) / (B * C)
  let k1 := Nat.gcd m1 24
  let k2 := Nat.gcd m1 d
  (0 < B) && (0 < C) && ((m1 + 1) % 4 == 0) && (((m1 + 1) / 4) % (B * C) == 0) &&
  (0 < D) && (4 * B * C * D == m1 + 1) && checkSplit m1 d k1 k2 &&
  ((1 + 4 * B * B * D) % k1 == 0) && ((rem + 4 * B * B * D) % k2 == 0)

theorem checkCert_1a_sound (d rem m1 B C r : Nat)
    (h : checkCert_1a d rem m1 B C r = true) :
    ∀ p : Nat, 0 < p → p % 24 = 1 → p % d = rem → ES p := by
  unfold checkCert_1a at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hB, hC⟩, _hq4⟩, _hbc⟩, hD⟩, h4bcd⟩, hsp⟩, h1⟩, h2⟩
  let D := ((m1 + 1) / 4) / (B * C)
  change 0 < D at hD
  change 4 * B * C * D = m1 + 1 at h4bcd
  change (1 + 4 * B * B * D) % Nat.gcd m1 24 = 0 at h1
  change (rem + 4 * B * B * D) % Nat.gcd m1 d = 0 at h2
  intro p hp hp24 hpd
  have hm1_pos : 0 < m1 := by
    have : 1 ≤ B * C * D := nat_pos_mul (nat_pos_mul hB hC) hD
    omega
  have hdvd : m1 ∣ (p + 4 * B * B * D) := by
    have := dvd_linear_of_mod24_modd hsp hp24 hpd (a := 1) (b := 4 * B * B * D)
      (by simpa using h1) (by simpa using h2)
    simpa using this
  let E := (p + 4 * B * B * D) / m1
  have hE_mul : m1 * E = p + 4 * B * B * D := nat_mul_div_eq hdvd
  have hE_pos : 0 < E := nat_div_pos_of_dvd hm1_pos (by omega) hdvd
  have hm1_z : (m1 : Int) = 4 * (B : Int) * C * D - 1 := by
    have : (4 * B * C * D : Int) = (m1 : Int) + 1 := by exact_mod_cast h4bcd
    omega
  have hE_z : (m1 : Int) * E = (p : Int) + 4 * B * B * D := by exact_mod_cast hE_mul
  have hdiff_z : (m1 : Int) * ((C : Int) * E - B) = (C : Int) * p + B := by
    calc (m1 : Int) * ((C : Int) * E - B)
        = (C : Int) * ((m1 : Int) * E) - (m1 : Int) * B := by
            rw [Int.mul_sub]
            congr 1
            ac_rfl
      _ = (C : Int) * ((p : Int) + 4 * B * B * D) - (4 * (B : Int) * C * D - 1) * B := by
            rw [hE_z, hm1_z]
      _ = (C : Int) * p + B := by
            rw [Int.mul_add, Int.sub_mul, Int.one_mul]
            have heq_term : (C : Int) * (4 * B * B * D) = 4 * (B : Int) * C * D * B := by ac_rfl
            rw [heq_term]
            omega
  have hCE_gt_B : B < C * E := by
    have hpos_rhs : (0 : Int) < (C : Int) * p + B := by
      have : 0 < C * p := nat_pos_mul hC hp
      omega
    have hpos_m1 : (0 : Int) < m1 := by omega
    have hpos_sub : (0 : Int) < (C : Int) * E - B := by
      cases hcmp : decide (0 < (C : Int) * E - B) with
      | true => exact of_decide_eq_true hcmp
      | false =>
        have hle : (C : Int) * E - B ≤ 0 := by
          have := of_decide_eq_false hcmp
          omega
        have hnp : (m1 : Int) * ((C : Int) * E - B) ≤ 0 :=
          Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hpos_m1) hle
        omega
    omega
  let A := C * E - B
  have hA_pos : 0 < A := by omega
  have hAB : A + B = C * E := by omega
  have hrel_z : (4 : Int) * A * B * C * D = (A : Int) + B + (p : Int) * C := by
    have hA_z : (A : Int) = (C : Int) * E - B := by
      have : (A : Int) + B = (C : Int) * E := by exact_mod_cast hAB
      omega
    calc (4 : Int) * A * B * C * D
        = (4 * (B : Int) * C * D) * A := by ac_rfl
      _ = ((m1 : Int) + 1) * A := by
            have : (4 : Int) * B * C * D = (m1 : Int) + 1 := by omega
            rw [this]
      _ = (m1 : Int) * A + A := by rw [Int.add_mul, Int.one_mul]
      _ = (m1 : Int) * ((C : Int) * E - B) + A := by rw [hA_z]
      _ = (C : Int) * p + B + A := by rw [hdiff_z]
      _ = (A : Int) + B + (p : Int) * C := by
            have : (C : Int) * p = (p : Int) * C := by ac_rfl
            rw [this]; omega
  have hrel : 4 * A * B * C * D = A + B + p * C := by exact_mod_cast hrel_z
  refine ⟨p * B * C * D, p * A * C * D, A * B * D, ?_, ?_, ?_, ?_⟩
  · exact nat_pos_mul (nat_pos_mul (nat_pos_mul hp hB) hC) hD
  · exact nat_pos_mul (nat_pos_mul (nat_pos_mul hp hA_pos) hC) hD
  · exact nat_pos_mul (nat_pos_mul hA_pos hB) hD
  · exact salez1a_valid_nat p A B C D hrel

def checkCert_1b (d rem A B E _m1 : Nat) : Bool :=
  let k := 4 * A * B
  let k1 := Nat.gcd k 24
  let k2 := Nat.gcd k d
  (0 < A) && (0 < B) && (0 < E) && ((A + B) % E == 0) &&
  checkSplit k d k1 k2 && ((1 + E) % k1 == 0) && ((rem + E) % k2 == 0)

theorem checkCert_1b_sound (d rem A B E m1 : Nat)
    (h : checkCert_1b d rem A B E m1 = true) :
    ∀ p : Nat, 0 < p → p % 24 = 1 → p % d = rem → ES p := by
  unfold checkCert_1b at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hA, hB⟩, hE⟩, hABe⟩, hsp⟩, h1⟩, h2⟩
  intro p hp hp24 hpd
  have h4ab_pos : 0 < 4 * A * B := nat_pos_mul (nat_pos_mul (by decide) hA) hB
  have hdvd : (4 * A * B) ∣ (p + E) := by
    have := dvd_linear_of_mod24_modd hsp hp24 hpd (a := 1) (b := E)
      (by simpa using h1) (by simpa using h2)
    simpa using this
  let D := (p + E) / (4 * A * B)
  let C := (A + B) / E
  have hD_mul : (4 * A * B) * D = p + E := nat_mul_div_eq hdvd
  have hC_mul : E * C = A + B := nat_mul_div_eq (Nat.dvd_of_mod_eq_zero hABe)
  have hD_pos : 0 < D := nat_div_pos_of_dvd h4ab_pos (by omega) hdvd
  have hC_pos : 0 < C := nat_div_pos_of_dvd hE (by omega) (Nat.dvd_of_mod_eq_zero hABe)
  have h2' : A + B = C * E := by rw [← hC_mul]; ac_rfl
  refine ⟨D * A * B, p * D * C * A, p * D * C * B, ?_, ?_, ?_, ?_⟩
  · exact nat_pos_mul (nat_pos_mul hD_pos hA) hB
  · exact nat_pos_mul (nat_pos_mul (nat_pos_mul hp hD_pos) hC_pos) hA
  · exact nat_pos_mul (nat_pos_mul (nat_pos_mul hp hD_pos) hC_pos) hB
  · exact typeII_valid_nat p A B C D E hD_mul h2'

def checkCert_2a (d rem A B E _m1 : Nat) : Bool :=
  let k := 4 * A * B
  let k1 := Nat.gcd k 24
  let k2 := Nat.gcd k d
  (0 < A) && (0 < B) && (0 < E) && ((A + B) % E == 0) &&
  checkSplit k d k1 k2 && ((E * 1 + 1) % k1 == 0) && ((E * rem + 1) % k2 == 0)

theorem checkCert_2a_sound (d rem A B E m1 : Nat)
    (h : checkCert_2a d rem A B E m1 = true) :
    ∀ p : Nat, 0 < p → p % 24 = 1 → p % d = rem → ES p := by
  unfold checkCert_2a at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hA, hB⟩, hE⟩, hABe⟩, hsp⟩, h1⟩, h2⟩
  intro p hp hp24 hpd
  have h4ab_pos : 0 < 4 * A * B := nat_pos_mul (nat_pos_mul (by decide) hA) hB
  have hdvd : (4 * A * B) ∣ (p * E + 1) := by
    have := dvd_linear_of_mod24_modd hsp hp24 hpd h1 h2
    rwa [Nat.mul_comm E p] at this
  let D := (p * E + 1) / (4 * A * B)
  let C := (A + B) / E
  have hD_mul : (4 * A * B) * D = p * E + 1 := nat_mul_div_eq hdvd
  have hC_mul : E * C = A + B := nat_mul_div_eq (Nat.dvd_of_mod_eq_zero hABe)
  have hD_pos : 0 < D := nat_div_pos_of_dvd h4ab_pos (by omega) hdvd
  have hC_pos : 0 < C := nat_div_pos_of_dvd hE (by omega) (Nat.dvd_of_mod_eq_zero hABe)
  have h2' : A + B = C * E := by rw [← hC_mul]; ac_rfl
  refine ⟨D * C * A, D * C * B, p * A * B * D, ?_, ?_, ?_, ?_⟩
  · exact nat_pos_mul (nat_pos_mul hD_pos hC_pos) hA
  · exact nat_pos_mul (nat_pos_mul hD_pos hC_pos) hB
  · exact nat_pos_mul (nat_pos_mul (nat_pos_mul hp hA) hB) hD_pos
  · exact typeI_valid_nat p A B C D E hD_mul h2'

def checkCert_1c (d rem E bd B _m1 : Nat) : Bool :=
  let D := bd / B
  let k := 4 * B * D * E
  let k1 := Nat.gcd k 24
  let k2 := Nat.gcd k d
  let bconst := E + 4 * B * B * D
  (0 < E) && (0 < B) && (bd % B == 0) &&
  (0 < D) && checkSplit k d k1 k2 &&
  ((1 + bconst) % k1 == 0) && ((rem + bconst) % k2 == 0)

theorem checkCert_1c_sound (d rem E bd B m1 : Nat)
    (h : checkCert_1c d rem E bd B m1 = true) :
    ∀ p : Nat, 0 < p → p % 24 = 1 → p % d = rem → ES p := by
  unfold checkCert_1c at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hE, hB⟩, _hbd⟩, hD⟩, hsp⟩, h1⟩, h2⟩
  let D := bd / B
  let bconst := E + 4 * B * B * D
  change 0 < D at hD
  change (1 + bconst) % Nat.gcd (4 * B * D * E) 24 = 0 at h1
  change (rem + bconst) % Nat.gcd (4 * B * D * E) d = 0 at h2
  intro p hp hp24 hpd
  have h4bd_pos : 0 < 4 * B * D := nat_pos_mul (nat_pos_mul (by decide) hB) hD
  have h4bde_pos : 0 < 4 * B * D * E := nat_pos_mul h4bd_pos hE
  have hdvd : (4 * B * D * E) ∣ (p + E + 4 * B * B * D) := by
    have := dvd_linear_of_mod24_modd hsp hp24 hpd (a := 1) (b := bconst)
      (by simpa using h1) (by simpa using h2)
    simp only [Nat.one_mul] at this
    rwa [← Nat.add_assoc] at this
  have hdvd_tot : (4 * B * D) ∣ (p + E + 4 * B * B * D) :=
    Nat.dvd_trans ⟨E, rfl⟩ hdvd
  have hdvd_sq : (4 * B * D) ∣ (4 * B * B * D) :=
    ⟨B, by ac_rfl⟩
  have hdvd_pE : (4 * B * D) ∣ (p + E) :=
    (Nat.dvd_add_left hdvd_sq).mp hdvd_tot
  let A := (p + E) / (4 * B * D)
  let C := (p + E + 4 * B * B * D) / (4 * B * D * E)
  have hA_mul : (4 * B * D) * A = p + E := nat_mul_div_eq hdvd_pE
  have hC_mul : (4 * B * D * E) * C = p + E + 4 * B * B * D := nat_mul_div_eq hdvd
  have hA_pos : 0 < A := nat_div_pos_of_dvd h4bd_pos (by omega) hdvd_pE
  have hC_pos : 0 < C := nat_div_pos_of_dvd h4bde_pos (by omega) hdvd
  have h1' : 4 * A * B * D = p + E := by rw [← hA_mul]; ac_rfl
  have h2' : A + B = C * E := by
    have hlhs : (4 * B * D) * (A + B) = (4 * B * D) * (C * E) := by
      calc (4 * B * D) * (A + B)
          = (4 * B * D) * A + 4 * B * B * D := by
              rw [Nat.mul_add]; congr 1; ac_rfl
        _ = p + E + 4 * B * B * D := by rw [hA_mul]
        _ = (4 * B * D * E) * C := hC_mul.symm
        _ = (4 * B * D) * (C * E) := by ac_rfl
    exact Nat.eq_of_mul_eq_mul_left h4bd_pos hlhs
  refine ⟨D * A * B, p * D * C * A, p * D * C * B, ?_, ?_, ?_, ?_⟩
  · exact nat_pos_mul (nat_pos_mul hD hA_pos) hB
  · exact nat_pos_mul (nat_pos_mul (nat_pos_mul hp hD) hC_pos) hA_pos
  · exact nat_pos_mul (nat_pos_mul (nat_pos_mul hp hD) hC_pos) hB
  · exact typeII_valid_nat p A B C D E h1' h2'

def checkCert_2b (d rem F B C _s : Nat) : Bool :=
  let k := 4 * B * C
  let k1 := Nat.gcd k 24
  let k2 := Nat.gcd k d
  let f1 := Nat.gcd F 24
  let f2 := Nat.gcd F d
  (0 < F) && (0 < B) && (0 < C) &&
  checkSplit k d k1 k2 && checkSplit F d f1 f2 &&
  ((1 + F) % k1 == 0) && ((rem + F) % k2 == 0) &&
  ((B * 1 + C) % f1 == 0) && ((B * rem + C) % f2 == 0)

theorem checkCert_2b_sound (d rem F B C s : Nat)
    (h : checkCert_2b d rem F B C s = true) :
    ∀ p : Nat, 0 < p → p % 24 = 1 → p % d = rem → ES p := by
  unfold checkCert_2b at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hF, hB⟩, hC⟩, hsp1⟩, hsp2⟩, h1⟩, h2⟩, h3⟩, h4⟩
  intro p hp hp24 hpd
  have h4bc_pos : 0 < 4 * B * C := nat_pos_mul (nat_pos_mul (by decide) hB) hC
  have hdvd1 : (4 * B * C) ∣ (p + F) := by
    have := dvd_linear_of_mod24_modd hsp1 hp24 hpd (a := 1) (b := F)
      (by simpa using h1) (by simpa using h2)
    simpa using this
  have hdvd2 : F ∣ (p * B + C) := by
    have := dvd_linear_of_mod24_modd hsp2 hp24 hpd h3 h4
    rwa [Nat.mul_comm B p] at this
  let D := (p + F) / (4 * B * C)
  let A := (p * B + C) / F
  have hD_mul : (4 * B * C) * D = p + F := nat_mul_div_eq hdvd1
  have hA_mul : F * A = p * B + C := nat_mul_div_eq hdvd2
  have hD_pos : 0 < D := nat_div_pos_of_dvd h4bc_pos (by omega) hdvd1
  have hA_pos : 0 < A := nat_div_pos_of_dvd hF (by omega) hdvd2
  have hros : 4 * A * B * C * D = p * (A + B) + C := by
    calc 4 * A * B * C * D
        = A * ((4 * B * C) * D) := by ac_rfl
      _ = A * (p + F) := by rw [hD_mul]
      _ = p * A + F * A := by rw [Nat.mul_add]; congr 1 <;> ac_rfl
      _ = p * A + (p * B + C) := by rw [hA_mul]
      _ = p * (A + B) + C := by rw [Nat.mul_add, Nat.add_assoc]
  refine ⟨B * C * D, A * C * D, p * A * B * D, ?_, ?_, ?_, ?_⟩
  · exact nat_pos_mul (nat_pos_mul hB hC) hD_pos
  · exact nat_pos_mul (nat_pos_mul hA_pos hC) hD_pos
  · exact nat_pos_mul (nat_pos_mul (nat_pos_mul hp hA_pos) hB) hD_pos
  · exact rosati_typeI_valid_nat p A B C D hros

def checkCert_2c (d rem B F m1 _p4 : Nat) : Bool :=
  let D := m1 / B
  let k := 4 * B * D
  let k1 := Nat.gcd k 24
  let k2 := Nat.gcd k d
  (0 < B) && (0 < F) && (m1 % B == 0) &&
  (0 < D) && checkSplit k d k1 k2 &&
  ((4 * B * B * D + 1) % F == 0) &&
  ((1 + F) % k1 == 0) && ((rem + F) % k2 == 0)

theorem checkCert_2c_sound (d rem B F m1 p4 : Nat)
    (h : checkCert_2c d rem B F m1 p4 = true) :
    ∀ p : Nat, 0 < p → p % 24 = 1 → p % d = rem → ES p := by
  unfold checkCert_2c at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hB, hF⟩, _hm1b⟩, hD⟩, hsp⟩, h2⟩, h1⟩, h1r⟩
  let D := m1 / B
  change 0 < D at hD
  change (4 * B * B * D + 1) % F = 0 at h2
  change (1 + F) % Nat.gcd (4 * B * D) 24 = 0 at h1
  change (rem + F) % Nat.gcd (4 * B * D) d = 0 at h1r
  intro p hp hp24 hpd
  have h4bd_pos : 0 < 4 * B * D := nat_pos_mul (nat_pos_mul (by decide) hB) hD
  have hdvd1 : (4 * B * D) ∣ (p + F) := by
    have := dvd_linear_of_mod24_modd hsp hp24 hpd (a := 1) (b := F)
      (by simpa using h1) (by simpa using h1r)
    simpa using this
  have hdvd2 : F ∣ (4 * B * B * D + 1) := Nat.dvd_of_mod_eq_zero h2
  let C := (p + F) / (4 * B * D)
  let E := (4 * B * B * D + 1) / F
  have hC_mul : (4 * B * D) * C = p + F := nat_mul_div_eq hdvd1
  have hE_mul : F * E = 4 * B * B * D + 1 := nat_mul_div_eq hdvd2
  have hC_pos : 0 < C := nat_div_pos_of_dvd h4bd_pos (by omega) hdvd1
  have hE_pos : 0 < E := nat_div_pos_of_dvd hF (by omega) hdvd2
  have hB_lt_CE : B < C * E := by
    have hmul_lt : (4 * B * D * F) * B < (4 * B * D * F) * (C * E) := by
      calc (4 * B * D * F) * B
          = F * (4 * B * B * D) := by ac_rfl
        _ < F * (4 * B * B * D + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hF
        _ ≤ (p + F) * (4 * B * B * D + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = ((4 * B * D) * C) * (F * E) := by rw [hC_mul, hE_mul]
        _ = (4 * B * D * F) * (C * E) := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  let A := C * E - B
  have hA_pos : 0 < A := by omega
  have hAB : A + B = C * E := by omega
  have hros_z : (4 : Int) * A * B * C * D = (p : Int) * ((A : Int) + B) + C := by
    have hC_z : (4 : Int) * B * D * C = (p : Int) + F := by exact_mod_cast hC_mul
    have hE_z : (F : Int) * E = 4 * (B : Int) * B * D + 1 := by exact_mod_cast hE_mul
    have hA_z : (A : Int) = (C : Int) * E - B := by
      have : (A : Int) + B = (C : Int) * E := by exact_mod_cast hAB
      omega
    calc (4 : Int) * A * B * C * D
        = (A : Int) * (4 * (B : Int) * D * C) := by ac_rfl
      _ = (A : Int) * ((p : Int) + F) := by rw [hC_z]
      _ = (p : Int) * A + (F : Int) * A := by
            rw [Int.mul_add]
            have t1 : (A : Int) * p = (p : Int) * A := by ac_rfl
            have t2 : (A : Int) * F = (F : Int) * A := by ac_rfl
            rw [t1, t2]
      _ = (p : Int) * A + (F : Int) * ((C : Int) * E - B) := by rw [hA_z]
      _ = (p : Int) * A + (C : Int) * ((F : Int) * E) - (F : Int) * B := by
            rw [Int.mul_sub]
            have t1 : (F : Int) * ((C : Int) * E) = (C : Int) * ((F : Int) * E) := by ac_rfl
            rw [t1]; omega
      _ = (p : Int) * A + (C : Int) * (4 * (B : Int) * B * D + 1) - (F : Int) * B := by
            rw [hE_z]
      _ = (p : Int) * A + C + (B : Int) * (4 * (B : Int) * D * C - F) := by
            rw [Int.mul_add, Int.mul_one, Int.mul_sub]
            have t1 : (C : Int) * (4 * (B : Int) * B * D) = (B : Int) * (4 * (B : Int) * D * C) := by ac_rfl
            have t2 : (B : Int) * F = (F : Int) * B := by ac_rfl
            rw [t1, t2]; omega
      _ = (p : Int) * A + C + (B : Int) * p := by
            have : (4 : Int) * B * D * C - F = (p : Int) := by omega
            rw [this]
      _ = (p : Int) * ((A : Int) + B) + C := by
            rw [Int.mul_add]
            have t : (B : Int) * p = (p : Int) * B := by ac_rfl
            rw [t]; omega
  have hros : 4 * A * B * C * D = p * (A + B) + C := by exact_mod_cast hros_z
  refine ⟨B * C * D, A * C * D, p * A * B * D, ?_, ?_, ?_, ?_⟩
  · exact nat_pos_mul (nat_pos_mul hB hC_pos) hD
  · exact nat_pos_mul (nat_pos_mul hA_pos hC_pos) hD
  · exact nat_pos_mul (nat_pos_mul (nat_pos_mul hp hA_pos) hB) hD
  · exact rosati_typeI_valid_nat p A B C D hros

def checkCert_2d (d rem F C D _s : Nat) : Bool :=
  let k := 4 * C * D
  let k1 := Nat.gcd k 24
  let k2 := Nat.gcd k d
  let f1 := Nat.gcd F 24
  let f2 := Nat.gcd F d
  (0 < F) && (0 < C) && (0 < D) && (Nat.gcd k F == 1) &&
  checkSplit k d k1 k2 && checkSplit F d f1 f2 &&
  ((1 + F) % k1 == 0) && ((rem + F) % k2 == 0) &&
  ((1 + 4 * C * C * D) % f1 == 0) && ((rem * rem + 4 * C * C * D) % f2 == 0)

theorem checkCert_2d_sound (d rem F C D s : Nat)
    (h : checkCert_2d d rem F C D s = true) :
    ∀ p : Nat, 0 < p → p % 24 = 1 → p % d = rem → ES p := by
  unfold checkCert_2d at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hF, hC⟩, hD⟩, hcop⟩, hsp1⟩, hsp2⟩, h1⟩, h2⟩, h3⟩, h4⟩
  intro p hp hp24 hpd
  have h4cd_pos : 0 < 4 * C * D := nat_pos_mul (nat_pos_mul (by decide) hC) hD
  have hdvd1 : (4 * C * D) ∣ (p + F) := by
    have := dvd_linear_of_mod24_modd hsp1 hp24 hpd (a := 1) (b := F)
      (by simpa using h1) (by simpa using h2)
    simpa using this
  have hdvd2 : F ∣ (p * p + 4 * C * C * D) :=
    dvd_sq_of_mod24_modd hsp2 hp24 hpd h3 h4
  let B := (p + F) / (4 * C * D)
  have hB_mul : (4 * C * D) * B = p + F := nat_mul_div_eq hdvd1
  have hB_pos : 0 < B := nat_div_pos_of_dvd h4cd_pos (by omega) hdvd1
  have h4cd_eq : (4 * C * D) * (p * B + C) = (p * p + 4 * C * C * D) + p * F := by
    calc (4 * C * D) * (p * B + C)
        = p * ((4 * C * D) * B) + 4 * C * C * D := by
            rw [Nat.mul_add]; congr 1 <;> ac_rfl
      _ = p * (p + F) + 4 * C * C * D := by rw [hB_mul]
      _ = (p * p + 4 * C * C * D) + p * F := by
            rw [Nat.mul_add, Nat.add_right_comm]
  have hF_dvd_mul : F ∣ (4 * C * D) * (p * B + C) := by
    rw [h4cd_eq]
    exact Nat.dvd_add hdvd2 ⟨p, by ac_rfl⟩
  have hcop' : Nat.Coprime F (4 * C * D) := Nat.Coprime.symm hcop
  have hF_dvd : F ∣ (p * B + C) := hcop'.dvd_of_dvd_mul_left hF_dvd_mul
  let A := (p * B + C) / F
  have hA_mul : F * A = p * B + C := nat_mul_div_eq hF_dvd
  have hA_pos : 0 < A := nat_div_pos_of_dvd hF (by omega) hF_dvd
  have hros : 4 * A * B * C * D = p * (A + B) + C := by
    calc 4 * A * B * C * D
        = A * ((4 * C * D) * B) := by ac_rfl
      _ = A * (p + F) := by rw [hB_mul]
      _ = p * A + F * A := by rw [Nat.mul_add]; congr 1 <;> ac_rfl
      _ = p * A + (p * B + C) := by rw [hA_mul]
      _ = p * (A + B) + C := by rw [Nat.mul_add, Nat.add_assoc]
  refine ⟨B * C * D, A * C * D, p * A * B * D, ?_, ?_, ?_, ?_⟩
  · exact nat_pos_mul (nat_pos_mul hB_pos hC) hD
  · exact nat_pos_mul (nat_pos_mul hA_pos hC) hD
  · exact nat_pos_mul (nat_pos_mul (nat_pos_mul hp hA_pos) hB_pos) hD
  · exact rosati_typeI_valid_nat p A B C D hros

inductive SalezEq
  | eq1a | eq1b | eq1c | eq2a | eq2b | eq2c | eq2d
  deriving Repr, DecidableEq

def checkCert (eq : SalezEq) (d rem p1 p2 p3 p4 : Nat) : Bool :=
  (0 < d) && (rem < d) &&
  match eq with
  | .eq1a => checkCert_1a d rem p1 p2 p3 p4
  | .eq1b => checkCert_1b d rem p1 p2 p3 p4
  | .eq1c => checkCert_1c d rem p1 p2 p3 p4
  | .eq2a => checkCert_2a d rem p1 p2 p3 p4
  | .eq2b => checkCert_2b d rem p1 p2 p3 p4
  | .eq2c => checkCert_2c d rem p1 p2 p3 p4
  | .eq2d => checkCert_2d d rem p1 p2 p3 p4

theorem checkCert_sound (eq : SalezEq) (d rem p1 p2 p3 p4 : Nat)
    (h : checkCert eq d rem p1 p2 p3 p4 = true) :
    0 < d ∧ rem < d ∧ (∀ p : Nat, 0 < p → p % 24 = 1 → p % d = rem → ES p) := by
  unfold checkCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hd, hrem⟩, hcert⟩
  refine ⟨hd, hrem, ?_⟩
  cases eq with
  | eq1a => exact checkCert_1a_sound d rem p1 p2 p3 p4 hcert
  | eq1b => exact checkCert_1b_sound d rem p1 p2 p3 p4 hcert
  | eq1c => exact checkCert_1c_sound d rem p1 p2 p3 p4 hcert
  | eq2a => exact checkCert_2a_sound d rem p1 p2 p3 p4 hcert
  | eq2b => exact checkCert_2b_sound d rem p1 p2 p3 p4 hcert
  | eq2c => exact checkCert_2c_sound d rem p1 p2 p3 p4 hcert
  | eq2d => exact checkCert_2d_sound d rem p1 p2 p3 p4 hcert

end VerifiedChecker
