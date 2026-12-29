import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Formalized Lemmas for the Erdős–Straus Experimental Investigation

Twelve theorem families (56 theorems) formalized in Lean 4.36.0 + Mathlib 4:
1. Exact validity of Type I and Type II parameterizations over `ℕ` and `ℚ`.
2. Type II algebraic factorization, Coppersmith linear root `b + c*p = a*v`,
   and the trivial short-vector collapse identity `4*c*d*(y + c*p) - N = 4*c*d*y - 1`.
3. Coppersmith phase boundary `ρ < 1 ↔ a < M^((1-β)/β)` and the exact
   zero-approximation theorem that every `a = 1` Type II hit strictly satisfies `ρ < 1`.
4. Legendre repulsion for `d = 1`: `q ∣ e` and `e ∣ (a+b)` force `IsSquare (-(p : ZMod q))`,
   so Class R (`q ≡ 3 mod 4`, `(p|q) = 1`) admits zero `d = 1` Type II solutions.
5. Soundness of Salez-style Layer 1 and Layer 2 (`e ∈ {3,7,11,15,19,23}`) sieve rules.
6. Type I/II Legendre parity, QR-subgroup sum obstruction, `M_q` always-square identity,
   quadratic reciprocity lock-in, and composite-`e` inherited QR obstruction.
7. Complete Salez (2014) modular equations `(1c), (2b), (2c), (2d)` (arXiv:1406.6307)
   and Bradford (2024) exact `f(p)` Type I / Type II divisor-counting soundness.
8. Stage 14/15 engine & sieve soundness invariants:
   multiplication & square reduction (`is_square64`), Word-OR bit-shift periodicity
   (`build_local_pattern`), density-ranked Stage A/B partition invariance, and
   128-bit Barrett modulo exactness (`build_g9_wheel.c`).
9. The 2–3 QR Conspiracy & pure-QR semigroup complete obstruction:
   for `p ≡ 1 (mod 24)` and `q ≡ 3 (mod 4)`, `2` and `3` can divide `(pq+1)/4` or `(p+q)/4`
   only when they are quadratic residues mod `q`; and if all prime factors of `M` lie in `QR_q`,
   no pair `(a, b)` with `a*b ∣ M` satisfies `q ∣ (a+b)`.
10. Complete Mordell-24 prime reduction, remaining Salez (2014) modular equations & `q=7` zero additive avoidance (43 theorems total):
   every `n ∈ [2, N]` reduces to primes `p ≡ 1 (mod 24)` (`es_reduces_to_primes`, `es_not_1mod24`,
   `erdos_straus_reduces_to_primes_1mod24`), `salez_eq1a_sound`, `salez_eq1b_sound`,
   `salez_eq2a_sound` complete formal soundness for all 7/7 Salez (2014) equations, and
   `q7_zero_additive_avoidance` proves that for `p ≡ 1 (mod 8)`, any single QNR prime divisor of
   `(7p+1)/4` forces a Type I solution mod 7.
11. Generalized `<2, 3>` subgroup coverage & `q ≡ 7 (mod 8)` zero additive avoidance (47 theorems total):
   `two_pow_qnr_coverage`, `two_three_subgroup_coverage`, `two_gen_qr_zero_additive_avoidance`
   (`2^((q-3)/4) ∣ M` and `¬ (q ∣ M)` force zero additive avoidance when `2` generates `QR_q`),
   and concrete instantiation `q23_2pow5_zero_additive_avoidance` (`32 ∣ M` for `q = 23`).
12. Dahan (2026, arXiv:2608.24035v2) fixed-point-free involution & dual two-parameter criteria (56 theorems total):
   `es_prime_iff_typeI_or_typeII`, `dahan_involution_involutive`,
   `dahan_involution_no_fixed_point`, `dahan_involution_half_card`,
   `dahan_lemma42_prime_residues_le_half`, `dahan_lemma310_coprime_reduction`,
   `dahan_lemma312_sieve_disjoint`, `dahan_thm39_typeII_iff`, and `dahan_thm314_typeI_iff`.
-/

namespace ErdosStraus

/-! ## Family 1: Exact Validity of Type I and Type II Parameterizations -/

theorem typeI_valid_nat (p a b c d e : ℕ)
    (h1 : 4 * a * b * d = p * e + 1) (h2 : a + b = c * e) :
    4 * (d * c * a) * (d * c * b) * (p * a * b * d) =
      p * ((d * c * a) * (d * c * b) +
           (d * c * a) * (p * a * b * d) +
           (d * c * b) * (p * a * b * d)) := by
  have h1z : (4 * a * b * d : ℤ) = p * e + 1 := by exact_mod_cast h1
  have h2z : (a + b : ℤ) = c * e := by exact_mod_cast h2
  zify
  calc
    (4 : ℤ) * (d * c * a) * (d * c * b) * (p * a * b * d)
        = (p * c ^ 2 * d ^ 2 * a * b) * (4 * a * b * d) := by ring
    _   = (p * c ^ 2 * d ^ 2 * a * b) * (p * e + 1) := by rw [h1z]
    _   = p * (d * c * a) * (d * c * b) +
          p * (p * d ^ 2 * c * a * b) * (c * e) := by ring
    _   = p * (d * c * a) * (d * c * b) +
          p * (p * d ^ 2 * c * a * b) * (a + b) := by rw [← h2z]
    _   = p * ((d * c * a) * (d * c * b) +
               (d * c * a) * (p * a * b * d) +
               (d * c * b) * (p * a * b * d)) := by ring

theorem typeI_valid_rat (p a b c d e : ℕ)
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h1 : 4 * a * b * d = p * e + 1) (h2 : a + b = c * e) :
    (4 : ℚ) / p =
      1 / (d * c * a : ℚ) + 1 / (d * c * b : ℚ) + 1 / (p * a * b * d : ℚ) := by
  have hp' : (p : ℚ) ≠ 0 := by positivity
  have ha' : (a : ℚ) ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := by positivity
  have hc' : (c : ℚ) ≠ 0 := by positivity
  have hd' : (d : ℚ) ≠ 0 := by positivity
  have h1q : (4 : ℚ) * a * b * d = p * e + 1 := by exact_mod_cast h1
  have h2q : (a : ℚ) + b = c * e := by exact_mod_cast h2
  field_simp
  linear_combination (c : ℚ) * h1q - (p : ℚ) * h2q

theorem typeII_valid_nat (p a b c d e : ℕ)
    (h1 : 4 * a * b * d = p + e) (h2 : a + b = c * e) :
    4 * (d * a * b) * (p * d * c * a) * (p * d * c * b) =
      p * ((d * a * b) * (p * d * c * a) +
           (d * a * b) * (p * d * c * b) +
           (p * d * c * a) * (p * d * c * b)) := by
  have h1z : (4 * a * b * d : ℤ) = p + e := by exact_mod_cast h1
  have h2z : (a + b : ℤ) = c * e := by exact_mod_cast h2
  zify
  calc
    (4 : ℤ) * (d * a * b) * (p * d * c * a) * (p * d * c * b)
        = (p ^ 2 * c ^ 2 * d ^ 2 * a * b) * (4 * a * b * d) := by ring
    _   = (p ^ 2 * c ^ 2 * d ^ 2 * a * b) * (p + e) := by rw [h1z]
    _   = p * ((p * d * c * a) * (p * d * c * b)) +
          p * (p * d ^ 2 * c * a * b) * (c * e) := by ring
    _   = p * ((p * d * c * a) * (p * d * c * b)) +
          p * (p * d ^ 2 * c * a * b) * (a + b) := by rw [← h2z]
    _   = p * ((d * a * b) * (p * d * c * a) +
               (d * a * b) * (p * d * c * b) +
               (p * d * c * a) * (p * d * c * b)) := by ring

theorem typeII_valid_rat (p a b c d e : ℕ)
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h1 : 4 * a * b * d = p + e) (h2 : a + b = c * e) :
    (4 : ℚ) / p =
      1 / (d * a * b : ℚ) + 1 / (p * d * c * a : ℚ) + 1 / (p * d * c * b : ℚ) := by
  have hp' : (p : ℚ) ≠ 0 := by positivity
  have ha' : (a : ℚ) ≠ 0 := by positivity
  have hb' : (b : ℚ) ≠ 0 := by positivity
  have hc' : (c : ℚ) ≠ 0 := by positivity
  have hd' : (d : ℚ) ≠ 0 := by positivity
  have h1q : (4 : ℚ) * a * b * d = p + e := by exact_mod_cast h1
  have h2q : (a : ℚ) + b = c * e := by exact_mod_cast h2
  field_simp
  linear_combination (c : ℚ) * h1q - h2q

/-! ## Family 2: Type II Factorization, Coppersmith Root, and Trivial Collapse -/

theorem typeII_factorization_identity (p a b c d e : ℤ)
    (h1 : 4 * a * b * d = p + e) (h2 : a + b = c * e) :
    (4 * c * d * a - 1) * (4 * c * d * b - 1) = 4 * d * c ^ 2 * p + 1 := by
  linear_combination 4 * c * d * (c * h1 - h2)

theorem coppersmith_linear_root (p a b c d e : ℤ)
    (h1 : 4 * a * b * d = p + e) (h2 : a + b = c * e) :
    b + c * p = a * (4 * c * d * b - 1) := by
  linear_combination h2 - c * h1

theorem trivial_collapse_identity (p c d y : ℤ) :
    (4 * c * d) * (y + c * p) - (4 * d * c ^ 2 * p + 1) = (4 * c * d) * y - 1 := by
  ring

/-! ## Family 3: Coppersmith Phase Boundary & Exact `a = 1` Theorem -/

theorem coppersmith_phase_boundary (M a b : ℝ)
    (hM : 1 < M) (ha : 0 < a) (hb : 0 < b)
    (hN : 1 < (M * a) * (M * b))
    (hβ0 : 0 < Real.log (M * b) / Real.log ((M * a) * (M * b)))
    (hβ1 : Real.log (M * b) / Real.log ((M * a) * (M * b)) < 1) :
    let u := M * a
    let v := M * b
    let N := u * v
    let β := Real.log v / Real.log N
    Real.log b / (β ^ 2 * Real.log N) < 1 ↔ a < M ^ ((1 - β) / β) := by
  dsimp only
  set u : ℝ := M * a
  set v : ℝ := M * b
  set N : ℝ := u * v
  set β : ℝ := Real.log v / Real.log N
  have hM0 : 0 < M := by linarith
  have hlogM : 0 < Real.log M := Real.log_pos hM
  have hlogN : 0 < Real.log N := Real.log_pos hN
  have hden : 0 < β ^ 2 * Real.log N := by positivity
  have hlogv : Real.log v = β * Real.log N := by
    dsimp only [β]
    field_simp
  have hlogv_split : Real.log v = Real.log M + Real.log b :=
    Real.log_mul (ne_of_gt hM0) (ne_of_gt hb)
  have hlogu_split : Real.log u = Real.log M + Real.log a :=
    Real.log_mul (ne_of_gt hM0) (ne_of_gt ha)
  have hlogN_split : Real.log N = Real.log u + Real.log v :=
    Real.log_mul (ne_of_gt (mul_pos hM0 ha)) (ne_of_gt (mul_pos hM0 hb))
  have hlogb : Real.log b = β * Real.log N - Real.log M := by linarith
  have hloga : Real.log a = (1 - β) * Real.log N - Real.log M := by linarith
  have hpow_pos : 0 < M ^ ((1 - β) / β) := Real.rpow_pos_of_pos hM0 _
  rw [div_lt_one hden, ← Real.log_lt_log_iff ha hpow_pos, Real.log_rpow hM0]
  constructor
  · intro h
    have h1 : β * Real.log a < (1 - β) * Real.log M := by nlinarith
    rw [div_mul_eq_mul_div, lt_div_iff₀ hβ0]
    linarith
  · intro h
    have h1 : β * Real.log a < (1 - β) * Real.log M := by
      have := mul_lt_mul_of_pos_left h hβ0
      have heq : β * ((1 - β) / β * Real.log M) = (1 - β) * Real.log M := by field_simp
      linarith
    nlinarith

theorem coppersmith_a1_strict_in_bound (M b : ℝ)
    (hu : 1 < M - 1) (huv : M - 1 < M * b - 1) :
    let u := M - 1
    let v := M * b - 1
    let N := u * v
    let β := Real.log v / Real.log N
    Real.log b / (β ^ 2 * Real.log N) < 1 := by
  dsimp only
  set u : ℝ := M - 1
  set v : ℝ := M * b - 1
  set N : ℝ := u * v
  set β : ℝ := Real.log v / Real.log N
  have hu0 : 0 < u := by linarith
  have hv1 : 1 < v := by linarith
  have hv0 : 0 < v := by linarith
  have hM0 : 0 < M := by linarith
  have hb0 : 0 < b := by nlinarith
  have hN1 : 1 < N := by nlinarith
  have hlog_u : 0 < Real.log u := Real.log_pos hu
  have hlog_v : 0 < Real.log v := Real.log_pos hv1
  have hlog_N : 0 < Real.log N := Real.log_pos hN1
  have hlog_uv : Real.log u < Real.log v := Real.log_lt_log hu0 huv
  have hlog_N_eq : Real.log N = Real.log u + Real.log v :=
    Real.log_mul (ne_of_gt hu0) (ne_of_gt hv0)
  have hβ_pos : 0 < β := div_pos hlog_v hlog_N
  have hβ_lt1 : β < 1 := by
    rw [div_lt_one hlog_N]
    linarith
  have hβ_gt_half : (1 : ℝ) / 2 < β := by
    dsimp only [β]
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hlog_N]
    linarith
  have hb_lt_vu : b < v / u := by
    rw [lt_div_iff₀ hu0]
    nlinarith
  have hlog_b_lt : Real.log b < (2 * β - 1) * Real.log N := by
    have h1 : Real.log b < Real.log (v / u) := Real.log_lt_log hb0 hb_lt_vu
    rw [Real.log_div (ne_of_gt hv0) (ne_of_gt hu0)] at h1
    have hlogv_eq : Real.log v = β * Real.log N := by
      dsimp only [β]
      field_simp
    linarith
  have hsq : 2 * β - 1 < β ^ 2 := by nlinarith
  have hlog_b_lt2 : Real.log b < β ^ 2 * Real.log N := by
    have := mul_lt_mul_of_pos_right hsq hlog_N
    linarith
  have hden : 0 < β ^ 2 * Real.log N := by positivity
  exact (div_lt_one hden).mpr hlog_b_lt2

/-! ## Family 4: Legendre Repulsion for `d = 1` -/

theorem legendre_repulsion_d1 {q : ℕ} [Fact q.Prime] (a b p e : ℤ)
    (h1 : 4 * a * b = p + e) (hdvd_q : (q : ℤ) ∣ e) (hdvd_e : e ∣ (a + b)) :
    IsSquare (-(p : ZMod q)) := by
  have hdvd_ab : (q : ℤ) ∣ (a + b) := dvd_trans hdvd_q hdvd_e
  have h_e0 : (e : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd e q).mpr hdvd_q
  have h_ab0 : (a : ZMod q) + (b : ZMod q) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b) q).mpr hdvd_ab
    simpa using this
  have h_a : (a : ZMod q) = -(b : ZMod q) := eq_neg_of_add_eq_zero_left h_ab0
  have h1m : (4 : ZMod q) * (a : ZMod q) * (b : ZMod q) = (p : ZMod q) + (e : ZMod q) := by
    simpa using congrArg (Int.cast (R := ZMod q)) h1
  rw [h_e0, h_a, add_zero] at h1m
  refine ⟨2 * (b : ZMod q), ?_⟩
  linear_combination h1m

theorem class_R_no_d1_solution {q : ℕ} [Fact q.Prime] (hq3 : q % 4 = 3)
    (a b p e : ℤ) (hleg : legendreSym q p = 1)
    (h1 : 4 * a * b = p + e) (hdvd_q : (q : ℤ) ∣ e) (hdvd_e : e ∣ (a + b)) :
    False := by
  have hq2 : q ≠ 2 := by omega
  have hsq : IsSquare (-(p : ZMod q)) := legendre_repulsion_d1 a b p e h1 hdvd_q hdvd_e
  have hneg1 : legendreSym q (-1) = -1 := by
    rw [legendreSym.at_neg_one hq2]
    exact ZMod.χ₄_nat_three_mod_four hq3
  have hnegp : legendreSym q (-p) = -1 := by
    calc
      legendreSym q (-p) = legendreSym q ((-1) * p) := by ring_nf
      _ = legendreSym q (-1) * legendreSym q p := legendreSym.mul q (-1) p
      _ = (-1) * 1 := by rw [hneg1, hleg]
      _ = -1 := by ring
  have hnot_sq : ¬ IsSquare ((-p : ℤ) : ZMod q) :=
    (legendreSym.eq_neg_one_iff q).mp hnegp
  have hsq' : IsSquare ((-p : ℤ) : ZMod q) := by simpa using hsq
  exact hnot_sq hsq'

/-! ## Family 5: Soundness of Salez-Style Sieve Filter Rules -/

theorem salez_l1_filter_sound (p c d a : ℕ)
    (hp : 0 < p) (hc : 0 < c) (hd : 0 < d) (ha : 0 < a)
    (hdvd_u : (4 * c * d * a - 1) ∣ (4 * d * c ^ 2 * p + 1))
    (hv_ge : 4 * c * d - 1 ≤ (4 * d * c ^ 2 * p + 1) / (4 * c * d * a - 1)) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4 * x * y * z = p * (x * y + x * z + y * z) := by
  set M : ℕ := 4 * c * d
  set u : ℕ := M * a - 1
  set N : ℕ := 4 * d * c ^ 2 * p + 1
  set v : ℕ := N / u
  have hM_pos : 4 ≤ M := by
    have : 1 ≤ c * d := Nat.mul_pos hc hd
    dsimp only [M]
    nlinarith
  have hu_pos : 0 < u := by
    have : M ≤ M * a := Nat.le_mul_of_pos_right M ha
    dsimp only [u]
    omega
  have hu_add : u + 1 = M * a := by
    have : 1 ≤ M * a := Nat.mul_pos (by omega) ha
    dsimp only [u]
    omega
  have huv : u * v = N := Nat.mul_div_cancel' hdvd_u
  have h_uv1_z : (u : ℤ) * ((v : ℤ) + 1) = (M : ℤ) * ((c : ℤ) * p + a) := by
    have h1 : (u : ℤ) * v = 4 * d * c ^ 2 * p + 1 := by exact_mod_cast huv
    have h2 : (u : ℤ) + 1 = M * a := by exact_mod_cast hu_add
    have hM_z : (M : ℤ) = 4 * c * d := by rfl
    linear_combination h1 + h2 + (c * p : ℤ) * hM_z.symm
  have hcop : Nat.Coprime u M := by
    have h1 : Nat.gcd u M ∣ (u + 1) := by
      rw [hu_add]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right u M) a
    have h2 : Nat.gcd u M ∣ 1 := by
      have hg := Nat.gcd_dvd_left u M
      exact (Nat.dvd_add_right hg).mp h1
    exact Nat.dvd_one.mp h2
  have hM_dvd_uv1 : M ∣ u * (v + 1) := by
    have hz : (M : ℤ) ∣ (u : ℤ) * (v + 1) := ⟨(c : ℤ) * p + a, h_uv1_z⟩
    exact_mod_cast hz
  have hM_dvd_v1 : M ∣ (v + 1) := hcop.symm.dvd_of_dvd_mul_left hM_dvd_uv1
  set b : ℕ := (v + 1) / M
  have hb_mul : M * b = v + 1 := Nat.mul_div_cancel' hM_dvd_v1
  have hb_pos : 0 < b := by
    have h1 : M ≤ v + 1 := by omega
    exact Nat.div_pos h1 (by omega)
  have h_prod_z : (4 * c * d * a - 1 : ℤ) * (4 * c * d * b - 1) = 4 * d * c ^ 2 * p + 1 := by
    have hM_z : (M : ℤ) = 4 * c * d := by push_cast [M]; ring
    have hu_z : (u : ℤ) = 4 * c * d * a - 1 := by
      have h_z : (u : ℤ) + 1 = M * a := by exact_mod_cast hu_add
      linear_combination h_z + (a : ℤ) * hM_z
    have hv_z : (v : ℤ) = 4 * c * d * b - 1 := by
      have h_z : (M : ℤ) * b = v + 1 := by exact_mod_cast hb_mul
      linear_combination -h_z + (b : ℤ) * hM_z
    have huv_z : (u : ℤ) * v = 4 * d * c ^ 2 * p + 1 := by exact_mod_cast huv
    rw [← hu_z, ← hv_z]
    exact huv_z
  have h_lin_z : (a : ℤ) + b = c * (4 * a * b * d - p) := by
    have hdc_ne : (4 * d * c : ℤ) ≠ 0 := by positivity
    have h4dc : (4 * d * c : ℤ) * (a + b - c * (4 * a * b * d - p)) = 0 := by
      linear_combination -h_prod_z
    have := mul_eq_zero.mp h4dc
    rcases this with h0 | h0
    · exact absurd h0 hdc_ne
    · linarith
  have hc_dvd_ab : c ∣ (a + b) := by
    have hz : (c : ℤ) ∣ ((a : ℤ) + b) := ⟨4 * a * b * d - p, h_lin_z⟩
    exact_mod_cast hz
  set e : ℕ := (a + b) / c
  have he_mul : c * e = a + b := Nat.mul_div_cancel' hc_dvd_ab
  have h1_z : (4 * a * b * d : ℤ) = p + e := by
    have he_z : (c : ℤ) * e = a + b := by exact_mod_cast he_mul
    have hc_ne : (c : ℤ) ≠ 0 := by positivity
    have hdiff : (c : ℤ) * (4 * a * b * d - p - e) = 0 := by
      linear_combination -h_lin_z - he_z
    have := mul_eq_zero.mp hdiff
    rcases this with hc0 | h0
    · exact absurd hc0 hc_ne
    · linarith
  have h1_nat : 4 * a * b * d = p + e := by exact_mod_cast h1_z
  refine ⟨d * a * b, p * d * c * a, p * d * c * b, ?_, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · positivity
  · exact typeII_valid_nat p a b c d e h1_nat he_mul.symm

theorem salez_l2_type2_sound (p e q : ℕ)
    (hp : 0 < p) (he : 0 < e) (hq : 0 < q)
    (h4 : 4 ∣ (p + e)) (hq_dvd : q ∣ (p + e) / 4) (he_dvd : e ∣ (q + 1)) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4 * x * y * z = p * (x * y + x * z + y * z) := by
  set K : ℕ := (p + e) / 4
  have hK_mul : 4 * K = p + e := Nat.mul_div_cancel' h4
  have hK_pos : 0 < K := by
    have : 4 ≤ p + e := Nat.le_of_dvd (by omega) h4
    exact Nat.div_pos this (by norm_num)
  set d : ℕ := K / q
  have hd_mul : q * d = K := Nat.mul_div_cancel' hq_dvd
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hK_pos hq_dvd) hq
  set c : ℕ := (q + 1) / e
  have hc_mul : e * c = q + 1 := Nat.mul_div_cancel' he_dvd
  have hc_pos : 0 < c := Nat.div_pos (Nat.le_of_dvd (by omega) he_dvd) he
  have h1 : 4 * 1 * q * d = p + e := by
    calc 4 * 1 * q * d = 4 * (q * d) := by ring
      _ = 4 * K := by rw [hd_mul]
      _ = p + e := hK_mul
  have h2 : 1 + q = c * e := by linarith
  refine ⟨d * 1 * q, p * d * c * 1, p * d * c * q, ?_, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · positivity
  · exact typeII_valid_nat p 1 q c d e h1 h2

theorem salez_l2_type1_sound (p e q : ℕ)
    (hp : 0 < p) (he : 0 < e) (hq : 0 < q)
    (h4 : 4 ∣ (p * e + 1)) (hq_dvd : q ∣ (p * e + 1) / 4) (he_dvd : e ∣ (q + 1)) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4 * x * y * z = p * (x * y + x * z + y * z) := by
  set M : ℕ := (p * e + 1) / 4
  have hM_mul : 4 * M = p * e + 1 := Nat.mul_div_cancel' h4
  have hM_pos : 0 < M := by
    have hpe : 1 ≤ p * e := Nat.mul_pos hp he
    have : 4 ≤ p * e + 1 := Nat.le_of_dvd (by omega) h4
    exact Nat.div_pos this (by norm_num)
  set d : ℕ := M / q
  have hd_mul : q * d = M := Nat.mul_div_cancel' hq_dvd
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hM_pos hq_dvd) hq
  set c : ℕ := (q + 1) / e
  have hc_mul : e * c = q + 1 := Nat.mul_div_cancel' he_dvd
  have hc_pos : 0 < c := Nat.div_pos (Nat.le_of_dvd (by omega) he_dvd) he
  have h1 : 4 * 1 * q * d = p * e + 1 := by
    calc 4 * 1 * q * d = 4 * (q * d) := by ring
      _ = 4 * M := by rw [hd_mul]
      _ = p * e + 1 := hM_mul
  have h2 : 1 + q = c * e := by linarith
  refine ⟨d * c * 1, d * c * q, p * 1 * q * d, ?_, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · positivity
  · exact typeI_valid_nat p 1 q c d e h1 h2

/-! ## Family 6: Type I/II Legendre Parity & QR-Subgroup Sum Obstruction -/

theorem typeI_no_d1_mod4_eq3 {q : ℕ} [Fact q.Prime] (hq3 : q % 4 = 3)
    (a b p e : ℤ)
    (h1 : 4 * a * b = p * e + 1) (hdvd_q : (q : ℤ) ∣ e) (hdvd_e : e ∣ (a + b)) :
    False := by
  have hdvd_ab : (q : ℤ) ∣ (a + b) := dvd_trans hdvd_q hdvd_e
  have h_e0 : (e : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd e q).mpr hdvd_q
  have h_ab0 : (a : ZMod q) + (b : ZMod q) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b) q).mpr hdvd_ab
    simpa using this
  have h_a : (a : ZMod q) = -(b : ZMod q) := eq_neg_of_add_eq_zero_left h_ab0
  have h1m : (4 : ZMod q) * (a : ZMod q) * (b : ZMod q) = (p : ZMod q) * (e : ZMod q) + 1 := by
    simpa using congrArg (Int.cast (R := ZMod q)) h1
  rw [h_e0, h_a, mul_zero, zero_add] at h1m
  have hsq : (2 * (b : ZMod q)) ^ 2 = -1 := by
    linear_combination -h1m
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq hq3

theorem typeI_legendre_d_parity {q : ℕ} [Fact q.Prime] (hq3 : q % 4 = 3)
    (a b d p e : ℤ)
    (h1 : 4 * a * b * d = p * e + 1) (hdvd_q : (q : ℤ) ∣ e) (hdvd_e : e ∣ (a + b)) :
    legendreSym q d = -1 := by
  have hq2 : q ≠ 2 := by omega
  have hdvd_ab : (q : ℤ) ∣ (a + b) := dvd_trans hdvd_q hdvd_e
  have h_e0 : (e : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd e q).mpr hdvd_q
  have h_ab0 : (a : ZMod q) + (b : ZMod q) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b) q).mpr hdvd_ab
    simpa using this
  have h_a : (a : ZMod q) = -(b : ZMod q) := eq_neg_of_add_eq_zero_left h_ab0
  have h1m : (4 : ZMod q) * (a : ZMod q) * (b : ZMod q) * (d : ZMod q) =
      (p : ZMod q) * (e : ZMod q) + 1 := by
    simpa using congrArg (Int.cast (R := ZMod q)) h1
  rw [h_e0, h_a, mul_zero, zero_add] at h1m
  have hmul : (((2 * b) ^ 2 * d : ℤ) : ZMod q) = ((-1 : ℤ) : ZMod q) := by
    push_cast
    linear_combination -h1m
  have h2b_ne : ((2 * b : ℤ) : ZMod q) ≠ 0 := by
    intro hz
    have hz' : (2 : ZMod q) * (b : ZMod q) = 0 := by simpa using hz
    have : (0 : ZMod q) = -1 := by
      have hsq : ((2 : ZMod q) * (b : ZMod q)) ^ 2 * (d : ZMod q) = -1 := by
        linear_combination -h1m
      rw [hz', zero_pow (by norm_num), zero_mul] at hsq
      exact hsq
    exact one_ne_zero (neg_eq_zero.mp this.symm)
  have hsq1 : legendreSym q (2 * b) * legendreSym q (2 * b) = 1 := by
    have := legendreSym.sq_one q h2b_ne
    simpa [pow_two] using this
  have hleg_eq : legendreSym q ((2 * b) * (2 * b) * d) = legendreSym q (-1) := by
    have hmul' : (((2 * b) * (2 * b) * d : ℤ) : ZMod q) = ((-1 : ℤ) : ZMod q) := by
      simpa [pow_two] using hmul
    simpa [legendreSym] using congrArg (quadraticChar (ZMod q)) hmul'
  rw [legendreSym.mul, legendreSym.mul, hsq1, one_mul] at hleg_eq
  rw [legendreSym.at_neg_one hq2, ZMod.χ₄_nat_three_mod_four hq3] at hleg_eq
  exact hleg_eq

theorem typeII_legendre_d_parity {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (a b d p e : ℤ) (hp0 : (p : ZMod q) ≠ 0)
    (h1 : 4 * a * b * d = p + e) (hdvd_q : (q : ℤ) ∣ e) (hdvd_e : e ∣ (a + b)) :
    legendreSym q d = legendreSym q (-p) := by
  have hdvd_ab : (q : ℤ) ∣ (a + b) := dvd_trans hdvd_q hdvd_e
  have h_e0 : (e : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd e q).mpr hdvd_q
  have h_ab0 : (a : ZMod q) + (b : ZMod q) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b) q).mpr hdvd_ab
    simpa using this
  have h_a : (a : ZMod q) = -(b : ZMod q) := eq_neg_of_add_eq_zero_left h_ab0
  have h1m : (4 : ZMod q) * (a : ZMod q) * (b : ZMod q) * (d : ZMod q) =
      (p : ZMod q) + (e : ZMod q) := by
    simpa using congrArg (Int.cast (R := ZMod q)) h1
  rw [h_e0, h_a, add_zero] at h1m
  have hmul : (((2 * b) ^ 2 * d : ℤ) : ZMod q) = ((-p : ℤ) : ZMod q) := by
    push_cast
    linear_combination -h1m
  have h2b_ne : ((2 * b : ℤ) : ZMod q) ≠ 0 := by
    intro hz
    have hz' : (2 : ZMod q) * (b : ZMod q) = 0 := by simpa using hz
    have hnegp0 : -(p : ZMod q) = 0 := by
      have hsq : ((2 : ZMod q) * (b : ZMod q)) ^ 2 * (d : ZMod q) = -(p : ZMod q) := by
        linear_combination -h1m
      rw [hz', zero_pow (by norm_num), zero_mul] at hsq
      exact hsq.symm
    exact hp0 (neg_eq_zero.mp hnegp0)
  have hsq1 : legendreSym q (2 * b) * legendreSym q (2 * b) = 1 := by
    have := legendreSym.sq_one q h2b_ne
    simpa [pow_two] using this
  have hleg_eq : legendreSym q ((2 * b) * (2 * b) * d) = legendreSym q (-p) := by
    have hmul' : (((2 * b) * (2 * b) * d : ℤ) : ZMod q) = ((-p : ℤ) : ZMod q) := by
      simpa [pow_two] using hmul
    simpa [legendreSym] using congrArg (quadraticChar (ZMod q)) hmul'
  rw [legendreSym.mul, legendreSym.mul, hsq1, one_mul] at hleg_eq
  exact hleg_eq

theorem qr_subgroup_sum_obstruction {q : ℕ} [Fact q.Prime] (hq3 : q % 4 = 3)
    (a b : ℤ) (ha0 : (a : ZMod q) ≠ 0)
    (hsq_a : IsSquare (a : ZMod q)) (hsq_b : IsSquare (b : ZMod q)) :
    ¬ ((q : ℤ) ∣ (a + b)) := by
  intro hdvd
  have h_ab0 : (a : ZMod q) + (b : ZMod q) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b) q).mpr hdvd
    simpa using this
  have h_a : (a : ZMod q) = -(b : ZMod q) := eq_neg_of_add_eq_zero_left h_ab0
  have hb0 : (b : ZMod q) ≠ 0 := by
    intro hb
    rw [hb, neg_zero] at h_a
    exact ha0 h_a
  rcases hsq_a with ⟨x, hx⟩
  rcases hsq_b with ⟨y, hy⟩
  have hy0 : y ≠ 0 := by
    intro hyz
    rw [hyz, mul_zero] at hy
    exact hb0 hy
  have hsq : (x * y⁻¹) ^ 2 = -1 := by
    calc (x * y⁻¹) ^ 2 = (x * x) * (y * y)⁻¹ := by ring
      _ = (a : ZMod q) * (b : ZMod q)⁻¹ := by rw [← hx, ← hy]
      _ = (-(b : ZMod q)) * (b : ZMod q)⁻¹ := by rw [h_a]
      _ = -((b : ZMod q) * (b : ZMod q)⁻¹) := by ring
      _ = -1 := by rw [mul_inv_cancel₀ hb0]
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq hq3

theorem typeI_Mq_always_square {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2)
    (p M : ℤ) (hM : 4 * M = p * q + 1) :
    IsSquare (M : ZMod q) ∧ legendreSym q M = 1 := by
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
    have hq_le : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hq_ge : 2 ≤ q := (Fact.out : q.Prime).two_le
    omega
  have h_q0 : (q : ZMod q) = 0 := ZMod.natCast_self q
  have h4M : (4 : ZMod q) * (M : ZMod q) = 1 := by
    have := congrArg (Int.cast (R := ZMod q)) hM
    simpa [h_q0] using this
  have hM_eq : (M : ZMod q) = (2 : ZMod q)⁻¹ * (2 : ZMod q)⁻¹ := by
    have h4 : (4 : ZMod q) = (2 : ZMod q) * (2 : ZMod q) := by norm_num
    rw [h4] at h4M
    calc (M : ZMod q)
        = ((2 : ZMod q)⁻¹ * (2 : ZMod q)⁻¹) * ((2 : ZMod q) * (2 : ZMod q) * (M : ZMod q)) := by
            field_simp [h2_ne]
      _ = ((2 : ZMod q)⁻¹ * (2 : ZMod q)⁻¹) * 1 := by rw [h4M]
      _ = (2 : ZMod q)⁻¹ * (2 : ZMod q)⁻¹ := mul_one _
  have hsq : IsSquare (M : ZMod q) := ⟨(2 : ZMod q)⁻¹, hM_eq⟩
  have hM_ne : (M : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h4M
    exact zero_ne_one h4M
  exact ⟨hsq, (legendreSym.eq_one_iff q hM_ne).mpr hsq⟩

theorem qr_reciprocity_lockin {q1 q2 : ℕ} [Fact q1.Prime] [Fact q2.Prime]
    (hq1 : q1 % 4 = 3) (hq2 : q2 % 4 = 3)
    (hrec : legendreSym q1 (q2 : ℤ) = -1)
    (p : ℤ) (hp_qr : legendreSym q2 p = 1) :
    ¬ ((q2 : ℤ) ∣ (p + (q1 : ℤ))) ∧ ¬ ((q2 : ℤ) ∣ (p * (q1 : ℤ) + 1)) := by
  have hq2_ne2 : q2 ≠ 2 := by omega
  have hqr : legendreSym q2 (q1 : ℤ) = -legendreSym q1 (q2 : ℤ) :=
    legendreSym.quadratic_reciprocity_three_mod_four hq1 hq2
  have hq1_q2 : legendreSym q2 (q1 : ℤ) = 1 := by
    rw [hrec] at hqr
    norm_num at hqr
    exact hqr
  have hneg1 : legendreSym q2 (-1) = -1 := by
    rw [legendreSym.at_neg_one hq2_ne2]
    exact ZMod.χ₄_nat_three_mod_four hq2
  constructor
  · intro hdvd
    have h0 : ((p + (q1 : ℤ) : ℤ) : ZMod q2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (p + (q1 : ℤ)) q2).mpr hdvd
    have hp_eq : (p : ZMod q2) = ((-(q1 : ℤ) : ℤ) : ZMod q2) := by
      push_cast at h0 ⊢
      linear_combination h0
    have hleg_eq : legendreSym q2 p = legendreSym q2 (-(q1 : ℤ)) := by
      simpa [legendreSym] using congrArg (quadraticChar (ZMod q2)) hp_eq
    rw [show (-(q1 : ℤ)) = (-1) * (q1 : ℤ) by ring, legendreSym.mul, hneg1, hq1_q2] at hleg_eq
    linarith
  · intro hdvd
    have h0 : ((p * (q1 : ℤ) + 1 : ℤ) : ZMod q2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (p * (q1 : ℤ) + 1) q2).mpr hdvd
    have hmul_eq : ((p * (q1 : ℤ) : ℤ) : ZMod q2) = ((-1 : ℤ) : ZMod q2) := by
      push_cast at h0 ⊢
      linear_combination h0
    have hleg_eq : legendreSym q2 (p * (q1 : ℤ)) = legendreSym q2 (-1) := by
      simpa [legendreSym] using congrArg (quadraticChar (ZMod q2)) hmul_eq
    rw [legendreSym.mul, hp_qr, hq1_q2, hneg1] at hleg_eq
    norm_num at hleg_eq

theorem composite_e_qr_obstruction {q : ℕ} [Fact q.Prime] (hq3 : q % 4 = 3)
    (e M a b d : ℤ) (hq_dvd : (q : ℤ) ∣ e) (hM0 : (M : ZMod q) ≠ 0)
    (h_all_qr : ∀ x : ℤ, x ∣ M → IsSquare (x : ZMod q))
    (h_fac : a * b * d = M) :
    ¬ (e ∣ (a + b)) := by
  intro he
  have ha_dvd : a ∣ M := ⟨b * d, by linarith⟩
  have hb_dvd : b ∣ M := ⟨a * d, by linarith⟩
  have ha0 : (a : ZMod q) ≠ 0 := by
    intro hz
    apply hM0
    have hfm : (a : ZMod q) * (b : ZMod q) * (d : ZMod q) = (M : ZMod q) := by
      simpa using congrArg (Int.cast (R := ZMod q)) h_fac
    rw [hz, zero_mul, zero_mul] at hfm
    exact hfm.symm
  exact qr_subgroup_sum_obstruction hq3 a b ha0 (h_all_qr a ha_dvd) (h_all_qr b hb_dvd)
    (dvd_trans hq_dvd he)

/-! ## Family 7: Salez (2014) Complete Modular Equations & Bradford (2024) Counting -/

theorem rosati_typeI_valid_nat (p A B C D : ℕ)
    (h : 4 * A * B * C * D = p * (A + B) + C) :
    4 * (B * C * D) * (A * C * D) * (p * A * B * D) =
      p * ((B * C * D) * (A * C * D) +
           (B * C * D) * (p * A * B * D) +
           (A * C * D) * (p * A * B * D)) := by
  have hz : (4 * A * B * C * D : ℤ) = p * (A + B) + C := by exact_mod_cast h
  zify
  calc
    (4 : ℤ) * (B * C * D) * (A * C * D) * (p * A * B * D)
        = (p * A * B * C * D ^ 2) * (4 * A * B * C * D) := by ring
    _   = (p * A * B * C * D ^ 2) * (p * (A + B) + C) := by rw [hz]
    _   = p * ((B * C * D) * (A * C * D) +
               (B * C * D) * (p * A * B * D) +
               (A * C * D) * (p * A * B * D)) := by ring

theorem salez_eq1c_sound (p B D E : ℕ)
    (hp : 0 < p) (hB : 0 < B) (hD : 0 < D) (hE : 0 < E)
    (hdvd : (4 * B * D * E) ∣ (p + E + 4 * B * B * D)) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4 * x * y * z = p * (x * y + x * z + y * z) := by
  have h4bd_dvd_tot : (4 * B * D) ∣ (p + E + 4 * B * B * D) :=
    dvd_trans ⟨E, by ring⟩ hdvd
  have h4bd_dvd_sq : (4 * B * D) ∣ (4 * B * B * D) := ⟨B, by ring⟩
  have h4bd_dvd : (4 * B * D) ∣ (p + E) := (Nat.dvd_add_left h4bd_dvd_sq).mp h4bd_dvd_tot
  set A : ℕ := (p + E) / (4 * B * D)
  set C : ℕ := (p + E + 4 * B * B * D) / (4 * B * D * E)
  have hA_mul : (4 * B * D) * A = p + E := Nat.mul_div_cancel' h4bd_dvd
  have hC_mul : (4 * B * D * E) * C = p + E + 4 * B * B * D := Nat.mul_div_cancel' hdvd
  have hA_pos : 0 < A := Nat.div_pos (Nat.le_of_dvd (by positivity) h4bd_dvd) (by positivity)
  have hC_pos : 0 < C := Nat.div_pos (Nat.le_of_dvd (by positivity) hdvd) (by positivity)
  have h1 : 4 * A * B * D = p + E := by linarith
  have h2_z : (A : ℤ) + B = C * E := by
    have hA_z : (4 * B * D : ℤ) * A = p + E := by exact_mod_cast hA_mul
    have hC_z : (4 * B * D * E : ℤ) * C = p + E + 4 * B * B * D := by exact_mod_cast hC_mul
    have h4bd_ne : (4 * B * D : ℤ) ≠ 0 := by positivity
    have hdiff : (4 * B * D : ℤ) * ((A : ℤ) + B - C * E) = 0 := by
      linear_combination hA_z - hC_z
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exact absurd h0 h4bd_ne
    · linarith
  have h2 : A + B = C * E := by exact_mod_cast h2_z
  refine ⟨D * A * B, p * D * C * A, p * D * C * B, by positivity, by positivity, by positivity, ?_⟩
  exact typeII_valid_nat p A B C D E h1 h2

theorem salez_eq2b_sound (p B C F : ℕ)
    (hp : 0 < p) (hB : 0 < B) (hC : 0 < C) (hF : 0 < F)
    (h1 : (4 * B * C) ∣ (p + F)) (h2 : F ∣ (p * B + C)) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4 * x * y * z = p * (x * y + x * z + y * z) := by
  set D : ℕ := (p + F) / (4 * B * C)
  set A : ℕ := (p * B + C) / F
  have hD_mul : (4 * B * C) * D = p + F := Nat.mul_div_cancel' h1
  have hA_mul : F * A = p * B + C := Nat.mul_div_cancel' h2
  have hD_pos : 0 < D := Nat.div_pos (Nat.le_of_dvd (by positivity) h1) (by positivity)
  have hA_pos : 0 < A := Nat.div_pos (Nat.le_of_dvd (by positivity) h2) (by positivity)
  have hros_z : (4 * A * B * C * D : ℤ) = p * (A + B) + C := by
    have hD_z : (4 * B * C : ℤ) * D = p + F := by exact_mod_cast hD_mul
    have hA_z : (F : ℤ) * A = p * B + C := by exact_mod_cast hA_mul
    calc (4 : ℤ) * A * B * C * D
        = A * ((4 * B * C) * D) := by ring
      _ = A * (p + F) := by rw [hD_z]
      _ = p * A + F * A := by ring
      _ = p * A + (p * B + C) := by rw [hA_z]
      _ = p * (A + B) + C := by ring
  have hros : 4 * A * B * C * D = p * (A + B) + C := by exact_mod_cast hros_z
  refine ⟨B * C * D, A * C * D, p * A * B * D, by positivity, by positivity, by positivity, ?_⟩
  exact rosati_typeI_valid_nat p A B C D hros

theorem salez_eq2c_sound (p B D F : ℕ)
    (hp : 0 < p) (hB : 0 < B) (hD : 0 < D) (hF : 0 < F)
    (h1 : (4 * B * D) ∣ (p + F)) (h2 : F ∣ (4 * B * B * D + 1)) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4 * x * y * z = p * (x * y + x * z + y * z) := by
  set C : ℕ := (p + F) / (4 * B * D)
  set E : ℕ := (4 * B * B * D + 1) / F
  have hC_mul : (4 * B * D) * C = p + F := Nat.mul_div_cancel' h1
  have hE_mul : F * E = 4 * B * B * D + 1 := Nat.mul_div_cancel' h2
  have hC_pos : 0 < C := Nat.div_pos (Nat.le_of_dvd (by positivity) h1) (by positivity)
  have hE_pos : 0 < E := Nat.div_pos (Nat.le_of_dvd (by positivity) h2) (by positivity)
  have hB_lt_CE : B < C * E := by
    have hmul_lt : (4 * B * D * F) * B < (4 * B * D * F) * (C * E) := by
      calc (4 * B * D * F) * B
          = F * (4 * B * B * D) := by ring
        _ < (p + F) * (4 * B * B * D + 1) := by
          have : F * (4 * B * B * D) < F * (4 * B * B * D + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hF
          have : F * (4 * B * B * D + 1) ≤ (p + F) * (4 * B * B * D + 1) := Nat.mul_le_mul_right _ (by omega)
          omega
        _ = ((4 * B * D) * C) * (F * E) := by rw [hC_mul, hE_mul]
        _ = (4 * B * D * F) * (C * E) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  set A : ℕ := C * E - B
  have hA_pos : 0 < A := by omega
  have hAB : A + B = C * E := by omega
  have hros_z : (4 * A * B * C * D : ℤ) = p * (A + B) + C := by
    have hC_z : (4 * B * D : ℤ) * C = p + F := by exact_mod_cast hC_mul
    have hE_z : (F : ℤ) * E = 4 * B * B * D + 1 := by exact_mod_cast hE_mul
    have hA_z : (A : ℤ) = C * E - B := by
      have : (A : ℤ) + B = C * E := by exact_mod_cast hAB
      linarith
    calc (4 : ℤ) * A * B * C * D
        = A * ((4 * B * D) * C) := by ring
      _ = A * (p + F) := by rw [hC_z]
      _ = p * A + F * A := by ring
      _ = p * A + F * (C * E - B) := by rw [hA_z]
      _ = p * A + C * (F * E) - B * F := by ring
      _ = p * A + C * (4 * B * B * D + 1) - B * F := by rw [hE_z]
      _ = p * A + C + B * ((4 * B * D) * C - F) := by ring
      _ = p * A + C + B * p := by rw [hC_z]; ring
      _ = p * (A + B) + C := by ring
  have hros : 4 * A * B * C * D = p * (A + B) + C := by exact_mod_cast hros_z
  refine ⟨B * C * D, A * C * D, p * A * B * D, by positivity, by positivity, by positivity, ?_⟩
  exact rosati_typeI_valid_nat p A B C D hros

theorem salez_eq2d_sound (p C D F : ℕ)
    (hp : 0 < p) (hC : 0 < C) (hD : 0 < D) (hF : 0 < F)
    (h1 : (4 * C * D) ∣ (p + F)) (h2 : F ∣ (p * p + 4 * C * C * D))
    (hcop : Nat.Coprime (4 * C * D) F) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      4 * x * y * z = p * (x * y + x * z + y * z) := by
  set B : ℕ := (p + F) / (4 * C * D)
  have hB_mul : (4 * C * D) * B = p + F := Nat.mul_div_cancel' h1
  have hB_pos : 0 < B := Nat.div_pos (Nat.le_of_dvd (by positivity) h1) (by positivity)
  have h4cd_eq : (4 * C * D) * (p * B + C) = (p * p + 4 * C * C * D) + p * F := by
    calc (4 * C * D) * (p * B + C)
        = p * ((4 * C * D) * B) + 4 * C * C * D := by ring
      _ = p * (p + F) + 4 * C * C * D := by rw [hB_mul]
      _ = (p * p + 4 * C * C * D) + p * F := by ring
  have hF_dvd_mul : F ∣ (4 * C * D) * (p * B + C) := by
    rw [h4cd_eq]
    exact dvd_add h2 ⟨p, by ring⟩
  have hF_dvd : F ∣ (p * B + C) := hcop.symm.dvd_of_dvd_mul_left hF_dvd_mul
  set A : ℕ := (p * B + C) / F
  have hA_mul : F * A = p * B + C := Nat.mul_div_cancel' hF_dvd
  have hA_pos : 0 < A := Nat.div_pos (Nat.le_of_dvd (by positivity) hF_dvd) (by positivity)
  have hros_z : (4 * A * B * C * D : ℤ) = p * (A + B) + C := by
    have hB_z : (4 * C * D : ℤ) * B = p + F := by exact_mod_cast hB_mul
    have hA_z : (F : ℤ) * A = p * B + C := by exact_mod_cast hA_mul
    calc (4 : ℤ) * A * B * C * D
        = A * ((4 * C * D) * B) := by ring
      _ = A * (p + F) := by rw [hB_z]
      _ = p * A + F * A := by ring
      _ = p * A + (p * B + C) := by rw [hA_z]
      _ = p * (A + B) + C := by ring
  have hros : 4 * A * B * C * D = p * (A + B) + C := by exact_mod_cast hros_z
  refine ⟨B * C * D, A * C * D, p * A * B * D, by positivity, by positivity, by positivity, ?_⟩
  exact rosati_typeI_valid_nat p A B C D hros

theorem bradford_typeI_sound (p x d : ℕ)
    (hp : 0 < p) (hx : 0 < x) (hd : 0 < d) (h4x : p < 4 * x)
    (hd_x2 : d ∣ x * x) (hcop : Nat.Coprime (4 * x - p) d)
    (hdiv : (4 * x - p) ∣ (p * x + d)) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧
      4 * x * y * z = p * (x * y + x * z + y * z) := by
  set k : ℕ := 4 * x - p
  have hk_pos : 0 < k := by omega
  have hkp : k + p = 4 * x := by omega
  set d' : ℕ := (x * x) / d
  have hdd' : d * d' = x * x := Nat.mul_div_cancel' hd_x2
  have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd (by positivity) hd_x2) hd
  set y : ℕ := (p * x + d) / k
  have hy_mul : k * y = p * x + d := Nat.mul_div_cancel' hdiv
  have hy_pos : 0 < y := Nat.div_pos (Nat.le_of_dvd (by positivity) hdiv) hk_pos
  have h_cross : d * (x + p * d') = x * (p * x + d) := by
    calc d * (x + p * d') = d * x + p * (d * d') := by ring
      _ = d * x + p * (x * x) := by rw [hdd']
      _ = x * (p * x + d) := by ring
  have hk_dvd_mul : k ∣ d * (x + p * d') := by
    rw [h_cross, ← hy_mul]
    exact ⟨x * y, by ring⟩
  have hk_dvd_q : k ∣ (x + p * d') := hcop.dvd_of_dvd_mul_left hk_dvd_mul
  set q : ℕ := (x + p * d') / k
  have hq_mul : k * q = x + p * d' := Nat.mul_div_cancel' hk_dvd_q
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd (by positivity) hk_dvd_q) hk_pos
  set z : ℕ := p * q
  have hz_pos : 0 < z := Nat.mul_pos hp hq_pos
  refine ⟨y, z, hy_pos, hz_pos, ?_⟩
  have hky_z : (k : ℤ) * y = p * x + d := by exact_mod_cast hy_mul
  have hkq_z : (k : ℤ) * q = x + p * d' := by exact_mod_cast hq_mul
  have hdd'_z : (d : ℤ) * d' = x * x := by exact_mod_cast hdd'
  have hkp_z : (k : ℤ) + p = 4 * x := by exact_mod_cast hkp
  have hk_ne : (k : ℤ) ≠ 0 := by positivity
  have hrel_z : (k : ℤ) * (x * y + x * (p * q)) = (k : ℤ) * y * (k * q) := by
    calc (k : ℤ) * (x * y + x * (p * q))
        = x * ((k : ℤ) * y) + p * x * ((k : ℤ) * q) := by ring
      _ = x * (p * x + d) + p * x * (x + p * d') := by rw [hky_z, hkq_z]
      _ = 2 * p * (x * x) + x * d + p ^ 2 * x * d' := by ring
      _ = p * (x * x) + x * d + p ^ 2 * x * d' + p * (d * d') := by rw [hdd'_z]; ring
      _ = (p * x + d) * (x + p * d') := by ring
      _ = ((k : ℤ) * y) * ((k : ℤ) * q) := by rw [hky_z, hkq_z]
      _ = (k : ℤ) * y * (k * q) := by ring
  have hsum_z : (x : ℤ) * y + x * z = y * (k * q) := by
    have hdiff : (k : ℤ) * ((x : ℤ) * y + x * z - y * (k * q)) = 0 := by
      change (k : ℤ) * ((x : ℤ) * y + x * (p * q) - y * (k * q)) = 0
      linear_combination hrel_z
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exact absurd h0 hk_ne
    · linarith
  have hz_z : (z : ℤ) = p * q := by exact_mod_cast (rfl : z = p * q)
  have hmain_z : (4 : ℤ) * x * y * z = p * (x * y + x * z + y * z) := by
    calc (4 : ℤ) * x * y * z
        = ((k : ℤ) + p) * y * z := by rw [hkp_z]
      _ = p * (y * (k * q) + y * z) := by rw [hz_z]; ring
      _ = p * (x * y + x * z + y * z) := by rw [← hsum_z]
  exact_mod_cast hmain_z

theorem bradford_typeII_sound (p x d : ℕ)
    (hp : 0 < p) (hx : 0 < x) (hd : 0 < d) (h4x : p < 4 * x)
    (hd_x2 : d ∣ x * x) (hcop : Nat.Coprime (4 * x - p) d)
    (hdiv : (4 * x - p) ∣ (x + d)) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧
      4 * x * y * z = p * (x * y + x * z + y * z) := by
  set k : ℕ := 4 * x - p
  have hk_pos : 0 < k := by omega
  have hkp : k + p = 4 * x := by omega
  set d' : ℕ := (x * x) / d
  have hdd' : d * d' = x * x := Nat.mul_div_cancel' hd_x2
  have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd (by positivity) hd_x2) hd
  set y1 : ℕ := (x + d) / k
  have hy1_mul : k * y1 = x + d := Nat.mul_div_cancel' hdiv
  have hy1_pos : 0 < y1 := Nat.div_pos (Nat.le_of_dvd (by positivity) hdiv) hk_pos
  have h_cross : d * (x + d') = x * (x + d) := by
    calc d * (x + d') = d * x + d * d' := by ring
      _ = d * x + x * x := by rw [hdd']
      _ = x * (x + d) := by ring
  have hk_dvd_mul : k ∣ d * (x + d') := by
    rw [h_cross, ← hy1_mul]
    exact ⟨x * y1, by ring⟩
  have hk_dvd_z1 : k ∣ (x + d') := hcop.dvd_of_dvd_mul_left hk_dvd_mul
  set z1 : ℕ := (x + d') / k
  have hz1_mul : k * z1 = x + d' := Nat.mul_div_cancel' hk_dvd_z1
  have hz1_pos : 0 < z1 := Nat.div_pos (Nat.le_of_dvd (by positivity) hk_dvd_z1) hk_pos
  set y : ℕ := p * y1
  set z : ℕ := p * z1
  refine ⟨y, z, Nat.mul_pos hp hy1_pos, Nat.mul_pos hp hz1_pos, ?_⟩
  have hky1_z : (k : ℤ) * y1 = x + d := by exact_mod_cast hy1_mul
  have hkz1_z : (k : ℤ) * z1 = x + d' := by exact_mod_cast hz1_mul
  have hdd'_z : (d : ℤ) * d' = x * x := by exact_mod_cast hdd'
  have hkp_z : (k : ℤ) + p = 4 * x := by exact_mod_cast hkp
  have hk_ne : (k : ℤ) ≠ 0 := by positivity
  have hrel_z : (k : ℤ) * ((k : ℤ) * y1 * z1) = (k : ℤ) * (x * (y1 + z1)) := by
    calc (k : ℤ) * ((k : ℤ) * y1 * z1)
        = ((k : ℤ) * y1) * ((k : ℤ) * z1) := by ring
      _ = (x + d) * (x + d') := by rw [hky1_z, hkz1_z]
      _ = x * x + x * (d + d') + d * d' := by ring
      _ = x * x + x * (d + d') + x * x := by rw [hdd'_z]
      _ = x * ((x + d) + (x + d')) := by ring
      _ = x * ((k : ℤ) * y1 + (k : ℤ) * z1) := by rw [← hky1_z, ← hkz1_z]
      _ = (k : ℤ) * (x * (y1 + z1)) := by ring
  have hsum_z : (k : ℤ) * y1 * z1 = x * (y1 + z1) := by
    have hdiff : (k : ℤ) * ((k : ℤ) * y1 * z1 - x * (y1 + z1)) = 0 := by
      linear_combination hrel_z
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exact absurd h0 hk_ne
    · linarith
  have hy_z : (y : ℤ) = p * y1 := by exact_mod_cast (rfl : y = p * y1)
  have hz_z : (z : ℤ) = p * z1 := by exact_mod_cast (rfl : z = p * z1)
  have hmain_z : (4 : ℤ) * x * y * z = p * (x * y + x * z + y * z) := by
    calc (4 : ℤ) * x * y * z
        = ((k : ℤ) + p) * (p * y1) * (p * z1) := by rw [hkp_z, hy_z, hz_z]
      _ = p ^ 2 * ((k : ℤ) * y1 * z1) + p * ((p * y1) * (p * z1)) := by ring
      _ = p ^ 2 * (x * (y1 + z1)) + p * ((p * y1) * (p * z1)) := by rw [hsum_z]
      _ = p * (x * y + x * z + y * z) := by rw [hy_z, hz_z]; ring
  exact_mod_cast hmain_z

/-! ## Family 8: Stage 14/15 Engine & Sieve Soundness Invariants -/

/-- Definition of positive-integer Erdős–Straus solvability in cleared-denominator form. -/
def ES (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    4 * x * y * z = n * (x * y + x * z + y * z)

theorem es_mul_reduction_nat (a b : ℕ) (_ha : 0 < a) (hb : 0 < b) (h : ES a) :
    ES (a * b) := by
  rcases h with ⟨x, y, z, hx, hy, hz, heq⟩
  refine ⟨b * x, b * y, b * z, Nat.mul_pos hb hx, Nat.mul_pos hb hy, Nat.mul_pos hb hz, ?_⟩
  have h1 : 4 * (b * x) * (b * y) * (b * z) = b ^ 3 * (4 * x * y * z) := by ring
  have h2 : a * b * ((b * x) * (b * y) + (b * x) * (b * z) + (b * y) * (b * z)) =
      b ^ 3 * (a * (x * y + x * z + y * z)) := by ring
  rw [h1, h2, heq]

theorem es_square_reduction_nat (k : ℕ) (hk : 0 < k) (h : ES k) :
    ES (k * k) :=
  es_mul_reduction_nat k k hk hk h

theorem word_or_shift_identity (q G invG r0 k m : ℕ)
    (hq : 0 < q) (hinv : (G * invG) % q = 1 % q) :
    (r0 + (k + m * q) * G) % q = (((((r0 % q) * invG) % q) + k) * G) % q := by
  have hshift : (((r0 % q) * invG) % q) * G % q = r0 % q := by
    calc ((((r0 % q) * invG) % q) * G) % q
        = (((r0 % q) * invG) * G) % q := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((r0 % q) * (G * invG)) % q := by ring_nf
      _ = ((r0 % q) * ((G * invG) % q)) % q := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((r0 % q) * (1 % q)) % q := by rw [hinv]
      _ = r0 % q := by rw [← Nat.mul_mod, mul_one]
  calc (r0 + (k + m * q) * G) % q
      = (r0 % q + ((k + m * q) * G) % q) % q := by rw [Nat.add_mod]
    _ = (r0 % q + (k * G + m * G * q) % q) % q := by ring_nf
    _ = (r0 % q + (k * G) % q) % q := by rw [Nat.add_mul_mod_self_right]
    _ = (((((r0 % q) * invG) % q) * G) % q + (k * G) % q) % q := by rw [hshift]
    _ = (((((r0 % q) * invG) % q) * G) + k * G) % q := by rw [← Nat.add_mod]
    _ = (((((r0 % q) * invG) % q) + k) * G) % q := by ring_nf

theorem sieve_partition_soundness {α : Type*} (A B : Set α) (kill : α → ℕ → Prop)
    (hsound : ∀ f n, (f ∈ A ∨ f ∈ B) → kill f n → ES n) :
    (∀ n, ((¬∃ f ∈ A, kill f n) ∧ (¬∃ f ∈ B, kill f n)) ↔ ¬∃ f ∈ A ∪ B, kill f n) ∧
    (∀ n, ¬ES n → (¬∃ f ∈ A, kill f n) ∧ (¬∃ f ∈ B, kill f n)) := by
  constructor
  · intro n
    constructor
    · rintro ⟨hA, hB⟩ ⟨f, hf, hkf⟩
      rcases hf with hfA | hfB
      · exact hA ⟨f, hfA, hkf⟩
      · exact hB ⟨f, hfB, hkf⟩
    · intro hU
      constructor
      · rintro ⟨f, hfA, hkf⟩
        exact hU ⟨f, Or.inl hfA, hkf⟩
      · rintro ⟨f, hfB, hkf⟩
        exact hU ⟨f, Or.inr hfB, hkf⟩
  · intro n hnes
    constructor
    · rintro ⟨f, hfA, hkf⟩
      exact hnes (hsound f n (Or.inl hfA) hkf)
    · rintro ⟨f, hfB, hkf⟩
      exact hnes (hsound f n (Or.inr hfB) hkf)

theorem barrett_mod_exact (B d x : ℕ) (hB : 0 < B) (hd : 0 < d) (hx : x < B) :
    let mu := B / d
    let q := (x * mu) / B
    q * d ≤ x ∧ x < (q + 2) * d ∧
      (if x - q * d < d then x - q * d else x - q * d - d) = x % d := by
  dsimp only
  set mu := B / d
  set q := (x * mu) / B
  have hmu_le : mu * d ≤ B := Nat.div_mul_le_self B d
  have hmu_gt : B < (mu + 1) * d := by
    have hd_eq : d * mu + B % d = B := Nat.div_add_mod B d
    have hmod : B % d < d := Nat.mod_lt B hd
    have hring : (mu + 1) * d = d * mu + d := by ring
    omega
  have hq_le : q * B ≤ x * mu := Nat.div_mul_le_self (x * mu) B
  have hq_gt : x * mu < (q + 1) * B := by
    have hq_eq : B * q + (x * mu) % B = x * mu := Nat.div_add_mod (x * mu) B
    have hmod : (x * mu) % B < B := Nat.mod_lt (x * mu) hB
    have hring : (q + 1) * B = B * q + B := by ring
    omega
  have h1 : q * d ≤ x := by
    have hmul : q * d * B ≤ x * B := by
      calc q * d * B = (q * B) * d := by ring
        _ ≤ (x * mu) * d := Nat.mul_le_mul_right d hq_le
        _ = x * (mu * d) := by ring
        _ ≤ x * B := Nat.mul_le_mul_left x hmu_le
    exact Nat.le_of_mul_le_mul_right hmul hB
  have h2 : x < (q + 2) * d := by
    by_cases hx0 : x = 0
    · subst hx0; positivity
    have hx_pos : 0 < x := Nat.pos_of_ne_zero hx0
    have hmul : x * B < (q + 2) * d * B := by
      calc x * B < x * ((mu + 1) * d) := Nat.mul_lt_mul_of_pos_left hmu_gt hx_pos
        _ = (x * mu) * d + x * d := by ring
        _ < ((q + 1) * B) * d + B * d := by
              have ha : (x * mu) * d < ((q + 1) * B) * d := Nat.mul_lt_mul_of_pos_right hq_gt hd
              have hb : x * d < B * d := Nat.mul_lt_mul_of_pos_right hx hd
              omega
        _ = (q + 2) * d * B := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  refine ⟨h1, h2, ?_⟩
  by_cases hlt : x - q * d < d
  · simp only [hlt, ite_true]
    have hcomm : d * q = q * d := Nat.mul_comm d q
    have hdiv : x = d * q + (x - q * d) := by omega
    have hmod_eq : x % d = x - q * d := by
      calc x % d = (d * q + (x - q * d)) % d := by rw [← hdiv]
        _ = (x - q * d) % d := Nat.mul_add_mod d q (x - q * d)
        _ = x - q * d := Nat.mod_eq_of_lt hlt
    exact hmod_eq.symm
  · simp only [hlt, ite_false]
    have h2' : (q + 2) * d = q * d + d + d := by ring
    have hlt2 : x - q * d - d < d := by omega
    have h1' : d * (q + 1) = q * d + d := by ring
    have hdiv : x = d * (q + 1) + (x - q * d - d) := by omega
    have hmod_eq : x % d = x - q * d - d := by
      calc x % d = (d * (q + 1) + (x - q * d - d)) % d := by rw [← hdiv]
        _ = (x - q * d - d) % d := Nat.mul_add_mod d (q + 1) (x - q * d - d)
        _ = x - q * d - d := Nat.mod_eq_of_lt hlt2
    exact hmod_eq.symm

/-! ## Family 9: The 2–3 QR Conspiracy & Pure-QR Semigroup Obstruction -/

theorem two_qr_conspiracy {q : ℕ} [Fact q.Prime] (hq3 : q % 4 = 3)
    (p : ℕ) (hp8 : p % 8 = 1) :
    (2 ∣ (p * q + 1) / 4 ↔ q % 8 = 7) ∧
    (2 ∣ (p + q) / 4 ↔ q % 8 = 7) ∧
    (q % 8 = 7 → legendreSym q 2 = 1) := by
  have hp_eq : p = 8 * (p / 8) + 1 := by omega
  have hq_eq : q = 8 * (q / 8) + q % 8 := (Nat.div_add_mod q 8).symm
  have hI : 2 ∣ (p * q + 1) / 4 ↔ q % 8 = 7 := by
    have hmul : p * q + 1 = 8 * ((p / 8) * q) + (q + 1) := by
      conv_lhs => rw [hp_eq]
      ring
    have hdiv : (p * q + 1) / 4 = 2 * ((p / 8) * q) + (q + 1) / 4 := by
      rw [hmul]; omega
    rw [hdiv]; omega
  have hII : 2 ∣ (p + q) / 4 ↔ q % 8 = 7 := by omega
  refine ⟨hI, hII, ?_⟩
  intro hq8
  have hq2 : q ≠ 2 := by omega
  rw [legendreSym.at_two hq2, ZMod.χ₈_nat_eq_if_mod_eight]
  simp [hq8, show q % 2 = 1 by omega]

theorem three_qr_conspiracy {q : ℕ} [Fact q.Prime] (hq3 : q % 4 = 3) (hq5 : 5 ≤ q)
    (p : ℕ) (hp24 : p % 24 = 1) :
    (3 ∣ (p * q + 1) / 4 ↔ q % 3 = 2) ∧
    (3 ∣ (p + q) / 4 ↔ q % 3 = 2) ∧
    (q % 3 = 2 → legendreSym q 3 = 1) := by
  have hp_eq : p = 24 * (p / 24) + 1 := by omega
  have hI : 3 ∣ (p * q + 1) / 4 ↔ q % 3 = 2 := by
    have hmul : p * q + 1 = 24 * ((p / 24) * q) + (q + 1) := by
      conv_lhs => rw [hp_eq]
      ring
    have hdiv : (p * q + 1) / 4 = 6 * ((p / 24) * q) + (q + 1) / 4 := by
      rw [hmul]; omega
    rw [hdiv]; omega
  have hII : 3 ∣ (p + q) / 4 ↔ q % 3 = 2 := by omega
  refine ⟨hI, hII, ?_⟩
  intro hqmod
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hrec : legendreSym q 3 = -legendreSym 3 q :=
    legendreSym.quadratic_reciprocity_three_mod_four (by norm_num) hq3
  have hq_cast : ((q : ℤ) : ZMod 3) = ((-1 : ℤ) : ZMod 3) := by
    have hq_div : q = 3 * (q / 3) + 2 := by omega
    have hz : (q : ℤ) = 3 * (q / 3 : ℕ) + 2 := by exact_mod_cast hq_div
    rw [hz]; push_cast
    rw [show (3 : ZMod 3) = 0 from rfl, zero_mul, zero_add]
    rfl
  have hleg3 : legendreSym 3 q = -1 := by
    have h1 : legendreSym 3 q = legendreSym 3 (-1) := by
      simpa [legendreSym] using congrArg (quadraticChar (ZMod 3)) hq_cast
    rw [h1, legendreSym.at_neg_one (by norm_num), ZMod.χ₄_nat_three_mod_four (by norm_num)]
  omega

private theorem qr_and_ne_zero_of_prime_factors {q : ℕ} [Fact q.Prime]
    (n : ℕ) (hn : 0 < n)
    (hfac : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ≠ q ∧ IsSquare (ℓ : ZMod q)) :
    (n : ZMod q) ≠ 0 ∧ IsSquare (n : ZMod q) := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨by simp, ⟨1, by simp⟩⟩
    · have hp_m : (Nat.minFac m).Prime := Nat.minFac_prime hm1
      have hdvd_m : Nat.minFac m ∣ m := Nat.minFac_dvd m
      have hpos_p : 0 < Nat.minFac m := hp_m.pos
      have hlt : m / Nat.minFac m < m := Nat.div_lt_self hn hp_m.one_lt
      have hpos_rest : 0 < m / Nat.minFac m :=
        Nat.div_pos (Nat.le_of_dvd hn hdvd_m) hpos_p
      have hmul : Nat.minFac m * (m / Nat.minFac m) = m := Nat.mul_div_cancel' hdvd_m
      have hp_info := hfac (Nat.minFac m) hp_m hdvd_m
      have hp_ne0 : ((Nat.minFac m : ℕ) : ZMod q) ≠ 0 := by
        intro hz
        have hqd : q ∣ Nat.minFac m := (ZMod.natCast_eq_zero_iff (Nat.minFac m) q).mp hz
        rcases (hp_m.eq_one_or_self_of_dvd q hqd) with hq1 | hqe
        · exact (Fact.out : q.Prime).ne_one hq1
        · exact hp_info.1 hqe.symm
      have hrest := ih (m / Nat.minFac m) hlt hpos_rest (fun ℓ hℓ hd =>
        hfac ℓ hℓ (dvd_trans hd ⟨Nat.minFac m, by rw [Nat.mul_comm, hmul]⟩))
      rw [← hmul, Nat.cast_mul]
      exact ⟨mul_ne_zero hp_ne0 hrest.1, hp_info.2.mul hrest.2⟩

theorem pure_qr_complete_obstruction {q : ℕ} [Fact q.Prime] (hq3 : q % 4 = 3)
    (M : ℕ) (_hM : 0 < M)
    (hpure : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ M → ℓ ≠ q ∧ IsSquare (ℓ : ZMod q)) :
    ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * b ∣ M ∧ q ∣ (a + b) := by
  rintro ⟨a, b, ha, hb, habM, hqab⟩
  have haM : a ∣ M := dvd_trans ⟨b, rfl⟩ habM
  have hbM : b ∣ M := dvd_trans ⟨a, Nat.mul_comm a b⟩ habM
  have hA := qr_and_ne_zero_of_prime_factors (q := q) a ha (fun ℓ hℓ hd => hpure ℓ hℓ (dvd_trans hd haM))
  have hB := qr_and_ne_zero_of_prime_factors (q := q) b hb (fun ℓ hℓ hd => hpure ℓ hℓ (dvd_trans hd hbM))
  have hqab_z : (q : ℤ) ∣ ((a : ℤ) + (b : ℤ)) := by exact_mod_cast hqab
  have ha0_z : ((a : ℤ) : ZMod q) ≠ 0 := by simpa using hA.1
  have hsq_a_z : IsSquare ((a : ℤ) : ZMod q) := by simpa using hA.2
  have hsq_b_z : IsSquare ((b : ℤ) : ZMod q) := by simpa using hB.2
  exact qr_subgroup_sum_obstruction hq3 (a : ℤ) (b : ℤ) ha0_z hsq_a_z hsq_b_z hqab_z

/-! ## Family 10: Complete Mordell-24 Prime Reduction & Remaining Salez (2014) Equations -/

theorem es_reduces_to_primes (N : ℕ)
    (hprimes : ∀ p : ℕ, p.Prime → p ≤ N → ES p) :
    ∀ n : ℕ, 2 ≤ n → n ≤ N → ES n := by
  intro n hn2 hnN
  have hne1 : n ≠ 1 := by omega
  have hp : (Nat.minFac n).Prime := Nat.minFac_prime hne1
  have hdvd : Nat.minFac n ∣ n := Nat.minFac_dvd n
  have hpos_n : 0 < n := by omega
  have hp_le : Nat.minFac n ≤ N := le_trans (Nat.le_of_dvd hpos_n hdvd) hnN
  have hq_pos : 0 < n / Nat.minFac n :=
    Nat.div_pos (Nat.le_of_dvd hpos_n hdvd) hp.pos
  have hmul : Nat.minFac n * (n / Nat.minFac n) = n := Nat.mul_div_cancel' hdvd
  rw [← hmul]
  exact es_mul_reduction_nat (Nat.minFac n) (n / Nat.minFac n) hp.pos hq_pos
    (hprimes (Nat.minFac n) hp hp_le)

theorem es_not_1mod24 (n : ℕ) (hn : 2 ≤ n) (hmod : n % 24 ≠ 1) : ES n := by
  by_cases h2 : n % 2 = 0
  · set k := n / 2
    have hk : 0 < k := by omega
    have hn_eq : n = 2 * k := by omega
    refine ⟨k, 2 * k, 2 * k, by positivity, by positivity, by positivity, ?_⟩
    rw [hn_eq]; ring
  · by_cases h4 : n % 4 = 3
    · set m := n / 4
      have hn_eq : n = 4 * m + 3 := by omega
      refine ⟨m + 1, 2 * (m + 1) * n, 2 * (m + 1) * n, by positivity, by positivity, by positivity, ?_⟩
      rw [hn_eq]; ring
    · by_cases h3 : n % 3 = 0
      · set k := n / 3
        have hk : 0 < k := by omega
        have hn_eq : n = 3 * k := by omega
        refine ⟨k, 6 * k, 6 * k, by positivity, by positivity, by positivity, ?_⟩
        rw [hn_eq]; ring
      · by_cases h32 : n % 3 = 2
        · set m := n / 3
          have hn_eq : n = 3 * m + 2 := by omega
          refine ⟨m + 1, n, (m + 1) * n, by positivity, by positivity, by positivity, ?_⟩
          rw [hn_eq]; ring
        · by_cases h8 : n % 8 = 5
          · set m := n / 8
            have hn_eq : n = 8 * m + 5 := by omega
            refine ⟨2 * (m + 1), (m + 1) * n, 2 * (m + 1) * n, by positivity, by positivity, by positivity, ?_⟩
            rw [hn_eq]; ring
          · omega

theorem erdos_straus_reduces_to_primes_1mod24 (N : ℕ)
    (hprimes : ∀ p : ℕ, p.Prime → p ≤ N → p % 24 = 1 → ES p) :
    ∀ n : ℕ, 2 ≤ n → n ≤ N → ES n := by
  refine es_reduces_to_primes N (fun p hp hpN => ?_)
  by_cases hmod : p % 24 = 1
  · exact hprimes p hp hpN hmod
  · exact es_not_1mod24 p hp.two_le hmod

theorem salez_eq1a_sound (p B C D : ℕ)
    (hp : 0 < p) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hdvd : (4 * B * C * D - 1) ∣ (p + 4 * B * B * D)) : ES p := by
  have hBCD : 1 ≤ B * C * D := Nat.mul_pos (Nat.mul_pos hB hC) hD
  have h4BCD : 4 ≤ 4 * B * C * D := by linarith
  set m : ℕ := 4 * B * C * D - 1
  have hm_pos : 0 < m := by omega
  have hm_add : m + 1 = 4 * B * C * D := by omega
  set E : ℕ := (p + 4 * B * B * D) / m
  have hE_mul : m * E = p + 4 * B * B * D := Nat.mul_div_cancel' hdvd
  have hE_pos : 0 < E := Nat.div_pos (Nat.le_of_dvd (by positivity) hdvd) hm_pos
  have hm_z : (m : ℤ) = 4 * B * C * D - 1 := by
    have : (m : ℤ) + 1 = 4 * B * C * D := by exact_mod_cast hm_add
    linarith
  have hE_z : (m : ℤ) * E = p + 4 * B * B * D := by exact_mod_cast hE_mul
  have hB_lt_CE : B < C * E := by
    have hdiff_z : (m : ℤ) * ((C : ℤ) * E - B) = C * p + B := by
      calc (m : ℤ) * ((C : ℤ) * E - B)
          = C * ((m : ℤ) * E) - (m : ℤ) * B := by ring
        _ = C * (p + 4 * B * B * D) - (4 * B * C * D - 1) * B := by rw [hE_z, hm_z]
        _ = C * p + B := by ring
    have hpos_rhs : (0 : ℤ) < C * p + B := by positivity
    have hpos_m : (0 : ℤ) < m := by positivity
    have hpos_sub : (0 : ℤ) < (C : ℤ) * E - B :=
      pos_of_mul_pos_right (by linarith : (0 : ℤ) < (m : ℤ) * ((C : ℤ) * E - B)) hpos_m.le
    have hlt_z : (B : ℤ) < (C : ℤ) * E := by linarith
    exact_mod_cast hlt_z
  set A : ℕ := C * E - B
  have hA_pos : 0 < A := by omega
  have hAB : A + B = C * E := by omega
  have hrel_z : (4 : ℤ) * A * B * C * D = A + B + p * C := by
    have hA_z : (A : ℤ) = C * E - B := by
      have : (A : ℤ) + B = C * E := by exact_mod_cast hAB
      linarith
    calc (4 : ℤ) * A * B * C * D
        = ((m : ℤ) + 1) * A := by rw [hm_z]; ring
      _ = (m : ℤ) * (C * E - B) + A := by rw [hA_z]; ring
      _ = C * ((m : ℤ) * E) - (m : ℤ) * B + A := by ring
      _ = C * (p + 4 * B * B * D) - (4 * B * C * D - 1) * B + A := by rw [hE_z, hm_z]
      _ = A + B + p * C := by ring
  refine ⟨p * B * C * D, p * A * C * D, A * B * D, by positivity, by positivity, by positivity, ?_⟩
  zify
  calc (4 : ℤ) * (p * B * C * D) * (p * A * C * D) * (A * B * D)
      = (p ^ 2 * A * B * C * D ^ 2) * (4 * A * B * C * D) := by ring
    _ = (p ^ 2 * A * B * C * D ^ 2) * (A + B + p * C) := by rw [hrel_z]
    _ = p * ((p * B * C * D) * (p * A * C * D) +
             (p * B * C * D) * (A * B * D) +
             (p * A * C * D) * (A * B * D)) := by ring

theorem salez_eq1b_sound (p A B E : ℕ)
    (hp : 0 < p) (hA : 0 < A) (hB : 0 < B) (hE : 0 < E)
    (h1 : (4 * A * B) ∣ (p + E)) (h2 : E ∣ (A + B)) : ES p := by
  set D : ℕ := (p + E) / (4 * A * B)
  set C : ℕ := (A + B) / E
  have hD_mul : (4 * A * B) * D = p + E := Nat.mul_div_cancel' h1
  have hC_mul : E * C = A + B := Nat.mul_div_cancel' h2
  have hD_pos : 0 < D := Nat.div_pos (Nat.le_of_dvd (by positivity) h1) (by positivity)
  have hC_pos : 0 < C := Nat.div_pos (Nat.le_of_dvd (by positivity) h2) hE
  have h1' : 4 * A * B * D = p + E := by linarith
  have h2' : A + B = C * E := by linarith
  refine ⟨D * A * B, p * D * C * A, p * D * C * B, by positivity, by positivity, by positivity, ?_⟩
  exact typeII_valid_nat p A B C D E h1' h2'

theorem salez_eq2a_sound (p A B E : ℕ)
    (hp : 0 < p) (hA : 0 < A) (hB : 0 < B) (hE : 0 < E)
    (h1 : (4 * A * B) ∣ (p * E + 1)) (h2 : E ∣ (A + B)) : ES p := by
  set D : ℕ := (p * E + 1) / (4 * A * B)
  set C : ℕ := (A + B) / E
  have hD_mul : (4 * A * B) * D = p * E + 1 := Nat.mul_div_cancel' h1
  have hC_mul : E * C = A + B := Nat.mul_div_cancel' h2
  have hD_pos : 0 < D := Nat.div_pos (Nat.le_of_dvd (by positivity) h1) (by positivity)
  have hC_pos : 0 < C := Nat.div_pos (Nat.le_of_dvd (by positivity) h2) hE
  have h1' : 4 * A * B * D = p * E + 1 := by linarith
  have h2' : A + B = C * E := by linarith
  refine ⟨D * C * A, D * C * B, p * A * B * D, by positivity, by positivity, by positivity, ?_⟩
  exact typeI_valid_nat p A B C D E h1' h2'

theorem q7_zero_additive_avoidance (p : ℕ) (_hp : 0 < p) (hp8 : p % 8 = 1)
    (ℓ : ℕ) (hℓp : ℓ.Prime) (hℓdvd : ℓ ∣ (p * 7 + 1) / 4)
    (hqnr : ¬ IsSquare (ℓ : ZMod 7)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * b ∣ (p * 7 + 1) / 4 ∧ 7 ∣ (a + b) := by
  have hp_eq : p = 8 * (p / 8) + 1 := by omega
  have hM7_eq : (p * 7 + 1) / 4 = 2 * (7 * (p / 8) + 1) := by
    have hmul : p * 7 + 1 = 4 * (2 * (7 * (p / 8) + 1)) := by
      conv_lhs => rw [hp_eq]
      ring
    rw [hmul]
    exact Nat.mul_div_right _ (by decide)
  have h2dvd : 2 ∣ (p * 7 + 1) / 4 := ⟨7 * (p / 8) + 1, hM7_eq⟩
  have h7ndvd : ¬ (7 ∣ (p * 7 + 1) / 4) := by
    rintro ⟨k, hk⟩
    omega
  have hℓ2 : ℓ ≠ 2 := by
    intro h
    subst h
    exact hqnr ⟨3, by decide⟩
  have hcop : Nat.Coprime 2 ℓ := by
    refine (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr ?_
    intro h2ℓd
    have := hℓp.eq_one_or_self_of_dvd 2 h2ℓd
    rcases this with h1 | h2
    · norm_num at h1
    · exact hℓ2 h2.symm
  have h2ℓ : 2 * ℓ ∣ (p * 7 + 1) / 4 := hcop.mul_dvd_of_dvd_of_dvd h2dvd hℓdvd
  have hℓ_pos : 0 < ℓ := hℓp.pos
  have hcast_mod : ∀ r : ℕ, ℓ % 7 = r → (ℓ : ZMod 7) = (r : ZMod 7) := by
    intro r hr
    have hdiv : ℓ = 7 * (ℓ / 7) + r := by omega
    rw [hdiv]; push_cast
    rw [show (7 : ZMod 7) = 0 from rfl, zero_mul, zero_add]
  have hmod_lt : ℓ % 7 < 7 := Nat.mod_lt ℓ (by decide)
  by_cases h0 : ℓ % 7 = 0
  · exfalso
    exact h7ndvd (dvd_trans (Nat.dvd_of_mod_eq_zero h0) hℓdvd)
  · by_cases h1 : ℓ % 7 = 1
    · exfalso; exact hqnr (by rw [hcast_mod 1 h1]; exact ⟨1, by decide⟩)
    · by_cases h2 : ℓ % 7 = 2
      · exfalso; exact hqnr (by rw [hcast_mod 2 h2]; exact ⟨3, by decide⟩)
      · by_cases h4 : ℓ % 7 = 4
        · exfalso; exact hqnr (by rw [hcast_mod 4 h4]; exact ⟨2, by decide⟩)
        · by_cases h6 : ℓ % 7 = 6
          · exact ⟨1, ℓ, by decide, hℓ_pos, by simpa using hℓdvd, by omega⟩
          · by_cases h5 : ℓ % 7 = 5
            · exact ⟨2, ℓ, by decide, hℓ_pos, h2ℓ, by omega⟩
            · have h3 : ℓ % 7 = 3 := by omega
              exact ⟨1, 2 * ℓ, by decide, by positivity, by simpa using h2ℓ, by omega⟩

/-! ## Family 11: Generalized `<2, 3>` Subgroup Coverage & `q ≡ 7 (mod 8)` Zero Additive Avoidance -/

theorem two_pow_qnr_coverage (q M k j ℓ : ℕ) (_hq : 0 < q)
    (h2k : 2 ^ k ∣ M) (hj : j ≤ k) (hℓp : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓdvd : ℓ ∣ M)
    (hhit : (ℓ : ZMod q) = -((2 : ZMod q) ^ j) ∨ (2 : ZMod q) ^ j * (ℓ : ZMod q) = -1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * b ∣ M ∧ q ∣ (a + b) := by
  have h2j_dvd : 2 ^ j ∣ M := dvd_trans (Nat.pow_dvd_pow 2 hj) h2k
  have hcop : Nat.Coprime (2 ^ j) ℓ := by
    refine Nat.Coprime.pow_left j ?_
    refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr ?_
    intro h2ℓ
    rcases hℓp.eq_one_or_self_of_dvd 2 h2ℓ with h1 | h2
    · norm_num at h1
    · exact hℓ2 h2.symm
  have hprod_dvd : 2 ^ j * ℓ ∣ M := hcop.mul_dvd_of_dvd_of_dvd h2j_dvd hℓdvd
  rcases hhit with h1 | h2
  · refine ⟨2 ^ j, ℓ, by positivity, hℓp.pos, hprod_dvd, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h1, add_neg_cancel]
  · refine ⟨1, 2 ^ j * ℓ, by decide, Nat.mul_pos (by positivity) hℓp.pos, by simpa using hprod_dvd, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h2, add_neg_cancel]

theorem two_three_subgroup_coverage (q M k m j r ℓ : ℕ) (_hq : 0 < q)
    (h2k : 2 ^ k ∣ M) (h3m : 3 ^ m ∣ M) (hj : j ≤ k) (hr : r ≤ m)
    (hℓp : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓ3 : ℓ ≠ 3) (hℓdvd : ℓ ∣ M)
    (hhit :
      (ℓ : ZMod q) = -((2 : ZMod q) ^ j * (3 : ZMod q) ^ r) ∨
      (2 : ZMod q) ^ j * (3 : ZMod q) ^ r * (ℓ : ZMod q) = -1 ∨
      (3 : ZMod q) ^ r * (ℓ : ZMod q) = -((2 : ZMod q) ^ j) ∨
      (2 : ZMod q) ^ j * (ℓ : ZMod q) = -((3 : ZMod q) ^ r)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * b ∣ M ∧ q ∣ (a + b) := by
  have h2j : 2 ^ j ∣ M := dvd_trans (Nat.pow_dvd_pow 2 hj) h2k
  have h3r : 3 ^ r ∣ M := dvd_trans (Nat.pow_dvd_pow 3 hr) h3m
  have hcop23 : Nat.Coprime (2 ^ j) (3 ^ r) :=
    (by decide : Nat.Coprime 2 3).pow j r
  have hcop2l : Nat.Coprime (2 ^ j) ℓ := by
    refine Nat.Coprime.pow_left j ?_
    refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr ?_
    intro h
    rcases hℓp.eq_one_or_self_of_dvd 2 h with h1 | h2
    · norm_num at h1
    · exact hℓ2 h2.symm
  have hcop3l : Nat.Coprime (3 ^ r) ℓ := by
    refine Nat.Coprime.pow_left r ?_
    refine (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr ?_
    intro h
    rcases hℓp.eq_one_or_self_of_dvd 3 h with h1 | h3
    · norm_num at h1
    · exact hℓ3 h3.symm
  have h23_dvd : 2 ^ j * 3 ^ r ∣ M := hcop23.mul_dvd_of_dvd_of_dvd h2j h3r
  have h23l_dvd : 2 ^ j * 3 ^ r * ℓ ∣ M :=
    (hcop2l.mul_left hcop3l).mul_dvd_of_dvd_of_dvd h23_dvd hℓdvd
  rcases hhit with h1 | h2 | h3 | h4
  · refine ⟨2 ^ j * 3 ^ r, ℓ, Nat.mul_pos (by positivity) (by positivity), hℓp.pos, h23l_dvd, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [h1, add_neg_cancel]
  · refine ⟨1, 2 ^ j * 3 ^ r * ℓ, by decide,
            Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hℓp.pos,
            by simpa using h23l_dvd, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [h2, add_neg_cancel]
  · refine ⟨2 ^ j, 3 ^ r * ℓ, by positivity, Nat.mul_pos (by positivity) hℓp.pos,
            by simpa [mul_assoc] using h23l_dvd, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [h3, add_neg_cancel]
  · refine ⟨3 ^ r, 2 ^ j * ℓ, by positivity, Nat.mul_pos (by positivity) hℓp.pos, ?_, ?_⟩
    · have : 3 ^ r * (2 ^ j * ℓ) = 2 ^ j * 3 ^ r * ℓ := by ring
      rw [this]; exact h23l_dvd
    · rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [h4, add_neg_cancel]

theorem two_gen_qr_zero_additive_avoidance (q M ℓ : ℕ)
    (hq : q.Prime) (hq8 : q % 8 = 7)
    (hgen : ∀ x : ZMod q, x ≠ 0 → IsSquare x → ∃ n : ℕ, n < (q - 1) / 2 ∧ (2 : ZMod q) ^ n = x)
    (h2t : 2 ^ ((q - 3) / 4) ∣ M) (hqndvd : ¬ (q ∣ M))
    (hℓp : ℓ.Prime) (hℓdvd : ℓ ∣ M) (hqnr : ¬ IsSquare (ℓ : ZMod q)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * b ∣ M ∧ q ∣ (a + b) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_ne2 : q ≠ 2 := by omega
  have h2_sq : IsSquare (2 : ZMod q) := by
    rw [ZMod.exists_sq_eq_two_iff hq_ne2]
    right; exact hq8
  have hℓ2 : ℓ ≠ 2 := by
    intro h; subst h; exact hqnr h2_sq
  have hℓ_ne0 : (ℓ : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ q).mp h0
    exact hqndvd (dvd_trans hd hℓdvd)
  have hneg1_nsq : ¬ IsSquare (-1 : ZMod q) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hnegℓ_ne0 : -(ℓ : ZMod q) ≠ 0 := neg_ne_zero.mpr hℓ_ne0
  have hnegℓ_sq : IsSquare (-(ℓ : ZMod q)) := by
    have hl_neg1 : legendreSym q (-1) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      simpa using hneg1_nsq
    have hl_ℓ : legendreSym q (ℓ : ℤ) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      simpa using hqnr
    have hl_prod : legendreSym q (-(ℓ : ℤ)) = 1 := by
      have : -(ℓ : ℤ) = (-1) * (ℓ : ℤ) := by ring
      rw [this, legendreSym.mul, hl_neg1, hl_ℓ]
      norm_num
    rw [legendreSym.eq_one_iff] at hl_prod
    · simpa using hl_prod
    · simpa using hnegℓ_ne0
  obtain ⟨n, hn_lt, hn_eq⟩ := hgen (-(ℓ : ZMod q)) hnegℓ_ne0 hnegℓ_sq
  have h2_ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hpow_half : (2 : ZMod q) ^ ((q - 1) / 2) = 1 := by
    rcases h2_sq with ⟨s, hs⟩
    have hs_ne0 : s ≠ 0 := by intro h; rw [h, mul_zero] at hs; exact h2_ne0 hs
    have hflt : s ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hs_ne0
    have heq2 : (2 : ZMod q) = s ^ 2 := by rw [sq, hs]
    rw [heq2, ← pow_mul]
    have hmul : 2 * ((q - 1) / 2) = q - 1 := by omega
    rw [hmul, hflt]
  have ht_eq : (q - 1) / 2 = 2 * ((q - 3) / 4) + 1 := by omega
  by_cases hle : n ≤ (q - 3) / 4
  · refine two_pow_qnr_coverage q M ((q - 3) / 4) n ℓ hq.pos h2t hle hℓp hℓ2 hℓdvd ?_
    left
    have : -(2 : ZMod q) ^ n = -(-(ℓ : ZMod q)) := congrArg Neg.neg hn_eq
    simpa using this.symm
  · set j : ℕ := (q - 1) / 2 - n
    have hj_le : j ≤ (q - 3) / 4 := by omega
    refine two_pow_qnr_coverage q M ((q - 3) / 4) j ℓ hq.pos h2t hj_le hℓp hℓ2 hℓdvd ?_
    right
    calc (2 : ZMod q) ^ j * (ℓ : ZMod q)
        = -((2 : ZMod q) ^ j * (-(ℓ : ZMod q))) := by ring
      _ = -((2 : ZMod q) ^ j * (2 : ZMod q) ^ n) := by rw [← hn_eq]
      _ = -((2 : ZMod q) ^ (j + n)) := by rw [← pow_add]
      _ = -((2 : ZMod q) ^ ((q - 1) / 2)) := by
            have : j + n = (q - 1) / 2 := by omega
            rw [this]
      _ = -1 := by rw [hpow_half]

theorem q23_2pow5_zero_additive_avoidance (M ℓ : ℕ)
    (h32 : 32 ∣ M) (h23ndvd : ¬ (23 ∣ M))
    (hℓp : ℓ.Prime) (hℓdvd : ℓ ∣ M) (hqnr : ¬ IsSquare (ℓ : ZMod 23)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * b ∣ M ∧ 23 ∣ (a + b) := by
  have hgen23 : ∀ x : ZMod 23, x ≠ 0 → IsSquare x → ∃ n : ℕ, n < (23 - 1) / 2 ∧ (2 : ZMod 23) ^ n = x := by
    rintro x hx ⟨y, hy⟩
    have hxv : (y.val * y.val) % 23 = 1 ∨ (y.val * y.val) % 23 = 2 ∨ (y.val * y.val) % 23 = 3 ∨
               (y.val * y.val) % 23 = 4 ∨ (y.val * y.val) % 23 = 6 ∨ (y.val * y.val) % 23 = 8 ∨
               (y.val * y.val) % 23 = 9 ∨ (y.val * y.val) % 23 = 12 ∨ (y.val * y.val) % 23 = 13 ∨
               (y.val * y.val) % 23 = 16 ∨ (y.val * y.val) % 23 = 18 := by
      have hlt : y.val < 23 := y.val_lt
      have hne : y.val ≠ 0 := by
        intro h0
        have hy0 : y = 0 := by exact (ZMod.val_eq_zero y).mp h0
        rw [hy0, mul_zero] at hy; exact hx hy
      set v := y.val
      interval_cases v <;> first | contradiction | decide
    have hx_cast : x = (((y.val * y.val) % 23 : ℕ) : ZMod 23) := by
      rw [hy]
      have h1 : y = ((y.val : ℕ) : ZMod 23) := (ZMod.natCast_zmod_val y).symm
      conv_lhs => rw [h1]
      rw [← Nat.cast_mul, ZMod.natCast_mod]
    rw [hx_cast]
    rcases hxv with h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
    · exact ⟨0, by omega, by decide⟩
    · exact ⟨1, by omega, by decide⟩
    · exact ⟨8, by omega, by decide⟩
    · exact ⟨2, by omega, by decide⟩
    · exact ⟨9, by omega, by decide⟩
    · exact ⟨3, by omega, by decide⟩
    · exact ⟨5, by omega, by decide⟩
    · exact ⟨10, by omega, by decide⟩
    · exact ⟨7, by omega, by decide⟩
    · exact ⟨4, by omega, by decide⟩
    · exact ⟨6, by omega, by decide⟩
  exact two_gen_qr_zero_additive_avoidance 23 M ℓ (by decide) (by decide) hgen23
    (by simpa using h32) h23ndvd hℓp hℓdvd hqnr

/-! ## Family 12: Dahan (2026) Fixed-Point-Free Involution & Dual Two-Parameter Criteria -/

/-- Type I Erdős–Straus solvability: `n ∤ x`, `n ∤ y`, and `n ∣ z`. -/
def ESTypeI (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ ¬ (n ∣ x) ∧ ¬ (n ∣ y) ∧ (n ∣ z) ∧
    4 * x * y * z = n * (x * y + x * z + y * z)

/-- Type II Erdős–Straus solvability: `n ∤ x`, `n ∣ y`, and `n ∣ z`. -/
def ESTypeII (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ ¬ (n ∣ x) ∧ (n ∣ y) ∧ (n ∣ z) ∧
    4 * x * y * z = n * (x * y + x * z + y * z)

/-- Every prime Erdős–Straus solution splits exhaustively into Type I or Type II. -/
theorem es_prime_iff_typeI_or_typeII (p : ℕ) (hp : p.Prime) :
    ES p ↔ ESTypeI p ∨ ESTypeII p := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, heq⟩
    have hsym : ∀ u v w : ℕ,
        u * v * w = x * y * z →
        u * v + u * w + v * w = x * y + x * z + y * z →
        4 * u * v * w = p * (u * v + u * w + v * w) := by
      intro u v w h1 h2
      calc 4 * u * v * w = 4 * (u * v * w) := by ring
        _ = 4 * (x * y * z) := by rw [h1]
        _ = 4 * x * y * z := by ring
        _ = p * (x * y + x * z + y * z) := heq
        _ = p * (u * v + u * w + v * w) := by rw [h2]
    have h_at_least_one : p ∣ x ∨ p ∣ y ∨ p ∣ z := by
      by_cases hp2 : p = 2
      · subst hp2
        by_contra hnone
        have hx1 : x % 2 = 1 := by
          have hnd : ¬ (2 ∣ x) := fun h => hnone (Or.inl h)
          have := mt Nat.dvd_of_mod_eq_zero hnd
          omega
        have hy1 : y % 2 = 1 := by
          have hnd : ¬ (2 ∣ y) := fun h => hnone (Or.inr (Or.inl h))
          have := mt Nat.dvd_of_mod_eq_zero hnd
          omega
        have hz1 : z % 2 = 1 := by
          have hnd : ¬ (2 ∣ z) := fun h => hnone (Or.inr (Or.inr h))
          have := mt Nat.dvd_of_mod_eq_zero hnd
          omega
        have hcancel : 2 * (2 * (x * y * z)) = 2 * (x * y + x * z + y * z) := by
          calc 2 * (2 * (x * y * z)) = 4 * x * y * z := by ring
            _ = 2 * (x * y + x * z + y * z) := heq
        have heq2 : 2 * (x * y * z) = x * y + x * z + y * z :=
          Nat.mul_left_cancel (by decide : 0 < 2) hcancel
        have hmod := congrArg (· % 2) heq2
        have hl : (2 * (x * y * z)) % 2 = 0 := Nat.mul_mod_right 2 (x * y * z)
        have hr : (x * y + x * z + y * z) % 2 = 1 := by
          simp [Nat.add_mod, Nat.mul_mod, hx1, hy1, hz1]
        omega
      · have hp_ndvd4 : ¬ (p ∣ 4) := by
          intro h4
          have h2 : p ∣ 2 := by
            rcases hp.dvd_mul.mp (by simpa using h4 : p ∣ 2 * 2) with h | h <;> exact h
          have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2
          have hge : 2 ≤ p := hp.two_le
          omega
        have hdvd_lhs : p ∣ 4 * x * y * z := ⟨x * y + x * z + y * z, heq⟩
        rcases hp.dvd_mul.mp hdvd_lhs with h4xy | hpz
        · rcases hp.dvd_mul.mp h4xy with h4x | hpy
          · rcases hp.dvd_mul.mp h4x with h4 | hpx
            · exact absurd h4 hp_ndvd4
            · exact Or.inl hpx
          · exact Or.inr (Or.inl hpy)
        · exact Or.inr (Or.inr hpz)
    have h_not_all : ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z) := by
      rintro ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩⟩
      have hx' : 0 < x' := Nat.pos_of_mul_pos_left hx
      have hy' : 0 < y' := Nat.pos_of_mul_pos_left hy
      have hz' : 0 < z' := Nat.pos_of_mul_pos_left hz
      have hcancel : (p * p * p) * (4 * (x' * y' * z')) =
          (p * p * p) * (x' * y' + x' * z' + y' * z') := by
        calc (p * p * p) * (4 * (x' * y' * z'))
            = 4 * (p * x') * (p * y') * (p * z') := by ring
          _ = p * ((p * x') * (p * y') + (p * x') * (p * z') + (p * y') * (p * z')) := heq
          _ = (p * p * p) * (x' * y' + x' * z' + y' * z') := by ring
      have heq' : 4 * (x' * y' * z') = x' * y' + x' * z' + y' * z' :=
        Nat.mul_left_cancel (Nat.mul_pos (Nat.mul_pos hp.pos hp.pos) hp.pos) hcancel
      have hxy : x' * y' ≤ x' * y' * z' := by
        calc x' * y' = x' * y' * 1 := by ring
          _ ≤ x' * y' * z' := Nat.mul_le_mul_left (x' * y') hz'
      have hxz : x' * z' ≤ x' * y' * z' := by
        calc x' * z' = x' * 1 * z' := by ring
          _ ≤ x' * y' * z' := Nat.mul_le_mul_right z' (Nat.mul_le_mul_left x' hy')
      have hyz : y' * z' ≤ x' * y' * z' := by
        calc y' * z' = 1 * (y' * z') := by ring
          _ ≤ x' * (y' * z') := Nat.mul_le_mul_right (y' * z') hx'
          _ = x' * y' * z' := by ring
      have hpos : 0 < x' * y' * z' := Nat.mul_pos (Nat.mul_pos hx' hy') hz'
      omega
    by_cases hpx : p ∣ x <;> by_cases hpy : p ∣ y <;> by_cases hpz : p ∣ z
    · exact False.elim (h_not_all ⟨hpx, hpy, hpz⟩)
    · exact Or.inr ⟨z, x, y, hz, hx, hy, hpz, hpx, hpy, hsym z x y (by ring) (by ring)⟩
    · exact Or.inr ⟨y, x, z, hy, hx, hz, hpy, hpx, hpz, hsym y x z (by ring) (by ring)⟩
    · exact Or.inl ⟨y, z, x, hy, hz, hx, hpy, hpz, hpx, hsym y z x (by ring) (by ring)⟩
    · exact Or.inr ⟨x, y, z, hx, hy, hz, hpx, hpy, hpz, heq⟩
    · exact Or.inl ⟨x, z, y, hx, hz, hy, hpx, hpz, hpy, hsym x z y (by ring) (by ring)⟩
    · exact Or.inl ⟨x, y, z, hx, hy, hz, hpx, hpy, hpz, heq⟩
    · rcases h_at_least_one with h | h | h <;> contradiction
  · rintro (⟨x, y, z, hx, hy, hz, _, _, _, heq⟩ | ⟨x, y, z, hx, hy, hz, _, _, _, heq⟩)
    · exact ⟨x, y, z, hx, hy, hz, heq⟩
    · exact ⟨x, y, z, hx, hy, hz, heq⟩

/-- Dahan's involution `x ↦ -x⁻¹` on `(ZMod (4 * m))ˣ`. -/
def dahanInvolution (m : ℕ) [NeZero m] (x : (ZMod (4 * m))ˣ) : (ZMod (4 * m))ˣ := -x⁻¹

theorem dahan_involution_involutive (m : ℕ) [NeZero m] :
    Function.Involutive (dahanInvolution m) := by
  intro x
  simp [dahanInvolution]

theorem dahan_involution_no_fixed_point (m : ℕ) [NeZero m] (x : (ZMod (4 * m))ˣ) :
    dahanInvolution m x ≠ x := by
  intro h
  have hxinv : -(x⁻¹ : (ZMod (4 * m))ˣ) = x := h
  have hmul : (x : ZMod (4 * m)) * (x : ZMod (4 * m)) = -1 := by
    have h1 : x * (-(x⁻¹)) = x * x := congrArg (fun u => x * u) hxinv
    have h2 : (x : ZMod (4 * m)) * (-(x⁻¹ : (ZMod (4 * m))ˣ) : ZMod (4 * m)) =
              (x : ZMod (4 * m)) * (x : ZMod (4 * m)) := by
      exact_mod_cast h1
    have h3 : (x : ZMod (4 * m)) * ((x⁻¹ : (ZMod (4 * m))ˣ) : ZMod (4 * m)) = 1 := by
      have h3u : ((x * x⁻¹ : (ZMod (4 * m))ˣ) : ZMod (4 * m)) = 1 := by
        rw [mul_inv_cancel]; rfl
      simp [h3u]
    calc (x : ZMod (4 * m)) * (x : ZMod (4 * m))
        = (x : ZMod (4 * m)) * (-((x⁻¹ : (ZMod (4 * m))ˣ) : ZMod (4 * m))) := by
            simpa using h2.symm
      _ = -((x : ZMod (4 * m)) * ((x⁻¹ : (ZMod (4 * m))ˣ) : ZMod (4 * m))) := by ring
      _ = -1 := by rw [h3]
  let f : ZMod (4 * m) →+* ZMod 4 := ZMod.castHom (dvd_mul_right 4 m) (ZMod 4)
  have hf : f (x : ZMod (4 * m)) * f (x : ZMod (4 * m)) = -1 := by
    simpa [map_mul, map_neg, map_one] using congrArg f hmul
  have hno : ∀ t : ZMod 4, t * t ≠ -1 := by decide
  exact hno (f (x : ZMod (4 * m))) hf

theorem dahan_involution_half_card (m : ℕ) [NeZero m]
    (S : Finset (ZMod (4 * m))ˣ)
    (hAvoid : ∀ a ∈ S, ∀ b ∈ S, a * b ≠ -1) :
    2 * S.card ≤ Nat.totient (4 * m) := by
  have : NeZero (4 * m) := ⟨mul_ne_zero (by decide) (NeZero.ne m)⟩
  have hdisj : Disjoint S (S.image (dahanInvolution m)) := by
    rw [Finset.disjoint_left]
    intro y hyS hyImg
    rcases Finset.mem_image.mp hyImg with ⟨a, haS, rfl⟩
    have hprod : a * dahanInvolution m a = -1 := by
      simp [dahanInvolution]
    exact hAvoid a haS (dahanInvolution m a) hyS hprod
  have hcard_img : (S.image (dahanInvolution m)).card = S.card :=
    Finset.card_image_of_injective S (dahan_involution_involutive m).injective
  have hcard_union : (S ∪ S.image (dahanInvolution m)).card = 2 * S.card := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_img]
    omega
  have hle : (S ∪ S.image (dahanInvolution m)).card ≤ Fintype.card (ZMod (4 * m))ˣ :=
    Finset.card_le_univ _
  rw [hcard_union, ZMod.card_units_eq_totient] at hle
  exact hle

theorem dahan_lemma42_prime_residues_le_half (m M : ℕ) [NeZero m] (_hM : 0 < M)
    (hNoDiv : ∀ s : ℕ, s ∣ M → (s : ZMod (4 * m)) ≠ -1)
    (S : Finset (ZMod (4 * m))ˣ)
    (hS : ∀ u ∈ S, ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ (p : ZMod (4 * m)) = (u : ZMod (4 * m))) :
    2 * S.card ≤ Nat.totient (4 * m) := by
  refine dahan_involution_half_card m S ?_
  intro a ha b hb hab
  obtain ⟨p, hp, hpM, hpa⟩ := hS a ha
  obtain ⟨q, hq, hqM, hqb⟩ := hS b hb
  by_cases hpq : p = q
  · subst hpq
    have hab_eq : a = b := by
      ext
      exact hpa.symm.trans hqb
    subst hab_eq
    have hfix : dahanInvolution m a = a := by
      calc dahanInvolution m a = -a⁻¹ := rfl
        _ = (a * a) * a⁻¹ := by rw [hab, neg_one_mul]
        _ = a := by simp
    exact dahan_involution_no_fixed_point m a hfix
  · have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have hpqM : p * q ∣ M := hcop.mul_dvd_of_dvd_of_dvd hpM hqM
    have hcast : ((p * q : ℕ) : ZMod (4 * m)) = -1 := by
      calc ((p * q : ℕ) : ZMod (4 * m))
          = (p : ZMod (4 * m)) * (q : ZMod (4 * m)) := by push_cast; rfl
        _ = (a : ZMod (4 * m)) * (b : ZMod (4 * m)) := by rw [hpa, hqb]
        _ = ((a * b : (ZMod (4 * m))ˣ) : ZMod (4 * m)) := by simp
        _ = -1 := by rw [hab]; simp
    exact hNoDiv (p * q) hpqM hcast

theorem dahan_lemma310_coprime_reduction (n u a s : ℕ) (hu : 0 < u) (ha : 0 < a)
    (hdvd : s ∣ a * n + u) (hcong : 4 * u * a ∣ s + 1) :
    let d := Nat.gcd u a
    let u' := u / d
    let a' := a / d
    0 < u' ∧ 0 < a' ∧ u' ≤ u ∧ a' ≤ a ∧ Nat.Coprime u' a' ∧
      s ∣ a' * n + u' ∧ 4 * u' * a' ∣ s + 1 := by
  dsimp only
  set d := Nat.gcd u a
  set u' := u / d
  set a' := a / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left a hu
  have hdu : u' * d = u := Nat.div_mul_cancel (Nat.gcd_dvd_left u a)
  have hda : a' * d = a := Nat.div_mul_cancel (Nat.gcd_dvd_right u a)
  have hu'_pos : 0 < u' := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u a)) hd_pos
  have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_right u a)) hd_pos
  have hcop_ua : Nat.Coprime u' a' := Nat.coprime_div_gcd_div_gcd hd_pos
  have h4_dvd : 4 * u' * a' ∣ 4 * u * a := ⟨d * d, by
    calc 4 * u * a = 4 * (u' * d) * (a' * d) := by rw [hdu, hda]
      _ = (4 * u' * a') * (d * d) := by ring⟩
  have hcong' : 4 * u' * a' ∣ s + 1 := dvd_trans h4_dvd hcong
  have hd_s1 : d ∣ s + 1 := dvd_trans ⟨4 * u' * a, by
    calc 4 * u * a = 4 * (u' * d) * a := by rw [hdu]
      _ = d * (4 * u' * a) := by ring⟩ hcong
  have hcop_sd : Nat.Coprime s d := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg_s : Nat.gcd s d ∣ s := Nat.gcd_dvd_left s d
    have hg_s1 : Nat.gcd s d ∣ s + 1 := dvd_trans (Nat.gcd_dvd_right s d) hd_s1
    have hg_1 : Nat.gcd s d ∣ 1 := (Nat.dvd_add_right hg_s).mp hg_s1
    exact Nat.dvd_one.mp hg_1
  have hdvd_mul : s ∣ d * (a' * n + u') := by
    have heq : a * n + u = d * (a' * n + u') := by
      calc a * n + u = (a' * d) * n + u' * d := by rw [hda, hdu]
        _ = d * (a' * n + u') := by ring
    rwa [← heq]
  have hdvd' : s ∣ a' * n + u' := hcop_sd.dvd_of_dvd_mul_left hdvd_mul
  exact ⟨hu'_pos, ha'_pos, Nat.div_le_self u d, Nat.div_le_self a d, hcop_ua, hdvd', hcong'⟩

theorem dahan_lemma312_sieve_disjoint (J p u a u' a' : ℕ)
    (hp : p.Prime) (hpJ : J * J < p)
    (hu : 0 < u) (huJ : u ≤ J) (ha : 0 < a) (haJ : a ≤ J) (hcop : Nat.Coprime u a)
    (hu' : 0 < u') (hu'J : u' ≤ J) (ha' : 0 < a') (ha'J : a' ≤ J) (hcop' : Nat.Coprime u' a')
    (hEq : (-(u : ZMod p)) * (a : ZMod p)⁻¹ = (-(u' : ZMod p)) * (a' : ZMod p)⁻¹) :
    u = u' ∧ a = a' := by
  have : Fact p.Prime := ⟨hp⟩
  have hJ_le : J ≤ J * J := by
    by_cases hJ0 : J = 0
    · omega
    · exact Nat.le_mul_of_pos_right J (Nat.pos_of_ne_zero hJ0)
  have ha_lt : a < p := lt_of_le_of_lt (le_trans haJ hJ_le) hpJ
  have ha'_lt : a' < p := lt_of_le_of_lt (le_trans ha'J hJ_le) hpJ
  have ha_ne0 : (a : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
    exact not_lt_of_ge (Nat.le_of_dvd ha hd) ha_lt
  have ha'_ne0 : (a' : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ a' := (ZMod.natCast_eq_zero_iff a' p).mp h0
    exact not_lt_of_ge (Nat.le_of_dvd ha' hd) ha'_lt
  have hcross_z : ((u * a' : ℕ) : ZMod p) = ((u' * a : ℕ) : ZMod p) := by
    have hmul := congrArg (fun x => -(x * ((a : ZMod p) * (a' : ZMod p)))) hEq
    have hl : -((-(u : ZMod p)) * (a : ZMod p)⁻¹ * ((a : ZMod p) * (a' : ZMod p))) =
              ((u * a' : ℕ) : ZMod p) := by
      push_cast
      calc -((-(u : ZMod p)) * (a : ZMod p)⁻¹ * ((a : ZMod p) * (a' : ZMod p)))
          = (u : ZMod p) * ((a : ZMod p)⁻¹ * (a : ZMod p)) * (a' : ZMod p) := by ring
        _ = (u : ZMod p) * 1 * (a' : ZMod p) := by rw [inv_mul_cancel₀ ha_ne0]
        _ = (u : ZMod p) * (a' : ZMod p) := by ring
    have hr : -((-(u' : ZMod p)) * (a' : ZMod p)⁻¹ * ((a : ZMod p) * (a' : ZMod p))) =
              ((u' * a : ℕ) : ZMod p) := by
      push_cast
      calc -((-(u' : ZMod p)) * (a' : ZMod p)⁻¹ * ((a : ZMod p) * (a' : ZMod p)))
          = (u' : ZMod p) * ((a' : ZMod p)⁻¹ * (a' : ZMod p)) * (a : ZMod p) := by ring
        _ = (u' : ZMod p) * 1 * (a : ZMod p) := by rw [inv_mul_cancel₀ ha'_ne0]
        _ = (u' : ZMod p) * (a : ZMod p) := by ring
    rw [hl, hr] at hmul
    exact hmul
  have hua'_lt : u * a' < p := lt_of_le_of_lt (Nat.mul_le_mul huJ ha'J) hpJ
  have hu'a_lt : u' * a < p := lt_of_le_of_lt (Nat.mul_le_mul hu'J haJ) hpJ
  have hcross : u * a' = u' * a := by
    have hv := congrArg ZMod.val hcross_z
    rwa [ZMod.val_natCast_of_lt hua'_lt, ZMod.val_natCast_of_lt hu'a_lt] at hv
  have hu_dvd : u ∣ u' := hcop.dvd_of_dvd_mul_right ⟨a', hcross.symm⟩
  have hu'_dvd : u' ∣ u := hcop'.dvd_of_dvd_mul_right ⟨a, hcross⟩
  have hu_eq : u = u' := Nat.dvd_antisymm hu_dvd hu'_dvd
  have ha_eq : a = a' := by
    subst hu_eq
    have : u * a' = u * a := hcross
    exact (Nat.mul_left_cancel hu this).symm
  exact ⟨hu_eq, ha_eq⟩

private theorem coprime_mul_add_of_coprime {b c : ℕ} (hbc : Nat.Coprime b c) :
    Nat.Coprime (b * c) (b + c) := by
  have hb : Nat.Coprime b (b + c) := by
    rw [Nat.add_comm]
    exact Nat.coprime_add_self_right.mpr hbc
  have hc : Nat.Coprime c (b + c) := Nat.coprime_add_self_right.mpr hbc.symm
  exact hb.mul_left hc

theorem dahan_thm39_typeII_iff (n : ℕ) (hn : n.Prime) :
    ESTypeII n ↔
      ∃ u a s : ℕ, 0 < u ∧ 0 < a ∧ 0 < s ∧ Nat.Coprime u a ∧
        s ∣ a * n + u ∧ 4 * u * a ∣ s + 1 := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hnx, hny, hnz, heq⟩
    rcases hny with ⟨y', rfl⟩
    rcases hnz with ⟨z', rfl⟩
    have hn_pos : 0 < n := hn.pos
    have hy'_pos : 0 < y' := Nat.pos_of_mul_pos_left hy
    have hz'_pos : 0 < z' := Nat.pos_of_mul_pos_left hz
    have heq1 : 4 * x * y' * z' = x * (y' + z') + n * y' * z' := by
      have h1 : n * n * (4 * x * y' * z') = n * n * (x * (y' + z') + n * y' * z') := by
        calc n * n * (4 * x * y' * z')
            = 4 * x * (n * y') * (n * z') := by ring
          _ = n * (x * (n * y') + x * (n * z') + (n * y') * (n * z')) := heq
          _ = n * n * (x * (y' + z') + n * y' * z') := by ring
      exact Nat.mul_left_cancel (Nat.mul_pos hn_pos hn_pos) h1
    set g := Nat.gcd y' z'
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left z' hy'_pos
    set b := y' / g
    set c := z' / g
    have hgb : b * g = y' := Nat.div_mul_cancel (Nat.gcd_dvd_left y' z')
    have hgc : c * g = z' := Nat.div_mul_cancel (Nat.gcd_dvd_right y' z')
    have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hy'_pos (Nat.gcd_dvd_left y' z')) hg_pos
    have hc_pos : 0 < c := Nat.div_pos (Nat.le_of_dvd hz'_pos (Nat.gcd_dvd_right y' z')) hg_pos
    have hbc_cop : Nat.Coprime b c := Nat.coprime_div_gcd_div_gcd hg_pos
    have heq2 : 4 * x * g * b * c = x * (b + c) + n * g * b * c := by
      have h2 : g * (4 * x * g * b * c) = g * (x * (b + c) + n * g * b * c) := by
        calc g * (4 * x * g * b * c)
            = 4 * x * (b * g) * (c * g) := by ring
          _ = 4 * x * y' * z' := by rw [hgb, hgc]
          _ = x * (y' + z') + n * y' * z' := heq1
          _ = x * (b * g + c * g) + n * (b * g) * (c * g) := by rw [hgb, hgc]
          _ = g * (x * (b + c) + n * g * b * c) := by ring
      exact Nat.mul_left_cancel hg_pos h2
    have hbc_dvd_xsum : b * c ∣ x * (b + c) := by
      have h1 : b * c ∣ x * (b + c) + n * g * b * c := ⟨4 * x * g, by
        calc x * (b + c) + n * g * b * c = 4 * x * g * b * c := heq2.symm
          _ = b * c * (4 * x * g) := by ring⟩
      have h2 : b * c ∣ n * g * b * c := ⟨n * g, by ring⟩
      exact (Nat.dvd_add_left h2).mp h1
    have hbc_dvd_x : b * c ∣ x := (coprime_mul_add_of_coprime hbc_cop).dvd_of_dvd_mul_right hbc_dvd_xsum
    rcases hbc_dvd_x with ⟨d, hd_eq⟩
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp at hd_eq; omega
      · exact hpos
    have heq3 : 4 * d * b * c * g = d * (b + c) + n * g := by
      have h3 : (b * c) * (4 * d * b * c * g) = (b * c) * (d * (b + c) + n * g) := by
        calc (b * c) * (4 * d * b * c * g)
            = 4 * (b * c * d) * g * b * c := by ring
          _ = 4 * x * g * b * c := by rw [← hd_eq]
          _ = x * (b + c) + n * g * b * c := heq2
          _ = (b * c * d) * (b + c) + n * g * b * c := by rw [hd_eq]
          _ = (b * c) * (d * (b + c) + n * g) := by ring
      exact Nat.mul_left_cancel (Nat.mul_pos hb_pos hc_pos) h3
    set k := Nat.gcd g d
    have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left d hg_pos
    set g0 := g / k
    set d0 := d / k
    have hkg : g0 * k = g := Nat.div_mul_cancel (Nat.gcd_dvd_left g d)
    have hkd : d0 * k = d := Nat.div_mul_cancel (Nat.gcd_dvd_right g d)
    have hd0g0_cop : Nat.Coprime d0 g0 := (Nat.coprime_div_gcd_div_gcd hk_pos).symm
    have hd0_dvd_ng0 : d0 ∣ n * g0 := by
      have heq4 : d0 * (4 * b * c * g - (b + c)) = n * g0 := by
        have h4 : k * (d0 * (4 * b * c * g)) = k * (d0 * (b + c) + n * g0) := by
          calc k * (d0 * (4 * b * c * g))
              = 4 * (d0 * k) * b * c * g := by ring
            _ = 4 * d * b * c * g := by rw [hkd]
            _ = d * (b + c) + n * g := heq3
            _ = (d0 * k) * (b + c) + n * (g0 * k) := by rw [hkd, hkg]
            _ = k * (d0 * (b + c) + n * g0) := by ring
        have h5 : d0 * (4 * b * c * g) = d0 * (b + c) + n * g0 :=
          Nat.mul_left_cancel hk_pos h4
        have hle : b + c ≤ 4 * b * c * g := by
          have hbc_ge1 : 1 ≤ b * c := Nat.mul_pos hb_pos hc_pos
          have h1 : b + c ≤ 2 * (b * c) := by
            have : (b - 1) * (c - 1) ≥ 0 := Nat.zero_le _
            have hbc : b + c ≤ b * c + 1 := by
              have hz : (0 : ℤ) ≤ ((b : ℤ) - 1) * ((c : ℤ) - 1) :=
                mul_nonneg (by omega) (by omega)
              have : (b : ℤ) + c ≤ b * c + 1 := by linarith
              exact_mod_cast this
            omega
          have h2 : 2 * (b * c) ≤ 4 * (b * c) * g := by
            calc 2 * (b * c) ≤ 4 * (b * c) := by omega
              _ = 4 * (b * c) * 1 := by ring
              _ ≤ 4 * (b * c) * g := Nat.mul_le_mul_left _ hg_pos
          linarith
        zify [hle] at h5 ⊢
        linarith
      exact ⟨4 * b * c * g - (b + c), by linarith⟩
    have hd0_dvd_n : d0 ∣ n := hd0g0_cop.dvd_of_dvd_mul_right hd0_dvd_ng0
    have hd0_eq1 : d0 = 1 := by
      rcases hn.eq_one_or_self_of_dvd d0 hd0_dvd_n with h1 | hself
      · exact h1
      · exfalso
        have hd0_dvd_x : d0 ∣ x := dvd_trans ⟨k, hkd.symm⟩ ⟨b * c, by rw [hd_eq]; ring⟩
        rw [hself] at hd0_dvd_x
        exact hnx hd0_dvd_x
    have hd_dvd_g : d ∣ g := by
      have : k = d := by rw [← hkd, hd0_eq1, one_mul]
      rw [← this]
      exact Nat.gcd_dvd_left g d
    rcases hd_dvd_g with ⟨t, ht_eq⟩
    have ht_pos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · simp at ht_eq; omega
      · exact hpos
    have heq5 : 4 * d * b * c * t = b + c + n * t := by
      have h5 : d * (4 * d * b * c * t) = d * (b + c + n * t) := by
        calc d * (4 * d * b * c * t)
            = 4 * d * b * c * (d * t) := by ring
          _ = 4 * d * b * c * g := by rw [← ht_eq]
          _ = d * (b + c) + n * g := heq3
          _ = d * (b + c) + n * (d * t) := by rw [ht_eq]
          _ = d * (b + c + n * t) := by ring
      exact Nat.mul_left_cancel hd_pos h5
    set s := 4 * d * b * t - 1
    have h4dbt_pos : 1 ≤ 4 * d * b * t :=
      le_trans (by decide : 1 ≤ 4) (by
        have h1 : 1 ≤ d * b * t := Nat.mul_pos (Nat.mul_pos hd_pos hb_pos) ht_pos
        calc 4 = 4 * 1 := by ring
          _ ≤ 4 * (d * b * t) := Nat.mul_le_mul_left 4 h1
          _ = 4 * d * b * t := by ring)
    have hs_pos : 0 < s := by
      have h1 : 4 * 1 ≤ 4 * (d * b * t) :=
        Nat.mul_le_mul_left 4 (Nat.mul_pos (Nat.mul_pos hd_pos hb_pos) ht_pos)
      have h2 : 4 * (d * b * t) = 4 * d * b * t := by ring
      omega
    have hs_dvd : s ∣ t * n + b := by
      refine ⟨c, ?_⟩
      have hsz : (s : ℤ) = 4 * d * b * t - 1 := by
        dsimp only [s]; rw [Nat.cast_sub h4dbt_pos]; push_cast; rfl
      have h5z : (4 : ℤ) * d * b * c * t = b + c + n * t := by exact_mod_cast heq5
      have hz : ((t * n + b : ℕ) : ℤ) = ((s * c : ℕ) : ℤ) := by
        push_cast; rw [hsz]; linarith
      exact_mod_cast hz
    have hs_cong : 4 * b * t ∣ s + 1 := by
      refine ⟨d, ?_⟩
      have : s + 1 = 4 * d * b * t := by omega
      rw [this]; ring
    have hred := dahan_lemma310_coprime_reduction n b t s hb_pos ht_pos hs_dvd hs_cong
    exact ⟨b / Nat.gcd b t, t / Nat.gcd b t, s,
           hred.1, hred.2.1, hs_pos, hred.2.2.2.2.1, hred.2.2.2.2.2.1, hred.2.2.2.2.2.2⟩
  · rintro ⟨u, a, s, hu, ha, hs, _hcop, hdvd, hcong⟩
    rcases hdvd with ⟨v, hv_eq⟩
    rcases hcong with ⟨α, hα_eq⟩
    have hn2 : 2 ≤ n := hn.two_le
    have hv_pos : 0 < v := by
      rcases Nat.eq_zero_or_pos v with rfl | hpos
      · simp at hv_eq; omega
      · exact hpos
    have hα_pos : 0 < α := by
      rcases Nat.eq_zero_or_pos α with rfl | hpos
      · simp at hα_eq
      · exact hpos
    have hmain : 4 * u * a * α * v = a * n + u + v := by
      have h1z : (a : ℤ) * n + u = s * v := by exact_mod_cast hv_eq
      have h2z : (s : ℤ) + 1 = 4 * u * a * α := by exact_mod_cast hα_eq
      zify
      calc (4 : ℤ) * u * a * α * v = ((s : ℤ) + 1) * v := by rw [h2z]
        _ = s * v + v := by ring
        _ = (a * n + u) + v := by rw [← h1z]
    have hs_le : s ≤ a * n + u := by
      rw [hv_eq]
      exact Nat.le_mul_of_pos_right s hv_pos
    have h4ua_le : 4 * u * a ≤ s + 1 := by
      rw [hα_eq]
      exact Nat.le_mul_of_pos_right (4 * u * a) hα_pos
    have hu_lt_n : u < n := by
      by_contra hge
      push Not at hge
      have h1 : a * n + u ≤ a * (n + u) := by
        calc a * n + u = a * n + 1 * u := by ring
          _ ≤ a * n + a * u := Nat.add_le_add_left (Nat.mul_le_mul_right u ha) _
          _ = a * (n + u) := by ring
      have h2 : a * (n + u) ≤ a * (2 * u) := Nat.mul_le_mul_left a (by omega)
      have h3 : 4 * u * a ≤ 2 * u * a + 1 := by
        have h2ua : a * (2 * u) = 2 * u * a := by ring
        omega
      have h4 : 2 * u * a ≤ 1 := by
        have h4eq : 4 * u * a = 2 * u * a + 2 * u * a := by ring
        omega
      have h5 : 2 ≤ 2 * u * a := by
        have h1ua : 1 ≤ u * a := Nat.mul_pos hu ha
        calc 2 = 2 * 1 := by ring
          _ ≤ 2 * (u * a) := Nat.mul_le_mul_left 2 h1ua
          _ = 2 * u * a := by ring
      omega
    have hnu : ¬ (n ∣ u) := fun hdu => not_lt_of_ge (Nat.le_of_dvd hu hdu) hu_lt_n
    have hnα : ¬ (n ∣ α) := by
      intro hdα
      have hα_ge : n ≤ α := Nat.le_of_dvd hα_pos hdα
      have h1 : 4 * u * a * n ≤ s + 1 := by
        rw [hα_eq]
        exact Nat.mul_le_mul_left (4 * u * a) hα_ge
      have h2 : 4 * a * n ≤ 4 * u * a * n := by
        calc 4 * a * n = 4 * 1 * a * n := by ring
          _ ≤ 4 * u * a * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right a (Nat.mul_le_mul_left 4 hu))
      have h3 : s + 1 ≤ a * n + n := by omega
      have h4 : a * n + n ≤ 2 * a * n := by
        calc a * n + n = a * n + 1 * n := by ring
          _ ≤ a * n + a * n := Nat.add_le_add_left (Nat.mul_le_mul_right n ha) _
          _ = 2 * a * n := by ring
      have h5 : 4 * a * n ≤ 2 * a * n := by omega
      have h6 : 0 < a * n := Nat.mul_pos ha hn.pos
      have h7 : 2 * (a * n) < 4 * (a * n) := by omega
      have h8 : 2 * a * n = 2 * (a * n) := by ring
      have h9 : 4 * a * n = 4 * (a * n) := by ring
      omega
    have hnv : ¬ (n ∣ v) := by
      intro hdv
      rcases hdv with ⟨v', rfl⟩
      have hv'_pos : 0 < v' := Nat.pos_of_mul_pos_left hv_pos
      have hu_dvd_n : n ∣ u := by
        have hle_av : a + v' ≤ 4 * u * a * α * v' := by
          have h_a : a ≤ 2 * u * a * α * v' := by
            have h1 : 1 ≤ u * α * v' := Nat.mul_pos (Nat.mul_pos hu hα_pos) hv'_pos
            have h2 : 1 ≤ 2 * (u * α * v') := by omega
            calc a = a * 1 := by ring
              _ ≤ a * (2 * (u * α * v')) := Nat.mul_le_mul_left a h2
              _ = 2 * u * a * α * v' := by ring
          have h_v : v' ≤ 2 * u * a * α * v' := by
            have h1 : 1 ≤ u * a * α := Nat.mul_pos (Nat.mul_pos hu ha) hα_pos
            have h2 : 1 ≤ 2 * (u * a * α) := by omega
            calc v' = 1 * v' := by ring
              _ ≤ (2 * (u * a * α)) * v' := Nat.mul_le_mul_right v' h2
              _ = 2 * u * a * α * v' := by ring
          have hsum4 : 2 * u * a * α * v' + 2 * u * a * α * v' = 4 * u * a * α * v' := by ring
          omega
        have h : u = n * (4 * u * a * α * v' - a - v') := by
          have hsub : a + v' ≤ 4 * u * a * α * v' := hle_av
          have hsub1 : a ≤ 4 * u * a * α * v' := le_trans (Nat.le_add_right a v') hsub
          have hsub2 : v' ≤ 4 * u * a * α * v' - a := by omega
          zify [hsub1, hsub2]
          have hm : (4 : ℤ) * u * a * α * (n * v') = a * n + u + n * v' := by exact_mod_cast hmain
          linarith
        exact ⟨4 * u * a * α * v' - a - v', h⟩
      exact hnu hu_dvd_n
    refine ⟨u * α * v, n * (a * α * v), n * (u * a * α),
            by positivity, by positivity, by positivity, ?_, ⟨a * α * v, rfl⟩, ⟨u * a * α, rfl⟩, ?_⟩
    · intro hnx
      rcases hn.dvd_mul.mp hnx with hnuα | hnv'
      · rcases hn.dvd_mul.mp hnuα with hnu' | hnα'
        · exact hnu hnu'
        · exact hnα hnα'
      · exact hnv hnv'
    · zify
      have hm : (4 : ℤ) * u * a * α * v = a * n + u + v := by exact_mod_cast hmain
      calc (4 : ℤ) * (u * α * v) * (n * (a * α * v)) * (n * (u * a * α))
          = (u * a * α ^ 2 * v * n ^ 2) * (4 * u * a * α * v) := by ring
        _ = (u * a * α ^ 2 * v * n ^ 2) * (a * n + u + v) := by rw [hm]
        _ = n * ((u * α * v) * (n * (a * α * v)) +
                 (u * α * v) * (n * (u * a * α)) +
                 (n * (a * α * v)) * (n * (u * a * α))) := by ring

theorem dahan_thm314_typeI_iff (n : ℕ) (hn : n.Prime) :
    ESTypeI n ↔
      ∃ u a s : ℕ, 0 < u ∧ 0 < a ∧ 0 < s ∧ u < n ∧ Nat.Coprime u a ∧
        s ∣ a * n + u ∧ 4 * u * a ∣ s + n := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hnx, hny, hnz, heq⟩
    rcases hnz with ⟨z', rfl⟩
    have hn_pos : 0 < n := hn.pos
    have hz'_pos : 0 < z' := Nat.pos_of_mul_pos_left hz
    have heq1 : 4 * x * y * z' = x * y + n * z' * (x + y) := by
      have h1 : n * (4 * x * y * z') = n * (x * y + n * z' * (x + y)) := by
        calc n * (4 * x * y * z')
            = 4 * x * y * (n * z') := by ring
          _ = n * (x * y + x * (n * z') + y * (n * z')) := heq
          _ = n * (x * y + n * z' * (x + y)) := by ring
      exact Nat.mul_left_cancel hn_pos h1
    set g := Nat.gcd x y
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left y hx
    set b := x / g
    set c := y / g
    have hgb : b * g = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
    have hgc : c * g = y := Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
    have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left x y)) hg_pos
    have hc_pos : 0 < c := Nat.div_pos (Nat.le_of_dvd hy (Nat.gcd_dvd_right x y)) hg_pos
    have hbc_cop : Nat.Coprime b c := Nat.coprime_div_gcd_div_gcd hg_pos
    have heq2 : 4 * g * b * c * z' = g * b * c + n * z' * (b + c) := by
      have h2 : g * (4 * g * b * c * z') = g * (g * b * c + n * z' * (b + c)) := by
        calc g * (4 * g * b * c * z')
            = 4 * (b * g) * (c * g) * z' := by ring
          _ = 4 * x * y * z' := by rw [hgb, hgc]
          _ = x * y + n * z' * (x + y) := heq1
          _ = (b * g) * (c * g) + n * z' * (b * g + c * g) := by rw [hgb, hgc]
          _ = g * (g * b * c + n * z' * (b + c)) := by ring
      exact Nat.mul_left_cancel hg_pos h2
    have hnb : ¬ (n ∣ b) := fun h => hnx (dvd_trans h ⟨g, by rw [← hgb]⟩)
    have hnc : ¬ (n ∣ c) := fun h => hny (dvd_trans h ⟨g, by rw [← hgc]⟩)
    have hbc_cop_n : Nat.Coprime (b * c) n :=
      ((hn.coprime_iff_not_dvd.mpr hnb).symm).mul_left ((hn.coprime_iff_not_dvd.mpr hnc).symm)
    have hbc_dvd_nz' : b * c ∣ z' * (n * (b + c)) := by
      refine ⟨4 * g * z' - g, ?_⟩
      have hle : g ≤ 4 * g * z' := by
        calc g = g * 1 := by ring
          _ ≤ g * (4 * z') := Nat.mul_le_mul_left g (by omega)
          _ = 4 * g * z' := by ring
      zify [hle]
      have h2z : (4 : ℤ) * g * b * c * z' = g * b * c + n * z' * (b + c) := by exact_mod_cast heq2
      linarith
    have hbc_dvd_z' : b * c ∣ z' :=
      (hbc_cop_n.mul_right (coprime_mul_add_of_coprime hbc_cop)).dvd_of_dvd_mul_right hbc_dvd_nz'
    rcases hbc_dvd_z' with ⟨d, hd_eq⟩
    have hd_pos : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp at hd_eq; omega
      · exact hpos
    have heq3 : 4 * d * b * c * g = g + n * d * (b + c) := by
      have h3 : (b * c) * (4 * d * b * c * g) = (b * c) * (g + n * d * (b + c)) := by
        calc (b * c) * (4 * d * b * c * g)
            = 4 * g * b * c * (b * c * d) := by ring
          _ = 4 * g * b * c * z' := by rw [← hd_eq]
          _ = g * b * c + n * z' * (b + c) := heq2
          _ = g * b * c + n * (b * c * d) * (b + c) := by rw [hd_eq]
          _ = (b * c) * (g + n * d * (b + c)) := by ring
      exact Nat.mul_left_cancel (Nat.mul_pos hb_pos hc_pos) h3
    have hd_dvd_g : d ∣ g := by
      refine ⟨4 * b * c * g - n * (b + c), ?_⟩
      have hle : n * (b + c) ≤ 4 * b * c * g := by
        have hmul_le : d * (n * (b + c)) ≤ d * (4 * b * c * g) := by
          have : d * (4 * b * c * g) = g + d * (n * (b + c)) := by
            calc d * (4 * b * c * g) = 4 * d * b * c * g := by ring
              _ = g + n * d * (b + c) := heq3
              _ = g + d * (n * (b + c)) := by ring
          omega
        exact Nat.le_of_mul_le_mul_left hmul_le hd_pos
      zify [hle]
      have h3z : (4 : ℤ) * d * b * c * g = g + n * d * (b + c) := by exact_mod_cast heq3
      linarith
    rcases hd_dvd_g with ⟨t, ht_eq⟩
    have ht_pos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · simp at ht_eq; omega
      · exact hpos
    have heq4 : 4 * d * b * c * t = t + n * (b + c) := by
      have h4 : d * (4 * d * b * c * t) = d * (t + n * (b + c)) := by
        calc d * (4 * d * b * c * t)
            = 4 * d * b * c * (d * t) := by ring
          _ = 4 * d * b * c * g := by rw [← ht_eq]
          _ = g + n * d * (b + c) := heq3
          _ = d * t + n * d * (b + c) := by rw [ht_eq]
          _ = d * (t + n * (b + c)) := by ring
      exact Nat.mul_left_cancel hd_pos h4
    have ht_lt_n : t < n := by
      by_contra hge
      push Not at hge
      have h1 : n * (b + c) ≤ t * (b + c) := Nat.mul_le_mul_right (b + c) hge
      have h2 : b + c ≤ 2 * b * c := by
        have hz : (0 : ℤ) ≤ ((b : ℤ) - 1) * ((c : ℤ) - 1) :=
          mul_nonneg (by omega) (by omega)
        have : (b : ℤ) + c ≤ b * c + 1 := by linarith
        have hbc1 : 1 ≤ b * c := Nat.mul_pos hb_pos hc_pos
        exact_mod_cast (show (b : ℤ) + c ≤ 2 * b * c by linarith)
      have h3 : t * (b + c) ≤ t * (2 * b * c) := Nat.mul_le_mul_left t h2
      have h4a : 4 * b * c * t ≤ 4 * d * b * c * t := by
        calc 4 * b * c * t = 4 * 1 * b * c * t := by ring
          _ ≤ 4 * d * b * c * t :=
            Nat.mul_le_mul_right t (Nat.mul_le_mul_right c (Nat.mul_le_mul_right b (Nat.mul_le_mul_left 4 hd_pos)))
      have h4b : 1 < 2 * b * c := by
        have hbc1 : 1 ≤ b * c := Nat.mul_pos hb_pos hc_pos
        calc 1 < 2 * 1 := by decide
          _ ≤ 2 * (b * c) := Nat.mul_le_mul_left 2 hbc1
          _ = 2 * b * c := by ring
      have h4c : t < 2 * b * c * t := by
        calc t = 1 * t := by ring
          _ < (2 * b * c) * t := Nat.mul_lt_mul_of_pos_right h4b ht_pos
      have h4d : t + t * (2 * b * c) < 4 * b * c * t := by
        have : 2 * b * c * t + 2 * b * c * t = 4 * b * c * t := by ring
        have : t * (2 * b * c) = 2 * b * c * t := by ring
        omega
      omega
    have h4dbt_gt : n < 4 * d * b * t := by
      have hlt : c * n < c * (4 * d * b * t) := by
        have : c * (4 * d * b * t) = t + n * b + c * n := by
          calc c * (4 * d * b * t) = 4 * d * b * c * t := by ring
            _ = t + n * (b + c) := heq4
            _ = t + n * b + c * n := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left hlt
    set s := 4 * d * b * t - n
    have hs_pos : 0 < s := by omega
    have hs_dvd : s ∣ b * n + t := by
      refine ⟨c, ?_⟩
      have hsz : (s : ℤ) = 4 * d * b * t - n := by
        dsimp only [s]; rw [Nat.cast_sub (Nat.le_of_lt h4dbt_gt)]; push_cast; rfl
      have h4z : (4 : ℤ) * d * b * c * t = t + n * (b + c) := by exact_mod_cast heq4
      have hz : ((b * n + t : ℕ) : ℤ) = ((s * c : ℕ) : ℤ) := by
        push_cast; rw [hsz]; linarith
      exact_mod_cast hz
    have hs_cong : 4 * t * b ∣ s + n := by
      refine ⟨d, ?_⟩
      have : s + n = 4 * d * b * t := by omega
      rw [this]; ring
    set r := Nat.gcd t b
    set u' := t / r
    set a' := b / r
    have hr_pos : 0 < r := Nat.gcd_pos_of_pos_left b ht_pos
    have hrt : u' * r = t := Nat.div_mul_cancel (Nat.gcd_dvd_left t b)
    have hrb : a' * r = b := Nat.div_mul_cancel (Nat.gcd_dvd_right t b)
    have hu'_pos : 0 < u' := Nat.div_pos (Nat.le_of_dvd ht_pos (Nat.gcd_dvd_left t b)) hr_pos
    have ha'_pos : 0 < a' := Nat.div_pos (Nat.le_of_dvd hb_pos (Nat.gcd_dvd_right t b)) hr_pos
    have hu'_lt_n : u' < n := lt_of_le_of_lt (Nat.div_le_self t r) ht_lt_n
    have hcop_u'a' : Nat.Coprime u' a' := Nat.coprime_div_gcd_div_gcd hr_pos
    have hr_dvd_sn : r ∣ s + n := dvd_trans ⟨4 * u' * b, by
      calc 4 * t * b = 4 * (u' * r) * b := by rw [hrt]
        _ = r * (4 * u' * b) := by ring⟩ hs_cong
    have hcop_rn : Nat.Coprime r n := by
      have hr_lt : r < n := lt_of_le_of_lt (Nat.le_of_dvd ht_pos (Nat.gcd_dvd_left t b)) ht_lt_n
      refine (hn.coprime_iff_not_dvd.mpr ?_).symm
      intro hnr
      exact not_lt_of_ge (Nat.le_of_dvd hr_pos hnr) hr_lt
    have hcop_sr : Nat.Coprime s r := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hg_s : Nat.gcd s r ∣ s := Nat.gcd_dvd_left s r
      have hg_r : Nat.gcd s r ∣ r := Nat.gcd_dvd_right s r
      have hg_n : Nat.gcd s r ∣ n := (Nat.dvd_add_right hg_s).mp (dvd_trans hg_r hr_dvd_sn)
      have hg_1 : Nat.gcd s r ∣ 1 := by
        have h := Nat.dvd_gcd hg_r hg_n
        rwa [hcop_rn.gcd_eq_one] at h
      exact Nat.dvd_one.mp hg_1
    have hs_dvd' : s ∣ a' * n + u' := by
      refine hcop_sr.dvd_of_dvd_mul_left ?_
      have heq : b * n + t = r * (a' * n + u') := by
        calc b * n + t = (a' * r) * n + u' * r := by rw [hrb, hrt]
          _ = r * (a' * n + u') := by ring
      rwa [← heq]
    have hs_cong' : 4 * u' * a' ∣ s + n := dvd_trans ⟨r * r, by
      calc 4 * t * b = 4 * (u' * r) * (a' * r) := by rw [hrt, hrb]
        _ = (4 * u' * a') * (r * r) := by ring⟩ hs_cong
    exact ⟨u', a', s, hu'_pos, ha'_pos, hs_pos, hu'_lt_n, hcop_u'a', hs_dvd', hs_cong'⟩
  · rintro ⟨u, a, s, hu, ha, hs, hu_lt_n, _hcop, hdvd, hcong⟩
    rcases hdvd with ⟨v, hv_eq⟩
    rcases hcong with ⟨α, hα_eq⟩
    have hv_pos : 0 < v := by
      rcases Nat.eq_zero_or_pos v with rfl | hpos
      · simp at hv_eq; omega
      · exact hpos
    have hα_pos : 0 < α := by
      rcases Nat.eq_zero_or_pos α with rfl | hpos
      · simp at hα_eq; omega
      · exact hpos
    have hmain : 4 * u * a * α * v = n * (a + v) + u := by
      have h1z : (a : ℤ) * n + u = s * v := by exact_mod_cast hv_eq
      have h2z : (s : ℤ) + n = 4 * u * a * α := by exact_mod_cast hα_eq
      zify
      calc (4 : ℤ) * u * a * α * v = ((s : ℤ) + n) * v := by rw [h2z]
        _ = s * v + n * v := by ring
        _ = (a * n + u) + n * v := by rw [← h1z]
        _ = n * (a + v) + u := by ring
    have hnu : ¬ (n ∣ u) := fun h => not_lt_of_ge (Nat.le_of_dvd hu h) hu_lt_n
    have hna : ¬ (n ∣ a) := by
      intro hda
      have hn_sn : n ∣ s + n := dvd_trans hda (dvd_trans ⟨4 * u * α, by
        calc 4 * u * a * α = a * (4 * u * α) := by ring⟩ ⟨1, by rw [hα_eq, mul_one]⟩)
      have hn_s : n ∣ s := (Nat.dvd_add_left (dvd_refl n)).mp hn_sn
      have hn_u : n ∣ u := (Nat.dvd_add_right (dvd_mul_of_dvd_left hda n)).mp
        (dvd_trans hn_s ⟨v, hv_eq⟩)
      exact hnu hn_u
    have hnαv : ¬ (n ∣ α * v) := by
      intro h
      have hn_lhs : n ∣ 4 * u * a * (α * v) := dvd_mul_of_dvd_right h _
      have hn_u : n ∣ u := by
        refine (Nat.dvd_add_right (dvd_mul_right n (a + v))).mp ?_
        have heq : n * (a + v) + u = 4 * u * a * (α * v) := by
          calc n * (a + v) + u = 4 * u * a * α * v := hmain.symm
            _ = 4 * u * a * (α * v) := by ring
        rwa [heq]
      exact hnu hn_u
    have hnα : ¬ (n ∣ α) := fun h => hnαv (dvd_mul_of_dvd_left h v)
    have hnv : ¬ (n ∣ v) := fun h => hnαv (dvd_mul_of_dvd_right h α)
    have hn_pos : 0 < n := hn.pos
    refine ⟨α * u * v, a * α * u, a * α * v * n,
            by positivity, by positivity, by positivity, ?_, ?_, ⟨a * α * v, by ring⟩, ?_⟩
    · intro hx
      rcases hn.dvd_mul.mp hx with hαu | hnv'
      · rcases hn.dvd_mul.mp hαu with hα' | hu'
        · exact hnα hα'
        · exact hnu hu'
      · exact hnv hnv'
    · intro hy
      rcases hn.dvd_mul.mp hy with haα | hu'
      · rcases hn.dvd_mul.mp haα with ha' | hα'
        · exact hna ha'
        · exact hnα hα'
      · exact hnu hu'
    · zify
      have hm : (4 : ℤ) * u * a * α * v = n * (a + v) + u := by exact_mod_cast hmain
      calc (4 : ℤ) * (α * u * v) * (a * α * u) * (a * α * v * n)
          = (a * α ^ 2 * u * v * n) * (4 * u * a * α * v) := by ring
        _ = (a * α ^ 2 * u * v * n) * (n * (a + v) + u) := by rw [hm]
        _ = n * ((α * u * v) * (a * α * u) +
                 (α * u * v) * (a * α * v * n) +
                 (a * α * u) * (a * α * v * n)) := by ring

end ErdosStraus
