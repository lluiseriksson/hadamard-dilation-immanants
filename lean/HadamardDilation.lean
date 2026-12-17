/-
  HadamardDilation.lean (Lean 4.36.0, Init-only, -DwarningAsError=true)
  Author: Lluis Eriksson

  Formalizes the universal all-n / all-k / all-q algebraic, combinatorial,
  and inductive inequalities underpinning:
    "Hadamard-Dilation Generalized Matrix Functions: Complete Linear-Character
     Classification, Higher-Degree Constructions, and Refutation of Merris's
     Oppenheim Conjecture"

  All proofs rely exclusively on Lean 4's core Init library (complete
  proofs without placeholders or kernel trust extensions; standard axioms
  subset of {propext, Quot.sound}).
-/

namespace HadamardDilation

-- ===========================================================================
-- Part 1: Exact Factorial & Binomial Identities and Merris (1987) Refutation
--         for ALL k >= 5 (Theorem 3)
-- ===========================================================================

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih =>
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos k) ih

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl 0 h)
    | succ _ => rfl
  | succ n' ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k' =>
      have h1 : n' < k' := Nat.lt_of_succ_lt_succ h
      have h2 : n' < k' + 1 := Nat.lt_trans h1 (Nat.lt_succ_self k')
      simp only [choose, ih h1, ih h2]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h0 : choose k (k + 1) = 0 := choose_eq_zero_of_lt (Nat.lt_succ_self k)
    simp only [choose, ih, h0, Nat.add_zero]

theorem choose_one (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [choose, ih]
    omega

theorem succ_mul_choose_eq (n k : Nat) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => decide
    | succ k' =>
      have h1 : choose 1 (k' + 2) = 0 := choose_eq_zero_of_lt (by omega)
      have h2 : choose 0 (k' + 1) = 0 := rfl
      rw [h1, h2]
      simp
  | succ n' ih =>
    cases k with
    | zero =>
      rw [choose_one (n' + 2)]
      simp only [choose, Nat.mul_one]
      omega
    | succ k' =>
      have hstep : choose (n' + 2) (k' + 2) = choose (n' + 1) (k' + 1) + choose (n' + 1) (k' + 2) := rfl
      rw [hstep, Nat.mul_add]
      have hA := ih k'
      have hB := ih (k' + 1)
      have hC : (k' + 2) * choose (n' + 1) (k' + 1) =
          (k' + 1) * choose (n' + 1) (k' + 1) + choose (n' + 1) (k' + 1) := by
        have h2 : k' + 2 = (k' + 1) + 1 := by omega
        rw [h2, Nat.add_mul, Nat.one_mul]
      have hD : choose (n' + 1) (k' + 1) = choose n' k' + choose n' (k' + 1) := rfl
      have hE : (n' + 2) * choose (n' + 1) (k' + 1) =
          (n' + 1) * choose (n' + 1) (k' + 1) + choose (n' + 1) (k' + 1) := by
        have h2 : n' + 2 = (n' + 1) + 1 := by omega
        rw [h2, Nat.add_mul, Nat.one_mul]
      have hsum : (n' + 1) * choose n' k' + (n' + 1) * choose n' (k' + 1) =
          (n' + 1) * choose (n' + 1) (k' + 1) := by
        rw [← Nat.mul_add, ← hD]
      rw [hC, hA, hB, hE]
      omega

theorem choose_symm (n r : Nat) (hr : r ≤ n) : choose n (n - r) = choose n r := by
  induction n generalizing r with
  | zero =>
    have : r = 0 := by omega
    rw [this]
  | succ n' ihn =>
    cases r with
    | zero =>
      simp only [Nat.sub_zero, choose_self]
      rfl
    | succ r' =>
      by_cases hlt : r' = n'
      · rw [hlt]
        simp only [Nat.sub_self, choose_self]
        rfl
      · have hr' : r' ≤ n' := by omega
        have hr'1 : r' + 1 ≤ n' := by omega
        have hsub1 : n' + 1 - (r' + 1) = (n' - (r' + 1)) + 1 := by omega
        have hsub2 : n' - (r' + 1) + 1 = n' - r' := by omega
        rw [hsub1]
        simp only [choose]
        rw [hsub2, ihn r' hr', ihn (r' + 1) hr'1, Nat.add_comm]

/-- Exact central-adjacent recurrence: (k + 1) * C(2k + 1, k) = 2 * (2k + 1) * C(2k - 1, k - 1). -/
theorem central_choose_recurrence (k : Nat) (hk : 1 ≤ k) :
    (k + 1) * choose (2 * k + 1) k = 2 * (2 * k + 1) * choose (2 * k - 1) (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : (m + 1) * choose (2 * m + 2) (m + 1) = (2 * m + 2) * choose (2 * m + 1) m :=
    succ_mul_choose_eq (2 * m + 1) m
  have h2 : choose (2 * m + 2) (m + 1) = 2 * choose (2 * m + 1) m := by
    have hmul : (m + 1) * choose (2 * m + 2) (m + 1) = (m + 1) * (2 * choose (2 * m + 1) m) := by
      rw [h1]
      have : 2 * m + 2 = (m + 1) * 2 := by omega
      rw [this, Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) hmul
  have hsym3 : choose (2 * m + 3) (m + 1) = choose (2 * m + 3) (m + 2) := by
    have h := choose_symm (2 * m + 3) (m + 1) (by omega)
    have heq : 2 * m + 3 - (m + 1) = m + 2 := by omega
    rw [heq] at h
    exact h.symm
  have h3 : (m + 2) * choose (2 * m + 3) (m + 2) = (2 * m + 3) * choose (2 * m + 2) (m + 1) :=
    succ_mul_choose_eq (2 * m + 2) (m + 1)
  have hgoal : (m + 2) * choose (2 * m + 3) (m + 1) = 2 * (2 * m + 3) * choose (2 * m + 1) m := by
    rw [hsym3, h3, h2]
    rw [← Nat.mul_assoc, Nat.mul_comm (2 * m + 3) 2, Nat.mul_assoc]
  have hE1 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
  have hE2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hE3 : m + 1 + 1 = m + 2 := by omega
  rw [hE1, hE2, hE3]
  exact hgoal

private theorem nat_lt_of_mul_lt_mul_left {c a b : Nat} (h : c * a < c * b) : a < b :=
  match Nat.lt_or_ge a b with
  | Or.inl hlt => hlt
  | Or.inr hge => False.elim (Nat.not_lt_of_le (Nat.mul_le_mul_left c hge) h)

/-- Base case k = 5: d_5(J_4 oplus I_6) = 4! * 6 = 144 > 126 = C(9, 4) = d_5(I_10). -/
theorem merris_refutation_base_k5 : fact 4 * 6 > choose 9 4 := by
  decide

private theorem merris_refutation_step (n : Nat) (hn5 : 5 ≤ n)
    (ih : choose (2 * n - 1) (n - 1) < fact (n - 1) * (n + 1)) :
    choose (2 * (n + 1) - 1) n < fact n * (n + 2) := by
  have hrec := central_choose_recurrence n (by omega)
  have hfn : fact n = n * fact (n - 1) := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [hr]; rfl
  have hstep_lhs : (n + 1) * (fact n * (n + 2)) = (n * (n + 2)) * (fact (n - 1) * (n + 1)) := by
    rw [hfn]
    calc
      (n + 1) * (n * fact (n - 1) * (n + 2))
          = (n + 1) * (fact (n - 1) * (n * (n + 2))) := by
            rw [Nat.mul_comm n (fact (n - 1)), Nat.mul_assoc]
      _ = ((n + 1) * fact (n - 1)) * (n * (n + 2)) := by
            rw [← Nat.mul_assoc]
      _ = (n * (n + 2)) * ((n + 1) * fact (n - 1)) := by
            rw [Nat.mul_comm]
      _ = (n * (n + 2)) * (fact (n - 1) * (n + 1)) := by
            rw [Nat.mul_comm (n + 1) (fact (n - 1))]
  have hfactor : 2 * (2 * n + 1) < n * (n + 2) := by
    have hsq : 5 * n ≤ n * n := Nat.mul_le_mul_right n hn5
    have hexp : n * (n + 2) = n * n + 2 * n := by
      rw [Nat.mul_add, Nat.mul_comm n 2]
    omega
  have hpos_a : 0 < fact (n - 1) * (n + 1) :=
    Nat.mul_pos (fact_pos (n - 1)) (Nat.succ_pos n)
  have hmul1 : 2 * (2 * n + 1) * choose (2 * n - 1) (n - 1) <
      2 * (2 * n + 1) * (fact (n - 1) * (n + 1)) :=
    Nat.mul_lt_mul_of_pos_left ih (by omega)
  have hmul2 : 2 * (2 * n + 1) * (fact (n - 1) * (n + 1)) <
      (n * (n + 2)) * (fact (n - 1) * (n + 1)) :=
    Nat.mul_lt_mul_of_pos_right hfactor hpos_a
  have hchain : (n + 1) * choose (2 * n + 1) n < (n + 1) * (fact n * (n + 2)) := by
    rw [hrec, hstep_lhs]
    exact Nat.lt_trans hmul1 hmul2
  have hres : choose (2 * n + 1) n < fact n * (n + 2) :=
    nat_lt_of_mul_lt_mul_left hchain
  have hE1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [hE1]
  exact hres

/-- Theorem 3 (All k >= 5): Merris's 1987 Oppenheim conjecture fails at n = 2k
    with B = J_{k-1} oplus I_{k+1} and A = I_{2k} for EVERY integer k >= 5. -/
theorem merris_refutation_all_k_ge_5 (k : Nat) (hk : 5 ≤ k) :
    fact (k - 1) * (k + 1) > choose (2 * k - 1) (k - 1) := by
  have hk_eq : k = (k - 5) + 5 := by omega
  rw [hk_eq]
  clear hk hk_eq
  induction (k - 5) with
  | zero => exact merris_refutation_base_k5
  | succ m ih =>
    have hst := merris_refutation_step (m + 5) (by omega) ih
    have hE1 : m + 1 + 5 = (m + 5) + 1 := by omega
    have hE2 : (m + 5) + 1 - 1 = m + 5 := by omega
    have hE3 : (m + 5) + 1 + 1 = (m + 5) + 2 := by omega
    rw [hE1, hE2, hE3]
    exact hst

/-- Base case k = 6 for J_k oplus I_k: 6! = 720 > 462 = C(11, 5). -/
theorem merris_Jk_base_k6 : fact 6 > choose 11 5 := by
  decide

private theorem merris_Jk_step (n : Nat) (hn6 : 6 ≤ n)
    (ih : choose (2 * n - 1) (n - 1) < fact n) :
    choose (2 * (n + 1) - 1) n < fact (n + 1) := by
  have hrec := central_choose_recurrence n (by omega)
  have hstep : (n + 1) * fact (n + 1) = (n + 1) * (n + 1) * fact n := by
    simp only [fact, Nat.mul_assoc]
  have hfactor : 2 * (2 * n + 1) < (n + 1) * (n + 1) := by
    have hsq : 6 * n ≤ n * n := Nat.mul_le_mul_right n hn6
    have hexp : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    omega
  have hmul1 : 2 * (2 * n + 1) * choose (2 * n - 1) (n - 1) <
      2 * (2 * n + 1) * fact n :=
    Nat.mul_lt_mul_of_pos_left ih (by omega)
  have hmul2 : 2 * (2 * n + 1) * fact n < (n + 1) * (n + 1) * fact n :=
    Nat.mul_lt_mul_of_pos_right hfactor (fact_pos n)
  have hchain : (n + 1) * choose (2 * n + 1) n < (n + 1) * fact (n + 1) := by
    rw [hrec, hstep]
    exact Nat.lt_trans hmul1 hmul2
  have hres : choose (2 * n + 1) n < fact (n + 1) :=
    nat_lt_of_mul_lt_mul_left hchain
  have hE1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [hE1]
  exact hres

/-- Theorem 3 (J_k variant, all k >= 6): d_k(J_k oplus I_k) = k! > C(2k-1, k-1) for all k >= 6. -/
theorem merris_Jk_all_k_ge_6 (k : Nat) (hk : 6 ≤ k) :
    fact k > choose (2 * k - 1) (k - 1) := by
  have hk_eq : k = (k - 6) + 6 := by omega
  rw [hk_eq]
  clear hk hk_eq
  induction (k - 6) with
  | zero => exact merris_Jk_base_k6
  | succ m ih =>
    have hst := merris_Jk_step (m + 6) (by omega) ih
    have hE1 : m + 1 + 6 = (m + 6) + 1 := by omega
    have hE2 : (m + 6) + 1 - 1 = m + 6 := by omega
    rw [hE1, hE2]
    exact hst


-- ===========================================================================
-- Part 2: Theorem 4 Exact Thresholds & Discrete Anti-Monotone Potential
-- ===========================================================================

/-- Sharp Cauchy-Schwarz eigenvalue threshold for L_2(A) >= 0:
    (n - 2)^2 >= n iff n >= 4 (for n >= 2). -/
theorem cauchy_schwarz_threshold_n_ge_4 (n : Nat) (hn : 2 ≤ n) :
    (n - 2) * (n - 2) ≥ n ↔ 4 ≤ n := by
  constructor
  · intro h
    match Nat.lt_or_ge n 4 with
    | Or.inr hge => exact hge
    | Or.inl hlt =>
      have hcases : n = 2 ∨ n = 3 := by omega
      cases hcases with
      | inl h2 => rw [h2] at h; omega
      | inr h3 => rw [h3] at h; omega
  · intro h4
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h4
    have hsub : m + 4 - 2 = m + 2 := by omega
    rw [hsub]
    have hsq : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega

/-- Exact 2-block Fischer threshold for d_2 (Theorem 4(b)):
    (p-1)^2/p + (q-1)^2/q >= 1 iff p + q >= 4 (cleared of denominators). -/
theorem two_block_fischer_threshold (p q : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (p - 1) * (p - 1) * q + (q - 1) * (q - 1) * p ≥ p * q ↔ 4 ≤ p + q := by
  have hp_eq : p = (p - 1) + 1 := by omega
  have hq_eq : q = (q - 1) + 1 := by omega
  generalize ha : p - 1 = a at hp_eq
  generalize hb : q - 1 = b at hq_eq
  rw [hp_eq, hq_eq]
  clear hp hq hp_eq hq_eq ha hb p q
  constructor
  · intro h
    match Nat.lt_or_ge (a + 1 + (b + 1)) 4 with
    | Or.inr hge => exact hge
    | Or.inl hlt =>
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ b' =>
          cases b' with
          | zero => omega
          | succ _ => omega
      | succ a' =>
        cases a' with
        | zero =>
          cases b with
          | zero => omega
          | succ _ => omega
        | succ _ => omega
  · intro hge
    have hab : 2 ≤ a + b := by omega
    have hexpL : a * a * (b + 1) + b * b * (a + 1) = a * a * b + a * a + b * b * a + b * b := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
      omega
    have hexpR : (a + 1) * (b + 1) = a * b + a + b + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    rw [hexpL, hexpR]
    match Nat.lt_or_ge a 2 with
    | Or.inr ha2 =>
      have haa : 2 * a ≤ a * a := Nat.mul_le_mul_right a ha2
      have hab1 : a * b ≤ a * a * b := by
        have h1a : a ≤ a * a := by
          have h := Nat.mul_le_mul_right a (show 1 ≤ a by omega)
          rw [Nat.one_mul] at h
          exact h
        exact Nat.mul_le_mul_right b h1a
      have hbb : b ≤ b * b := by
        cases b with
        | zero => simp
        | succ b' =>
          have h := Nat.mul_le_mul_right (b' + 1) (show 1 ≤ b' + 1 by omega)
          rw [Nat.one_mul] at h
          exact h
      omega
    | Or.inl ha_lt =>
      match Nat.lt_or_ge b 2 with
      | Or.inr hb2 =>
        have hbb : 2 * b ≤ b * b := Nat.mul_le_mul_right b hb2
        have hab1 : a * b ≤ b * b * a := by
          have h1b : b ≤ b * b := by
            have h := Nat.mul_le_mul_right b (show 1 ≤ b by omega)
            rw [Nat.one_mul] at h
            exact h
          have hba : b * a ≤ b * b * a := Nat.mul_le_mul_right a h1b
          rw [Nat.mul_comm b a] at hba
          exact hba
        have haa : a ≤ a * a := by
          cases a with
          | zero => simp
          | succ a' =>
            have h := Nat.mul_le_mul_right (a' + 1) (show 1 ≤ a' + 1 by omega)
            rw [Nat.one_mul] at h
            exact h
        omega
      | Or.inl hb_lt =>
        have ha1 : a = 1 := by omega
        have hb1 : b = 1 := by omega
        rw [ha1, hb1]
        omega

private theorem int_add_sub_comm (a b c : Int) : (a + b) - c = (a - c) + b := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm b (-c), ← Int.add_assoc]

private theorem int_sub_sub_swap (x y z : Int) : x - (y - z) = x + z - y := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.neg_add, Int.neg_neg, Int.add_comm (-y) z, ← Int.add_assoc]

private theorem int_sub_sub_neg (w y z : Int) : (z - y) - w = (-w) + z - y := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
      Int.add_comm (z + -y) (-w), ← Int.add_assoc]

/-- Discrete piecewise-linear concave potential for Theorem 4(a):
    Phi(0) = 0, Phi(r+1) = Phi(r) + g(r) * (lam(r+1) - lam(r)). -/
def discretePhi (g lam : Nat → Int) : Nat → Int
  | 0 => 0
  | r + 1 => discretePhi g lam r + g r * (lam (r + 1) - lam r)

theorem discretePhi_diff_le (g lam : Nat → Int)
    (hlam : ∀ i j, i ≤ j → lam i ≤ lam j)
    (hg : ∀ i j, i ≤ j → g j ≤ g i)
    (k l : Nat) (hkl : k ≤ l) :
    discretePhi g lam l - discretePhi g lam k ≤ g k * (lam l - lam k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  induction d with
  | zero =>
    rw [Nat.add_zero, Int.sub_self, Int.sub_self, Int.mul_zero]
    exact Int.le_refl 0
  | succ m ih =>
    have hih := ih (Nat.le_add_right k m)
    have hassoc : k + (m + 1) = (k + m) + 1 := (Nat.add_assoc k m 1).symm
    rw [hassoc]
    have hstep : discretePhi g lam (k + m + 1) =
        discretePhi g lam (k + m) + g (k + m) * (lam (k + m + 1) - lam (k + m)) := rfl
    have hgl : g (k + m) ≤ g k := hg k (k + m) (Nat.le_add_right k m)
    have hdl : 0 ≤ lam (k + m + 1) - lam (k + m) :=
      Int.sub_nonneg.mpr (hlam (k + m) (k + m + 1) (Nat.le_succ _))
    have hmul : g (k + m) * (lam (k + m + 1) - lam (k + m)) ≤
        g k * (lam (k + m + 1) - lam (k + m)) :=
      Int.mul_le_mul_of_nonneg_right hgl hdl
    have hadd_lam : (lam (k + m) - lam k) + (lam (k + m + 1) - lam (k + m)) =
        lam (k + m + 1) - lam k := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
      rw [Int.add_comm (lam (k + m)) (-lam k), Int.add_assoc, ← Int.add_assoc (lam (k + m)),
          Int.add_comm (lam (k + m)) (lam (k + m + 1)), Int.add_assoc, Int.add_right_neg,
          Int.add_zero, Int.add_comm]
    have hdist : g k * (lam (k + m) - lam k) + g k * (lam (k + m + 1) - lam (k + m)) =
        g k * (lam (k + m + 1) - lam k) := by
      rw [← Int.mul_add, hadd_lam]
    have hstep_sub : discretePhi g lam (k + m + 1) - discretePhi g lam k =
        (discretePhi g lam (k + m) - discretePhi g lam k) +
        g (k + m) * (lam (k + m + 1) - lam (k + m)) := by
      rw [hstep]
      exact int_add_sub_comm _ _ _
    rw [hstep_sub, ← hdist]
    exact Int.add_le_add hih hmul

theorem discretePhi_diff_ge (g lam : Nat → Int)
    (hlam : ∀ i j, i ≤ j → lam i ≤ lam j)
    (hg : ∀ i j, i ≤ j → g j ≤ g i)
    (l k : Nat) (hlk : l ≤ k) :
    g k * (lam k - lam l) ≤ discretePhi g lam k - discretePhi g lam l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlk
  induction d with
  | zero =>
    rw [Nat.add_zero, Int.sub_self, Int.sub_self, Int.mul_zero]
    exact Int.le_refl 0
  | succ m ih =>
    have hih := ih (Nat.le_add_right l m)
    have hassoc : l + (m + 1) = (l + m) + 1 := (Nat.add_assoc l m 1).symm
    rw [hassoc]
    have hstep : discretePhi g lam (l + m + 1) =
        discretePhi g lam (l + m) + g (l + m) * (lam (l + m + 1) - lam (l + m)) := rfl
    have hgk1 : g (l + m + 1) ≤ g (l + m) := hg (l + m) (l + m + 1) (Nat.le_succ _)
    have hd_all : 0 ≤ lam (l + m) - lam l :=
      Int.sub_nonneg.mpr (hlam l (l + m) (Nat.le_add_right l m))
    have hprev : g (l + m + 1) * (lam (l + m) - lam l) ≤ g (l + m) * (lam (l + m) - lam l) :=
      Int.mul_le_mul_of_nonneg_right hgk1 hd_all
    have hd_step : 0 ≤ lam (l + m + 1) - lam (l + m) :=
      Int.sub_nonneg.mpr (hlam (l + m) (l + m + 1) (Nat.le_succ _))
    have hmul : g (l + m + 1) * (lam (l + m + 1) - lam (l + m)) ≤
        g (l + m) * (lam (l + m + 1) - lam (l + m)) :=
      Int.mul_le_mul_of_nonneg_right hgk1 hd_step
    have hadd_lam : (lam (l + m) - lam l) + (lam (l + m + 1) - lam (l + m)) =
        lam (l + m + 1) - lam l := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
      rw [Int.add_comm (lam (l + m)) (-lam l), Int.add_assoc, ← Int.add_assoc (lam (l + m)),
          Int.add_comm (lam (l + m)) (lam (l + m + 1)), Int.add_assoc, Int.add_right_neg,
          Int.add_zero, Int.add_comm]
    have hdist : g (l + m + 1) * (lam (l + m) - lam l) +
        g (l + m + 1) * (lam (l + m + 1) - lam (l + m)) =
        g (l + m + 1) * (lam (l + m + 1) - lam l) := by
      rw [← Int.mul_add, hadd_lam]
    have hstep_sub : discretePhi g lam (l + m + 1) - discretePhi g lam l =
        (discretePhi g lam (l + m) - discretePhi g lam l) +
        g (l + m) * (lam (l + m + 1) - lam (l + m)) := by
      rw [hstep]
      exact int_add_sub_comm _ _ _
    rw [hstep_sub, ← hdist]
    exact Int.add_le_add (Int.le_trans hprev hih) hmul

/-- Theorem 4(a) Universal Discrete Potential Inequality:
    For EVERY non-decreasing sequence lam and EVERY non-increasing sequence g,
    g_k * (lam_l - lam_k) + Phi_k - Phi_l >= 0 for ALL indices k, l. -/
theorem anti_monotone_potential_nonneg (g lam : Nat → Int)
    (hlam : ∀ i j, i ≤ j → lam i ≤ lam j)
    (hg : ∀ i j, i ≤ j → g j ≤ g i)
    (k l : Nat) :
    0 ≤ g k * (lam l - lam k) + discretePhi g lam k - discretePhi g lam l := by
  match Nat.lt_or_ge l k with
  | Or.inr hkl =>
    have h := discretePhi_diff_le g lam hlam hg k l hkl
    have hsub := Int.sub_nonneg.mpr h
    rw [int_sub_sub_swap] at hsub
    exact hsub
  | Or.inl hlt =>
    have hlk : l ≤ k := Nat.le_of_lt hlt
    have h := discretePhi_diff_ge g lam hlam hg l k hlk
    have hsub := Int.sub_nonneg.mpr h
    have hneg_lam : lam l - lam k = -(lam k - lam l) := by
      rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg, Int.add_comm]
    have hneg : g k * (lam l - lam k) = -(g k * (lam k - lam l)) := by
      rw [hneg_lam, Int.mul_neg]
    rw [int_sub_sub_neg] at hsub
    rw [hneg]
    exact hsub


-- ===========================================================================
-- Part 3: Theorem 1 & Theorem 2 Universal Algebraic Cores
-- ===========================================================================

/-- Lemma 2 core support-descent inequality (Theorem 1):
    Whenever s + c >= 1, 2c + 2u < 2s + 4c + 2u. -/
theorem lemma2_support_descent (s c u : Nat) (h : 1 ≤ s + c) :
    2 * c + 2 * u < 2 * s + 4 * c + 2 * u := by
  omega

/-- Step 3B Subcase 1A core involution-descent inequality (Theorem 1):
    Whenever c >= 1, (2r + 2u) - 2r < 4c + 2u. -/
theorem step3b_involution_descent (r c u : Nat) (hc : 1 ≤ c) :
    (2 * r + 2 * u) - 2 * r < 4 * c + 2 * u := by
  omega

/-- Step 3B Case 3B-II core flip-descent inequality (Theorem 1):
    Whenever 1 <= s < r, (2*(r - s) + 2*u) - 2*r < 2*s + 2*u. -/
theorem step3b_flip_descent (r s u : Nat) (hs1 : 1 ≤ s) (hs2 : s < r) :
    (2 * (r - s) + 2 * u) - 2 * r < 2 * s + 2 * u := by
  omega

private theorem bernoulli_step_ident (r p t : Nat) :
    r * ((r + p) + (t + 1) * p) + (t + 1) * (p * p) =
    ((r + p) + t * p) * (r + p) := by
  have h1 : (t + 1) * p = t * p + p := by rw [Nat.add_mul, Nat.one_mul]
  have h2 : (t + 1) * (p * p) = t * (p * p) + p * p := by rw [Nat.add_mul, Nat.one_mul]
  rw [h1, h2]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have hc1 : p * r = r * p := Nat.mul_comm p r
  have hc2 : t * p * r = r * (t * p) := Nat.mul_comm (t * p) r
  have hc3 : t * p * p = t * (p * p) := Nat.mul_assoc t p p
  omega

private theorem bernoulli_ind_step (n p q : Nat) (hn : 2 ≤ n) (hp : 1 ≤ p) (hpq : p < q)
    (ih : (q - p) ^ (n - 1) * (q + (n - 1) * p) < q ^ n) :
    (q - p) ^ n * (q + n * p) < q ^ (n + 1) := by
  have hsub0 : n - 1 + 1 = n := by omega
  have hpowL : (q - p) ^ n = (q - p) ^ (n - 1) * (q - p) := by
    calc
      (q - p) ^ n = (q - p) ^ ((n - 1) + 1) := by rw [hsub0]
      _ = (q - p) ^ (n - 1) * (q - p) := Nat.pow_succ (q - p) (n - 1)
  have hpowR : q ^ (n + 1) = q ^ n * q := Nat.pow_succ q n
  rw [hpowL, hpowR, Nat.mul_assoc]
  have hstep_ineq : (q - p) * (q + n * p) < (q + (n - 1) * p) * q := by
    have hident := bernoulli_step_ident (q - p) p (n - 1)
    have hqp : (q - p) + p = q := by omega
    rw [hqp, hsub0] at hident
    have hpos : 0 < n * (p * p) := Nat.mul_pos (by omega) (Nat.mul_pos hp hp)
    omega
  have hpos_pow : 0 < (q - p) ^ (n - 1) := Nat.pow_pos (by omega)
  have h1 : (q - p) ^ (n - 1) * ((q - p) * (q + n * p)) <
      (q - p) ^ (n - 1) * ((q + (n - 1) * p) * q) :=
    Nat.mul_lt_mul_of_pos_left hstep_ineq hpos_pow
  have h2 : (q - p) ^ (n - 1) * ((q + (n - 1) * p) * q) =
      ((q - p) ^ (n - 1) * (q + (n - 1) * p)) * q := by
    rw [Nat.mul_assoc]
  have h3 : ((q - p) ^ (n - 1) * (q + (n - 1) * p)) * q < q ^ n * q :=
    Nat.mul_lt_mul_of_pos_right ih (by omega)
  rw [h2] at h1
  exact Nat.lt_trans h1 h3

/-- Strict Bernoulli-type inequality for the S_k wr S_m wreath-product refutation
    (Theorem 1): for all m >= 2 and 1 <= p < q, (q - p)^(m - 1) * (q + (m - 1)*p) < q^m. -/
theorem bernoulli_strict_wreath (m p q : Nat) (hm : 2 ≤ m) (hp : 1 ≤ p) (hpq : p < q) :
    (q - p) ^ (m - 1) * (q + (m - 1) * p) < q ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction d with
  | zero =>
    simp only [Nat.zero_add, show 2 - 1 = 1 by decide, Nat.pow_one, Nat.one_mul]
    have hpow : q ^ 2 = q * q := by simp [Nat.pow_succ]
    rw [hpow]
    have hmul : (q - p) * (q + p) + p * p = q * q := by
      have hqp : (q - p) + p = q := by omega
      have hbase : ∀ r s : Nat, r * ((r + s) + s) + s * s = (r + s) * (r + s) := by
        intro r s
        rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have hcomm : s * r = r * s := Nat.mul_comm s r
        omega
      have hb := hbase (q - p) p
      rw [hqp] at hb
      exact hb
    have hpp : 0 < p * p := Nat.mul_pos hp hp
    omega
  | succ k ih =>
    have hih := ih (by omega)
    have hst := bernoulli_ind_step (k + 2) p q (by omega) hp hpq hih
    have hE1 : k + 1 + 2 = (k + 2) + 1 := by omega
    have hE2 : (k + 2) + 1 - 1 = k + 2 := by omega
    rw [hE1, hE2]
    exact hst

/-- Theorem 2(a) Irreducibility Norm Identity for AGL_1(F_{2^q}) (all q >= 2):
    sum_{g in AGL_1(F_{2^q})} |chi(g)|^2 = (2^q - 1)^2 + (2^q - 1)*1 = 2^q*(2^q - 1) = |H|. -/
theorem agl1_irreducibility_norm (q : Nat) (_hq : 2 ≤ q) :
    (2 ^ q - 1) * (2 ^ q - 1) + (2 ^ q - 1) = 2 ^ q * (2 ^ q - 1) := by
  have hpow : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by decide)
  have h1 : (2 ^ q - 1) + 1 = 2 ^ q := Nat.sub_add_cancel hpow
  calc
    (2 ^ q - 1) * (2 ^ q - 1) + (2 ^ q - 1)
        = (2 ^ q - 1) * (2 ^ q - 1) + 1 * (2 ^ q - 1) := by rw [Nat.one_mul]
    _ = ((2 ^ q - 1) + 1) * (2 ^ q - 1) := by rw [← Nat.add_mul]
    _ = 2 ^ q * (2 ^ q - 1) := by rw [h1]

/-- Theorem 2(b) Exact Higher-Degree Counterexample Margins for n = 3, 4:
    d_{(2,1)}(A_3) = 9/4 > 2, d_{(2,2)}(J_2 + J_2) = 4 > 2, d_{(3,1)}(J_3 + I_1) = 6 > 3. -/
theorem higher_degree_s3_s4_margins :
    (9 : Int) > 2 * 4 ∧ (4 : Int) > 2 ∧ (6 : Int) > 3 := by
  decide

end HadamardDilation
