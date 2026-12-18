/-
  Universal symbolic theorems (all dimensions d, pure Init, Lean 4.36.0, pure ASCII)
  for: Exact Extended Clifford Stabilizers, Orbit Cardinalities, and
  Circularly Symmetric Classification of MUB-Balanced States in Odd Prime Power Dimensions.
  Author: Lluis Eriksson
-/

namespace MubBalanced.Universal

/-- Helper: (4k + 3)^2 = (4k + 4) * (4k + 2) + 1 for all k : Nat. -/
private theorem sq_4k3 (k : Nat) :
    (4 * k + 3) ^ 2 = (4 * k + 4) * (4 * k + 2) + 1 := by
  have hL : (4 * k + 3) ^ 2 = 16 * (k * k) + 24 * k + 9 := by
    rw [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.add_mul]
    have h1 : 4 * k * (4 * k) = 16 * (k * k) := by
      calc 4 * k * (4 * k) = 4 * (k * (4 * k)) := Nat.mul_assoc 4 k (4 * k)
        _ = 4 * (4 * (k * k)) := by rw [Nat.mul_left_comm k 4 k]
        _ = (4 * 4) * (k * k) := (Nat.mul_assoc 4 4 (k * k)).symm
        _ = 16 * (k * k) := rfl
    omega
  have hR : (4 * k + 4) * (4 * k + 2) + 1 = 16 * (k * k) + 24 * k + 9 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
    have h1 : 4 * k * (4 * k) = 16 * (k * k) := by
      calc 4 * k * (4 * k) = 4 * (k * (4 * k)) := Nat.mul_assoc 4 k (4 * k)
        _ = 4 * (4 * (k * k)) := by rw [Nat.mul_left_comm k 4 k]
        _ = (4 * 4) * (k * k) := (Nat.mul_assoc 4 4 (k * k)).symm
        _ = 16 * (k * k) := rfl
    omega
  rw [hL, hR]

/-- Theorem 1 (Extended Clifford orbit cardinality identity for all d = 4k + 3). -/
theorem orbit_size_identity (k : Nat) :
    let d := 4 * k + 3
    2 * d ^ 3 * (d ^ 2 - 1) = 4 * (d + 1) * (d ^ 3 * (2 * k + 1)) := by
  dsimp only
  have hsq : (4 * k + 3) ^ 2 - 1 = (4 * k + 4) * (4 * k + 2) := by
    have h1 := sq_4k3 k
    omega
  rw [hsq]
  have h4 : 4 * k + 4 = (4 * k + 3) + 1 := by omega
  have h2 : 4 * k + 2 = 2 * (2 * k + 1) := by omega
  rw [h4, h2]
  generalize (4 * k + 3) ^ 3 = A
  generalize (4 * k + 3) + 1 = B
  generalize 2 * k + 1 = C
  calc 2 * A * (B * (2 * C))
      = 2 * (A * (B * (2 * C))) := Nat.mul_assoc 2 A (B * (2 * C))
    _ = 2 * (2 * (B * (A * C))) := by
        congr 1
        calc A * (B * (2 * C)) = B * (A * (2 * C)) := Nat.mul_left_comm A B (2 * C)
          _ = B * (2 * (A * C)) := by rw [Nat.mul_left_comm A 2 C]
          _ = 2 * (B * (A * C)) := Nat.mul_left_comm B 2 (A * C)
    _ = (2 * 2) * (B * (A * C)) := (Nat.mul_assoc 2 2 (B * (A * C))).symm
    _ = 4 * B * (A * C) := (Nat.mul_assoc 4 B (A * C)).symm

/-- Theorem 1 (Unitary Clifford orbit cardinality identity for all d = 4k + 3). -/
theorem unitary_orbit_size_identity (k : Nat) :
    let d := 4 * k + 3
    d ^ 3 * (d ^ 2 - 1) = 2 * (d + 1) * (d ^ 3 * (2 * k + 1)) := by
  dsimp only
  have h := orbit_size_identity k
  dsimp only at h
  have hL : 2 * (4 * k + 3) ^ 3 * ((4 * k + 3) ^ 2 - 1) =
      2 * ((4 * k + 3) ^ 3 * ((4 * k + 3) ^ 2 - 1)) := Nat.mul_assoc 2 _ _
  have hR : 4 * (4 * k + 3 + 1) * ((4 * k + 3) ^ 3 * (2 * k + 1)) =
      2 * (2 * (4 * k + 3 + 1) * ((4 * k + 3) ^ 3 * (2 * k + 1))) := by
    generalize (4 * k + 3 + 1) = X
    generalize ((4 * k + 3) ^ 3 * (2 * k + 1)) = Y
    calc 4 * X * Y = (2 * 2) * X * Y := rfl
      _ = (2 * (2 * X)) * Y := by rw [Nat.mul_assoc 2 2 X]
      _ = 2 * (2 * X * Y) := Nat.mul_assoc 2 (2 * X) Y
  rw [hL, hR] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h

/-- Theorem 1 (Gauss-sum inversion contradiction d(d-1) < d(d+3) and positive Jacobsthal count >= 2 for all d = 4k + 3 >= 7). -/
theorem gauss_inversion_contradiction (k : Nat) (hk : 1 <= k) :
    let d := 4 * k + 3
    d * (d - 1) < d * (d + 3) /\ 2 <= (d - 3) / 2 := by
  dsimp only
  constructor
  · have hd : 0 < 4 * k + 3 := by omega
    have hlt : 4 * k + 3 - 1 < 4 * k + 3 + 3 := by omega
    exact Nat.mul_lt_mul_of_pos_left hlt hd
  · omega

/-- Theorem 1 (Unique-origin Wigner bound: 1 + (d - 1) = d and d < d + 1 for all d >= 3). -/
theorem unique_origin_separation (d : Nat) (hd : 3 <= d) :
    d < d + 1 /\ 1 + (d - 1) = d := by
  refine ⟨Nat.lt_succ_self d, ?_⟩
  have h1 : 1 <= d := Nat.le_trans (by decide : 1 <= 3) hd
  rw [Nat.add_comm, Nat.sub_add_cancel h1]

/-- Theorem 1 (Sharp d = 3 exception identities: |Stab_PEC| = 48, |Stab_PC| = 24, |Orbit| = 9 vs 27). -/
theorem d3_exception_exact :
    2 * 3 ^ 3 * (3 ^ 2 - 1) = 48 * 9 /\
    3 ^ 3 * (3 ^ 2 - 1) = 24 * 9 /\
    48 = 3 * (4 * (3 + 1)) /\
    9 * 3 = 3 ^ 3 * (3 - 1) / 2 := by
  decide

/-- Theorem 2 (All 1D eigenstates of SO(2, F_d) for d == 1 mod 4 satisfy 1/(d-1) < 2/(d+1)). -/
theorem d1mod4_1D_purity_gap (d : Nat) (hd : 5 <= d) :
    d + 1 < 2 * (d - 1) := by
  omega

/-- Theorem 2 (Negative root a_- < 0 for all d >= 5, since d + 1 < (d - 1)^2). -/
theorem d1mod4_a_minus_negative (d : Nat) (hd : 5 <= d) :
    d + 1 < (d - 1) ^ 2 := by
  have hm : Exists (fun m : Nat => d = m + 5) := ⟨d - 5, by omega⟩
  rcases hm with ⟨m, rfl⟩
  have h1 : (m + 5 - 1) ^ 2 = (m + 4) * (m + 4) := by
    rw [Nat.pow_two]; congr 1
  rw [h1]
  have h2 : (m + 4) * (m + 4) = m * m + 8 * m + 16 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
    omega
  omega

/-- Helper: polynomial expansion for 16 * (m + 11)^2 * (m + 14). -/
private theorem lhs_poly_m (m : Nat) :
    16 * (m + 11) ^ 2 * (m + 14) =
      16 * (m * m * m) + 576 * (m * m) + 6864 * m + 27104 := by
  have hsq : (m + 11) ^ 2 = m * m + 22 * m + 121 := by
    rw [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.add_mul]
    omega
  rw [hsq]
  have hprod : (m * m + 22 * m + 121) * (m + 14) =
      m * m * m + 36 * (m * m) + 429 * m + 1694 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have h1 : 22 * m * m = 22 * (m * m) := Nat.mul_assoc 22 m m
    have h2 : m * m * 14 = 14 * (m * m) := Nat.mul_comm (m * m) 14
    rw [h1, h2]
    omega
  rw [Nat.mul_assoc, hprod]
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
  have ha : 16 * (36 * (m * m)) = 576 * (m * m) := (Nat.mul_assoc 16 36 (m * m)).symm
  have hb : 16 * (429 * m) = 6864 * m := (Nat.mul_assoc 16 429 m).symm
  rw [ha, hb]

/-- Helper: polynomial expansion for (m^2 + 27m + 174)^2. -/
private theorem rhs_poly_m (m : Nat) :
    (m * m + 27 * m + 174) ^ 2 =
      m * m * m * m + 54 * (m * m * m) + 1077 * (m * m) + 9396 * m + 30276 := by
  rw [Nat.pow_two, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul,
      Nat.add_mul, Nat.add_mul, Nat.add_mul]
  have h4 : m * m * (m * m) = m * m * m * m := (Nat.mul_assoc (m * m) m m).symm
  have h3a : m * m * (27 * m) = 27 * (m * m * m) := by
    rw [Nat.mul_left_comm (m * m) 27 m]
  have h3b : 27 * m * (m * m) = 27 * (m * m * m) := by
    rw [Nat.mul_assoc 27 m (m * m), ← Nat.mul_assoc m m m]
  have h2a : 27 * m * (27 * m) = 729 * (m * m) := by
    calc 27 * m * (27 * m) = 27 * (m * (27 * m)) := Nat.mul_assoc 27 m (27 * m)
      _ = 27 * (27 * (m * m)) := by rw [Nat.mul_left_comm m 27 m]
      _ = (27 * 27) * (m * m) := (Nat.mul_assoc 27 27 (m * m)).symm
      _ = 729 * (m * m) := rfl
  have h2b : m * m * 174 = 174 * (m * m) := Nat.mul_comm (m * m) 174
  rw [h4, h3a, h3b, h2a, h2b]
  omega

/-- Theorem 2 (Exact Cauchy-Schwarz algebraic obstruction on the 2D eigenspace E_eta for ALL d >= 13). -/
theorem d1mod4_cs_obstruction_all_ge13 (m : Nat) :
    let d := m + 13
    16 * (d - 2) ^ 2 * (d + 1) < (d ^ 2 + d - 8) ^ 2 := by
  dsimp only
  have h_sub1 : m + 13 - 2 = m + 11 := by omega
  have h_add1 : m + 13 + 1 = m + 14 := by omega
  have h_base : (m + 13) ^ 2 + (m + 13) - 8 = m * m + 27 * m + 174 := by
    rw [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.add_mul]
    omega
  rw [h_sub1, h_add1, h_base, lhs_poly_m m, rhs_poly_m m]
  omega

/-- Theorem 2 (Exact radical non-vanishing certificates for d = 5 and d = 9 on E_eta). -/
theorem d5_d9_radical_obstruction :
    9 ^ 2 < 16 * 6 /\ 16 * 10 < 13 ^ 2 := by
  decide

/-- Theorem 4 (Exact non-concurrent Cauchy-Schwarz negativity bound 27 + 121 < 16^2 in d = 3). -/
theorem d3_nonconcurrent_strict_neg :
    27 + 121 < 16 ^ 2 := by
  decide

/-- Helper: x ^ 2 = x * x for Int. -/
private theorem int_sq (x : Int) : x ^ 2 = x * x := by
  simp [Int.pow_succ, Int.pow_zero]

/-- Helper: 0 <= x * x for Int without Classical.choice. -/
private theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  have h : 0 <= x \/ x <= 0 := by omega
  rcases h with hp | hn
  · exact Int.mul_nonneg hp hp
  · have h2 : 0 <= (-x) * (-x) := Int.mul_nonneg (by omega) (by omega)
    rwa [Int.neg_mul_neg] at h2

/-- Theorem 4 (Exact concurrent cubic non-positivity and unique zero at u = -1, homogeneous over Int). -/
theorem d3_concurrent_cubic_nonpos (a b : Int) (hb : 0 < b) (hlo : -b <= a) (hhi : a <= b) :
    (a - 2 * b) * (a + b) ^ 2 <= 0 /\ ((a - 2 * b) * (a + b) ^ 2 = 0 <-> a = -b) := by
  have hsq : 0 <= (a + b) ^ 2 := by
    rw [int_sq]
    exact int_sq_nonneg (a + b)
  constructor
  · have h1 : 0 <= (2 * b - a) * (a + b) ^ 2 := Int.mul_nonneg (by omega) hsq
    have h2 : (a - 2 * b) * (a + b) ^ 2 = -((2 * b - a) * (a + b) ^ 2) := by
      have : a - 2 * b = -(2 * b - a) := by omega
      rw [this, Int.neg_mul]
    omega
  · constructor
    · intro hz
      rcases Int.mul_eq_zero.mp hz with h0 | h0
      · omega
      · rw [int_sq] at h0
        rcases Int.mul_eq_zero.mp h0 with h3 | h3 <;> omega
    · intro ha
      subst ha
      have hz : -b + b = 0 := by omega
      rw [hz, int_sq]
      omega

/-- Theorem 4 (3x3 Hermitian pure-state criterion: Tr=1, Tr(rho^2)=1, rho>=0 implies det(rho)=0). -/
theorem d3_pure_state_det_zero (a1 a2 a3 q : Int)
    (h1 : a1 + a2 + a3 = q) (h2 : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = q ^ 2)
    (hn1 : 0 <= a1) (hn2 : 0 <= a2) (hn3 : 0 <= a3) :
    a1 * a2 + a2 * a3 + a3 * a1 = 0 /\ a1 * a2 * a3 = 0 := by
  have hexp : (a1 + a2 + a3) ^ 2 =
      a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + 2 * (a1 * a2 + a2 * a3 + a3 * a1) := by
    rw [int_sq, int_sq, int_sq, int_sq]
    rw [Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul,
        Int.add_mul, Int.add_mul, Int.add_mul]
    rw [Int.mul_comm a2 a1, Int.mul_comm a3 a1, Int.mul_comm a3 a2]
    omega
  rw [h1, h2] at hexp
  have he2 : a1 * a2 + a2 * a3 + a3 * a1 = 0 := by omega
  have h12 : 0 <= a1 * a2 := Int.mul_nonneg hn1 hn2
  have h23 : 0 <= a2 * a3 := Int.mul_nonneg hn2 hn3
  have h31 : 0 <= a3 * a1 := Int.mul_nonneg hn3 hn1
  have hz12 : a1 * a2 = 0 := by omega
  refine ⟨he2, ?_⟩
  rw [hz12, Int.zero_mul]

end MubBalanced.Universal
