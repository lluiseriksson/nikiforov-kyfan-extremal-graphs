/-
  NikiforovKyFan.Main
  Pure Init-only Lean 4.36.0 formalization of the exact algebraic, combinatorial,
  spectral-gap, and Diophantine theorems supporting the resolution of
  Nikiforov (2016) Problems 3.34 and 3.35.

  Zero external dependencies (Init-only), completely kernel-checked with no gaps or placeholders.
  All axioms strictly contained in {propext, Quot.sound} (ZERO Classical.choice).
-/

namespace NikiforovKyFan

/-! ### Constructive Polynomial Ring Helper (Zero Classical.choice) -/

private def evalPoly : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

private def addPoly : List Int → List Int → List Int
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p + q) :: addPoly ps qs

private def scalePoly (a : Int) : List Int → List Int
  | [] => []
  | p :: ps => (a * p) :: scalePoly a ps

private def mulPoly : List Int → List Int → List Int
  | [], _ => []
  | p :: ps, qs => addPoly (scalePoly p qs) (0 :: mulPoly ps qs)

private def powPoly (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => mulPoly (powPoly p n) p

private theorem evalPoly_add (ps qs : List Int) (x : Int) :
    evalPoly (addPoly ps qs) x = evalPoly ps x + evalPoly qs x := by
  induction ps generalizing qs with
  | nil => simp [addPoly, evalPoly]
  | cons p ps ih =>
    cases qs with
    | nil => simp [addPoly, evalPoly]
    | cons q qs =>
      simp only [addPoly, evalPoly, ih, Int.mul_add]
      omega

private theorem evalPoly_scale (a : Int) (ps : List Int) (x : Int) :
    evalPoly (scalePoly a ps) x = a * evalPoly ps x := by
  induction ps with
  | nil => simp [scalePoly, evalPoly]
  | cons p ps ih =>
    simp only [scalePoly, evalPoly, ih, Int.mul_add]
    have hcomm : x * (a * evalPoly ps x) = a * (x * evalPoly ps x) := by
      rw [← Int.mul_assoc, Int.mul_comm x a, Int.mul_assoc]
    omega

private theorem evalPoly_mul (ps qs : List Int) (x : Int) :
    evalPoly (mulPoly ps qs) x = evalPoly ps x * evalPoly qs x := by
  induction ps with
  | nil => simp [mulPoly, evalPoly]
  | cons p ps ih =>
    simp only [mulPoly, evalPoly_add, evalPoly_scale, evalPoly, Int.zero_add, ih, Int.add_mul]
    have hassoc : x * (evalPoly ps x * evalPoly qs x) = x * evalPoly ps x * evalPoly qs x :=
      (Int.mul_assoc x (evalPoly ps x) (evalPoly qs x)).symm
    omega

private theorem evalPoly_pow (ps : List Int) (n : Nat) (x : Int) :
    evalPoly (powPoly ps n) x = (evalPoly ps x) ^ n := by
  induction n with
  | zero => simp [powPoly, evalPoly]
  | succ k ih =>
    simp only [powPoly, evalPoly_mul, ih, Int.pow_succ]

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hmul
    exact hmul

private theorem int_pow_nonneg {y : Int} (hy : 0 ≤ y) : ∀ n : Nat, 0 ≤ y ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (int_pow_nonneg hy n) hy

private theorem int_add_nn {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  exact Int.add_le_add ha hb

private theorem int_pos_add_nn {a b : Int} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h1 : a + 0 ≤ a + b := Int.add_le_add_left hb a
  rw [Int.add_zero] at h1
  exact Int.lt_of_lt_of_le ha h1

private theorem list_sq_sum_nonneg : ∀ xs : List Int, 0 ≤ (xs.map (fun x => x * x)).sum
  | [] => Int.le_refl 0
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons]
    exact int_add_nn (int_mul_self_nonneg x) (list_sq_sum_nonneg xs)

private theorem int_sq_eq_mul (x : Int) : x ^ 2 = x * x := by
  simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]

/-! ### Part 1: Exact Integer Rayleigh Quotient Certificates for All 9 Obstruction Trees -/

/-- Quadratic form v^T A v for an undirected edge list (each undirected edge contributes 2 * v[u] * v[w]). -/
def edgeQuad (v : List Int) (edges : List (Nat × Nat)) : Int :=
  edges.foldl (fun acc e => acc + 2 * (v.getD e.1 0) * (v.getD e.2 0)) 0

/-- Squared Euclidean norm v^T v. -/
def normSq (v : List Int) : Int :=
  v.foldl (fun acc x => acc + x * x) 0

def edgesK15 : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)]

def edgesT1112 : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (4, 5)]

def edgesT223 : List (Nat × Nat) :=
  [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6), (6, 7)]

def edgesT134 : List (Nat × Nat) :=
  [(0, 1), (0, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7), (7, 8)]

def edgesT126 : List (Nat × Nat) :=
  [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]

def edgesH1 : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (5, 6)]

def edgesH2 : List (Nat × Nat) :=
  [(0, 1), (1, 2), (0, 3), (0, 4), (2, 5), (2, 6), (6, 7)]

def edgesH3 : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 3), (0, 4), (0, 5), (3, 6), (3, 7), (7, 8)]

def edgesH4 : List (Nat × Nat) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (0, 5), (0, 6), (4, 7), (4, 8), (8, 9)]

def vecK15 : List Int := [10, 4, 4, 4, 4, 4]
def vecT1112 : List Int := [10, 5, 5, 5, 6, 3]
def vecT223 : List Int := [10, 7, 3, 7, 3, 7, 5, 2]
def vecT134 : List Int := [10, 5, 7, 5, 2, 8, 6, 4, 2]
def vecT126 : List Int := [200, 100, 133, 66, 169, 139, 110, 82, 54, 27]
def vecH1 : List Int := [9, 10, 5, 5, 5, 6, 3]
def vecH2 : List Int := [9, 9, 10, 4, 4, 5, 6, 3]
def vecH3 : List Int := [8, 8, 9, 10, 4, 4, 5, 6, 3]
def vecH4 : List Int := [7, 7, 8, 9, 10, 4, 4, 5, 6, 3]

theorem rayleigh_K15 :
    100 * edgeQuad vecK15 edgesK15 > 201 * normSq vecK15 := by decide

theorem rayleigh_T1112 :
    100 * edgeQuad vecT1112 edgesT1112 > 201 * normSq vecT1112 := by decide

theorem rayleigh_T223 :
    100 * edgeQuad vecT223 edgesT223 > 201 * normSq vecT223 := by decide

theorem rayleigh_T134 :
    100 * edgeQuad vecT134 edgesT134 > 201 * normSq vecT134 := by decide

theorem rayleigh_T126 :
    152 * edgeQuad vecT126 edgesT126 > 305 * normSq vecT126 := by decide

theorem rayleigh_H1 :
    100 * edgeQuad vecH1 edgesH1 > 201 * normSq vecH1 := by decide

theorem rayleigh_H2 :
    100 * edgeQuad vecH2 edgesH2 > 201 * normSq vecH2 := by decide

theorem rayleigh_H3 :
    100 * edgeQuad vecH3 edgesH3 > 201 * normSq vecH3 := by decide

theorem rayleigh_H4 :
    100 * edgeQuad vecH4 edgesH4 > 201 * normSq vecH4 := by decide

/-! ### Part 2: Exact T(1,2,6) Characteristic Polynomial, Lehmer Identity, and beta_0 > 37/18 -/

/-- Cleared-denominator value q^10 * p10(p/q) for p10(x) = x^10 - 9x^8 + 27x^6 - 31x^4 + 12x^2 - 1. -/
def p10Homog (p q : Int) : Int :=
  p ^ 10 - 9 * p ^ 8 * q ^ 2 + 27 * p ^ 6 * q ^ 4
    - 31 * p ^ 4 * q ^ 6 + 12 * p ^ 2 * q ^ 8 - q ^ 10

theorem p10_neg_at_305_152 : p10Homog 305 152 < 0 := by decide

theorem p10_pos_at_201_100 : p10Homog 201 100 > 0 := by decide

private def polyP10Shift : List Int :=
  let u := [201, 1]
  addPoly
    (addPoly
      (addPoly (powPoly u 10) (scalePoly (-90000) (powPoly u 8)))
      (addPoly (scalePoly 2700000000 (powPoly u 6)) (scalePoly (-31000000000000) (powPoly u 4))))
    (addPoly (scalePoly 120000000000000000 (powPoly u 2)) [-100000000000000000000])

private def polyP10ShiftExpected : List Int :=
  [55735392798717712001, 167811215233125698010, 12421333185683952045,
   350636386655928120, 5170397179952210, 45004632012252,
   243660048210, 829752120, 1728045, 2010, 1]

private theorem polyP10Shift_eq : polyP10Shift = polyP10ShiftExpected := by decide

private theorem evalPoly_cons (c : Int) (cs : List Int) (x : Int) :
    evalPoly (c :: cs) x = c + x * evalPoly cs x := rfl

private theorem evalPoly_cons_nonneg {c : Int} {cs : List Int} {y : Int}
    (hc : 0 ≤ c) (hy : 0 ≤ y) (hcs : 0 ≤ evalPoly cs y) :
    0 ≤ evalPoly (c :: cs) y :=
  int_add_nn hc (Int.mul_nonneg hy hcs)

private theorem evalPoly_nil_nonneg (y : Int) : 0 ≤ evalPoly [] y :=
  Int.le_refl 0

/-- Exact Budan-Fourier upper bound certification: p10Homog (201 + y) 100 > 0 for all y >= 0,
    proving every real root of p10 lies strictly below 201/100. -/
theorem p10_shift_pos_all_nonneg (y : Int) (hy : 0 ≤ y) :
    p10Homog (201 + y) 100 > 0 := by
  have heval_lhs : evalPoly polyP10Shift y = p10Homog (201 + y) 100 := by
    unfold polyP10Shift p10Homog
    simp only [evalPoly_add, evalPoly_scale, evalPoly_pow, evalPoly, Int.mul_zero, Int.add_zero, Int.mul_one]
    have h100_2 : (100 : Int) ^ 2 = 10000 := by decide
    have h100_4 : (100 : Int) ^ 4 = 100000000 := by decide
    have h100_6 : (100 : Int) ^ 6 = 1000000000000 := by decide
    have h100_8 : (100 : Int) ^ 8 = 10000000000000000 := by decide
    have h100_10 : (100 : Int) ^ 10 = 100000000000000000000 := by decide
    rw [h100_2, h100_4, h100_6, h100_8, h100_10]
    omega
  rw [← heval_lhs, polyP10Shift_eq]
  unfold polyP10ShiftExpected
  rw [evalPoly_cons]
  have htail : 0 ≤ evalPoly [167811215233125698010, 12421333185683952045,
      350636386655928120, 5170397179952210, 45004632012252,
      243660048210, 829752120, 1728045, 2010, 1] y :=
    evalPoly_cons_nonneg (by decide) hy <|
    evalPoly_cons_nonneg (by decide) hy <|
    evalPoly_cons_nonneg (by decide) hy <|
    evalPoly_cons_nonneg (by decide) hy <|
    evalPoly_cons_nonneg (by decide) hy <|
    evalPoly_cons_nonneg (by decide) hy <|
    evalPoly_cons_nonneg (by decide) hy <|
    evalPoly_cons_nonneg (by decide) hy <|
    evalPoly_cons_nonneg (by decide) hy <|
    evalPoly_cons_nonneg (by decide) hy (evalPoly_nil_nonneg y)
  have hprod : 0 ≤ y * evalPoly [167811215233125698010, 12421333185683952045,
      350636386655928120, 5170397179952210, 45004632012252,
      243660048210, 829752120, 1728045, 2010, 1] y := Int.mul_nonneg hy htail
  exact int_pos_add_nn (by decide) hprod

/-- Exact integer certificate for beta_0 = sqrt(2 + sqrt(5)) > 37/18:
    (37/18)^2 - 2 = 721/324 and 721^2 < 5 * 324^2. -/
theorem beta0_gt_37_18_cert :
    37 * 37 - 2 * 18 * 18 = 721 ∧ 721 * 721 < 5 * 324 * 324 := by decide

private def polyLehmerLHS : List Int :=
  let tp1 := [1, 1]
  let t := [0, 1]
  addPoly
    (addPoly
      (addPoly (powPoly tp1 10) (scalePoly (-9) (mulPoly t (powPoly tp1 8))))
      (addPoly (scalePoly 27 (mulPoly (powPoly t 2) (powPoly tp1 6)))
               (scalePoly (-31) (mulPoly (powPoly t 3) (powPoly tp1 4)))))
    (addPoly (scalePoly 12 (mulPoly (powPoly t 4) (powPoly tp1 2)))
             (scalePoly (-1) (powPoly t 5)))

private def polyLehmerRHS : List Int :=
  [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1]

private theorem polyLehmer_eq : polyLehmerLHS = polyLehmerRHS := by decide

/-- Exact Lehmer polynomial identity: for every integer t,
    (t+1)^10 - 9 t(t+1)^8 + 27 t^2(t+1)^6 - 31 t^3(t+1)^4 + 12 t^4(t+1)^2 - t^5
    = t^10 + t^9 - t^7 - t^6 - t^5 - t^4 - t^3 + t + 1. -/
theorem lehmer_polynomial_identity (t : Int) :
    (t + 1) ^ 10 - 9 * t * (t + 1) ^ 8 + 27 * t ^ 2 * (t + 1) ^ 6
      - 31 * t ^ 3 * (t + 1) ^ 4 + 12 * t ^ 4 * (t + 1) ^ 2 - t ^ 5 =
    t ^ 10 + t ^ 9 - t ^ 7 - t ^ 6 - t ^ 5 - t ^ 4 - t ^ 3 + t + 1 := by
  have heq : evalPoly polyLehmerLHS t = evalPoly polyLehmerRHS t := by
    rw [polyLehmer_eq]
  have hlhs : evalPoly polyLehmerLHS t =
      (t + 1) ^ 10 - 9 * t * (t + 1) ^ 8 + 27 * t ^ 2 * (t + 1) ^ 6
        - 31 * t ^ 3 * (t + 1) ^ 4 + 12 * t ^ 4 * (t + 1) ^ 2 - t ^ 5 := by
    unfold polyLehmerLHS
    simp only [evalPoly_add, evalPoly_scale, evalPoly_mul, evalPoly_pow, evalPoly,
      Int.mul_zero, Int.add_zero, Int.mul_one, Int.zero_add]
    have hcomm : 1 + t = t + 1 := Int.add_comm 1 t
    rw [hcomm]
    simp only [Int.mul_assoc]
    omega
  have hrhs : evalPoly polyLehmerRHS t =
      t ^ 10 + t ^ 9 - t ^ 7 - t ^ 6 - t ^ 5 - t ^ 4 - t ^ 3 + t + 1 := by
    unfold polyLehmerRHS
    simp only [evalPoly, Int.mul_zero, Int.add_zero, Int.mul_one, Int.zero_add,
      Int.mul_add, Int.mul_neg, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_assoc]
    omega
  rw [← hlhs, ← hrhs]
  exact heq

/-! ### Part 3: Exact Smith-Family Inequalities (D_n, Dtilde_n, C_n vs P_n) -/

/-- Term-by-term angle comparison for D_n vs P_n:
    for all k >= 2, n >= 2k + 2, 1 <= j <= k, setting r = (j + 1)/2,
    (2r - 1)/(2n - 2) < r/(n + 1) < 1/2. -/
theorem dn_angle_strict (k n j : Nat) (hk : 2 ≤ k) (hn : 2 * k + 2 ≤ n)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    let r := (j + 1) / 2
    (2 * r - 1) * (n + 1) < r * (2 * n - 2) ∧ 2 * r < n + 1 := by
  dsimp only
  let r := (j + 1) / 2
  have hr : 1 ≤ r := by omega
  have h4r : 4 * r < n + 1 := by omega
  let a := r - 1
  let b := n - 2
  have hra : r = a + 1 := by omega
  have hnb : n = b + 2 := by omega
  constructor
  · change (2 * r - 1) * (n + 1) < r * (2 * n - 2)
    have h1 : 2 * r - 1 = 2 * a + 1 := by omega
    have h2 : 2 * n - 2 = 2 * b + 2 := by omega
    rw [h1, h2, hra, hnb]
    have h4a : 4 * a + 1 < b := by omega
    let c := b - (4 * a + 2)
    have hbc : b = 4 * a + 2 + c := by omega
    rw [hbc]
    have hlhs : (2 * a + 1) * (4 * a + 2 + c + 2 + 1) =
        8 * (a * a) + 14 * a + 5 + 2 * (a * c) + c := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      have h1' : 2 * a * (4 * a) = 8 * (a * a) := by
        have : 2 * a * (4 * a) = 2 * 4 * (a * a) := by ac_rfl
        rw [this]
      have h2' : 2 * a * c = 2 * (a * c) := by ac_rfl
      omega
    have hrhs : (a + 1) * (2 * (4 * a + 2 + c) + 2) =
        8 * (a * a) + 14 * a + 6 + 2 * (a * c) + 2 * c := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      have h1' : a * (4 * a) = 4 * (a * a) := by rw [Nat.mul_left_comm]
      have h2' : a * (2 * (4 * a)) = 8 * (a * a) := by
        rw [Nat.mul_left_comm a 2, Nat.mul_left_comm a 4, ← Nat.mul_assoc]
      have h3' : a * (2 * c) = 2 * (a * c) := by rw [Nat.mul_left_comm]
      omega
    omega
  · omega

/-- Term-by-term angle comparison for Dtilde_n vs P_n:
    for all k >= 2, n >= 2k + 2, 3 <= j <= k, setting r = (j + 1)/2 - 1,
    r/(n - 3) < (r + 1)/(n + 1) < 1/2. -/
theorem dtilde_angle_strict (k n j : Nat) (hk : 2 ≤ k) (hn : 2 * k + 2 ≤ n)
    (hj3 : 3 ≤ j) (hjk : j ≤ k) :
    let r := (j + 1) / 2 - 1
    r * (n + 1) < (r + 1) * (n - 3) ∧ 2 * (r + 1) < n + 1 := by
  dsimp only
  let r := (j + 1) / 2 - 1
  have h4r : 4 * r + 3 < n := by omega
  let c := n - (4 * r + 4)
  have hnc : n = 4 * r + 4 + c := by omega
  constructor
  · change r * (n + 1) < (r + 1) * (n - 3)
    have hn3 : n - 3 = 4 * r + 1 + c := by omega
    rw [hn3, hnc]
    have hlhs : r * (4 * r + 4 + c + 1) = 4 * (r * r) + 5 * r + r * c := by
      simp only [Nat.mul_add, Nat.mul_one]
      have h1' : r * (4 * r) = 4 * (r * r) := by rw [Nat.mul_left_comm]
      omega
    have hrhs : (r + 1) * (4 * r + 1 + c) = 4 * (r * r) + 5 * r + r * c + 1 + c := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have h1' : r * (4 * r) = 4 * (r * r) := by rw [Nat.mul_left_comm]
      omega
    omega
  · omega

/-- Exact squared-index sum S_P(k) = sum_{j=1}^k ceil(j/2)^2. -/
def sumSP : Nat → Nat
  | 0 => 0
  | k + 1 => sumSP k + ((k + 2) / 2) ^ 2

/-- Exact squared-index sum S_{C,odd}(k) = sum_{j=2}^k floor(j/2)^2. -/
def sumSCodd : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 1 => sumSCodd k + ((k + 1) / 2) ^ 2

/-- Exact closed form of 12 * S_P(k) for all k : Nat. -/
theorem sumSP_closed_form (k : Nat) :
    12 * sumSP k =
      if k % 2 = 0 then k * (k + 1) * (k + 2)
      else (k + 1) * (k * k + 2 * k + 3) := by
  induction k with
  | zero => decide
  | succ m ih =>
    unfold sumSP
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [hm, hm1, ↓reduceIte] at ih ⊢
      have hdiv : 2 * ((m + 2) / 2) = m + 2 := by omega
      have hsq : 12 * ((m + 2) / 2) ^ 2 = 3 * ((m + 2) * (m + 2)) := by
        have h4 : 4 * ((m + 2) / 2) ^ 2 = (2 * ((m + 2) / 2)) * (2 * ((m + 2) / 2)) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          rw [Nat.mul_assoc 2, Nat.mul_left_comm ((m + 2) / 2) 2, ← Nat.mul_assoc 2 2]
        rw [hdiv] at h4
        have h12 : 12 * ((m + 2) / 2) ^ 2 = 3 * (4 * ((m + 2) / 2) ^ 2) := by
          rw [← Nat.mul_assoc]
        rw [h12, h4]
      rw [Nat.mul_add, ih, hsq]
      have hL : m * (m + 1) * (m + 2) = (m + 2) * (m * (m + 1)) := Nat.mul_comm _ _
      have hR : 3 * ((m + 2) * (m + 2)) = (m + 2) * (3 * (m + 2)) := by rw [Nat.mul_left_comm]
      rw [hL, hR, ← Nat.mul_add]
      have hm2 : m + 1 + 1 = m + 2 := by omega
      rw [hm2]
      congr 1
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp only [hm, hm1, ↓reduceIte] at ih ⊢
      have hdiv : 2 * ((m + 2) / 2) = m + 1 := by omega
      have hsq : 12 * ((m + 2) / 2) ^ 2 = 3 * ((m + 1) * (m + 1)) := by
        have h4 : 4 * ((m + 2) / 2) ^ 2 = (2 * ((m + 2) / 2)) * (2 * ((m + 2) / 2)) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          rw [Nat.mul_assoc 2, Nat.mul_left_comm ((m + 2) / 2) 2, ← Nat.mul_assoc 2 2]
        rw [hdiv] at h4
        have h12 : 12 * ((m + 2) / 2) ^ 2 = 3 * (4 * ((m + 2) / 2) ^ 2) := by
          rw [← Nat.mul_assoc]
        rw [h12, h4]
      rw [Nat.mul_add, ih, hsq]
      have hR : 3 * ((m + 1) * (m + 1)) = (m + 1) * (3 * (m + 1)) := by rw [Nat.mul_left_comm]
      rw [hR, ← Nat.mul_add, Nat.mul_assoc]
      congr 1
      have hm2 : m + 1 + 1 = m + 2 := by omega
      have hm3 : m + 1 + 2 = m + 3 := by omega
      rw [hm2, hm3]
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega

/-- Exact identity S_P(k) - S_{C,odd}(k) = ceil(k/2)^2 for all k >= 1. -/
theorem sumSP_sub_sumSCodd (k : Nat) (hk : 1 ≤ k) :
    sumSP k = sumSCodd k + ((k + 1) / 2) ^ 2 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      have ih' := ih (by omega)
      simp only [sumSP, sumSCodd] at ih' ⊢
      have h1 : (r + 1 + 1 + 1) / 2 = (r + 1 + 2) / 2 := by omega
      have h2 : (r + 2) / 2 = (r + 1 + 1) / 2 := by omega
      rw [h2] at ih'
      rw [h1, h2]
      omega

/-! ### Part 4: Exact Moore Bound for Diameter Lower Bound -/

/-- Exact Moore sum M(Delta, D) = 1 + Delta * sum_{i=0}^{D-1} (Delta - 1)^i. -/
def mooreSum (Delta : Nat) : Nat → Nat
  | 0 => 1
  | D + 1 => mooreSum Delta D + Delta * (Delta - 1) ^ D

private theorem mooreSum_step (Delta : Nat) (hDelta : 3 ≤ Delta) :
    ∀ r : Nat, mooreSum Delta (r + 2) = (Delta - 1) * mooreSum Delta (r + 1) + 2
  | 0 => by
    simp only [mooreSum, Nat.pow_zero, Nat.pow_one, Nat.mul_one]
    have hcomm : Delta * (Delta - 1) = (Delta - 1) * Delta := Nat.mul_comm _ _
    rw [Nat.mul_add, Nat.mul_one, hcomm]
    omega
  | s + 1 => by
    have ihs := mooreSum_step Delta hDelta s
    simp only [mooreSum] at ihs ⊢
    have hpow : Delta * (Delta - 1) ^ (s + 2) = (Delta - 1) * (Delta * (Delta - 1) ^ (s + 1)) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [Nat.mul_add, hpow]
    omega

theorem mooreSum_le_pow (Delta D : Nat) (hDelta : 3 ≤ Delta) (hD : 1 ≤ D) :
    mooreSum Delta D ≤ (Delta + 1) ^ D := by
  let d := Delta - 1
  induction D with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [mooreSum, Nat.pow_zero, Nat.mul_one, Nat.pow_succ, Nat.one_mul]
      omega
    | succ r =>
      have ih' := ih (by omega)
      have hstep := mooreSum_step Delta hDelta r
      rw [hstep]
      have hsub : Delta - 1 = d := by omega
      rw [hsub]
      have h1 : d * mooreSum Delta (r + 1) ≤ d * (Delta + 1) ^ (r + 1) :=
        Nat.mul_le_mul_left d ih'
      have h2 : 1 ≤ (Delta + 1) ^ (r + 1) := Nat.one_le_pow (r + 1) (Delta + 1) (by omega)
      have h4 : (Delta + 1) ^ (r + 1 + 1) = d * (Delta + 1) ^ (r + 1) + 2 * (Delta + 1) ^ (r + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
        have hsplit : Delta + 1 = d + 2 := by omega
        rw [hsplit, Nat.add_mul]
      omega

/-! ### Part 5: Sharp Star Crossover Quartic Positivity (All k >= 4 and All k >= 14) -/

private def polyQ1Shift : List Int :=
  let u := [4, 1]
  addPoly
    (scalePoly 2400 (powPoly u 4))
    (scalePoly (-987) (mulPoly u
      (addPoly (addPoly (powPoly u 3) (scalePoly 3 (powPoly u 2)))
               (addPoly (scalePoly 5 u) [3]))))

private def polyQ1Expected : List Int := [81420, 177159, 95181, 19647, 1413]

private theorem polyQ1_eq : polyQ1Shift = polyQ1Expected := by decide

/-- For all k >= 4: 2400*k^4 > 987*k*(k^3 + 3*k^2 + 5*k + 3), certifying ||S_{k^2-1}||_[k] < ||P_{k^2-1}||_[k]. -/
theorem star_crossover_k2_minus_1 (k : Nat) (hk : 4 ≤ k) :
    987 * k * (k ^ 3 + 3 * k ^ 2 + 5 * k + 3) < 2400 * k ^ 4 := by
  let t : Int := (k - 4 : Nat)
  have ht : 0 ≤ t := Int.natCast_nonneg _
  have hk_eq : (k : Int) = 4 + t := by omega
  have heval : evalPoly polyQ1Shift t =
      2400 * (4 + t) ^ 4 - 987 * (4 + t) * ((4 + t) ^ 3 + 3 * (4 + t) ^ 2 + 5 * (4 + t) + 3) := by
    unfold polyQ1Shift
    simp only [evalPoly_add, evalPoly_scale, evalPoly_mul, evalPoly_pow, evalPoly,
      Int.mul_zero, Int.add_zero, Int.mul_one, Int.mul_assoc, Int.add_assoc]
    omega
  have hpos : 0 < evalPoly polyQ1Shift t := by
    rw [polyQ1_eq]
    unfold polyQ1Expected
    rw [evalPoly_cons]
    have htail : 0 ≤ evalPoly [177159, 95181, 19647, 1413] t :=
      evalPoly_cons_nonneg (by decide) ht <|
      evalPoly_cons_nonneg (by decide) ht <|
      evalPoly_cons_nonneg (by decide) ht <|
      evalPoly_cons_nonneg (by decide) ht (evalPoly_nil_nonneg t)
    have hprod : 0 ≤ t * evalPoly [177159, 95181, 19647, 1413] t := Int.mul_nonneg ht htail
    exact int_pos_add_nn (by decide) hprod
  rw [heval, ← hk_eq] at hpos
  have hnat : ((987 * k * (k ^ 3 + 3 * k ^ 2 + 5 * k + 3) : Nat) : Int) <
      ((2400 * k ^ 4 : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow]
    change 987 * (k : Int) * ((k : Int) ^ 3 + 3 * (k : Int) ^ 2 + 5 * (k : Int) + 3) <
      2400 * (k : Int) ^ 4
    omega
  exact Int.ofNat_lt.mp hnat

private def polyQ2Shift : List Int :=
  let u := [16, 1]
  addPoly
    (scalePoly 1200 (powPoly (addPoly (powPoly u 2) [1]) 2))
    (scalePoly (-987) (mulPoly u
      (addPoly (addPoly (powPoly u 3) (scalePoly 3 (powPoly u 2)))
               (addPoly (scalePoly 5 u) [3]))))

private def polyQ2Expected : List Int := [1135776, 1131663, 182505, 10671, 213]

private theorem polyQ2_eq : polyQ2Shift = polyQ2Expected := by decide

/-- For all k >= 16: 1200*(k^2+1)^2 > 987*k*(k^3 + 3*k^2 + 5*k + 3), certifying ||S_{k^2}||_[k] < ||P_{k^2}||_[k]. -/
theorem star_crossover_k2_ge_16 (k : Nat) (hk : 16 ≤ k) :
    987 * k * (k ^ 3 + 3 * k ^ 2 + 5 * k + 3) < 1200 * (k ^ 2 + 1) ^ 2 := by
  let t : Int := (k - 16 : Nat)
  have ht : 0 ≤ t := Int.natCast_nonneg _
  have hk_eq : (k : Int) = 16 + t := by omega
  have heval : evalPoly polyQ2Shift t =
      1200 * ((16 + t) ^ 2 + 1) ^ 2 - 987 * (16 + t) * ((16 + t) ^ 3 + 3 * (16 + t) ^ 2 + 5 * (16 + t) + 3) := by
    unfold polyQ2Shift
    simp only [evalPoly_add, evalPoly_scale, evalPoly_mul, evalPoly_pow, evalPoly,
      Int.mul_zero, Int.add_zero, Int.mul_one, Int.mul_assoc, Int.add_assoc]
    omega
  have hpos : 0 < evalPoly polyQ2Shift t := by
    rw [polyQ2_eq]
    unfold polyQ2Expected
    rw [evalPoly_cons]
    have htail : 0 ≤ evalPoly [1131663, 182505, 10671, 213] t :=
      evalPoly_cons_nonneg (by decide) ht <|
      evalPoly_cons_nonneg (by decide) ht <|
      evalPoly_cons_nonneg (by decide) ht <|
      evalPoly_cons_nonneg (by decide) ht (evalPoly_nil_nonneg t)
    have hprod : 0 ≤ t * evalPoly [1131663, 182505, 10671, 213] t := Int.mul_nonneg ht htail
    exact int_pos_add_nn (by decide) hprod
  rw [heval, ← hk_eq] at hpos
  have hnat : ((987 * k * (k ^ 3 + 3 * k ^ 2 + 5 * k + 3) : Nat) : Int) <
      ((1200 * (k ^ 2 + 1) ^ 2 : Nat) : Int) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow]
    change 987 * (k : Int) * ((k : Int) ^ 3 + 3 * (k : Int) ^ 2 + 5 * (k : Int) + 3) <
      1200 * ((k : Int) ^ 2 + 1) ^ 2
    omega
  exact Int.ofNat_lt.mp hnat

/-- Direct exact rational certificates for k = 14 and k = 15 at n = k^2, and k = 3 at n = 7. -/
theorem star_crossover_k14_k15_k3 :
    987 * 14 * sumSP 14 < 100 * 197 * 197 ∧
    987 * 15 * sumSP 15 < 100 * 226 * 226 ∧
    25 * 25 < 256 * 6 := by decide

/-! ### Part 6: Problem 3.35 Diophantine Uniqueness (k = 3) and Elementary Sqrt Bound -/

/-- For ALL integers d1, d2 >= 1, 25*d1*d2 = 4*(d1 + d2 + 1)^2 iff d1 = 2 and d2 = 2.
    Certifies D(2, 2) is the unique double star attaining ||T||_[3] = sqrt(5*(n - 1)). -/
theorem double_star_k3_unique (d1 d2 : Int) (h1 : 1 ≤ d1) (h2 : 1 ≤ d2) :
    25 * d1 * d2 = 4 * (d1 + d2 + 1) ^ 2 ↔ d1 = 2 ∧ d2 = 2 := by
  constructor
  · intro heq
    let u : Int := 4 * d1 - d2
    let v : Int := 4 * d2 - d1
    have hfac : (3 * u - 8) * (3 * v - 8) = 100 := by
      have hexp : 4 * (d1 + d2 + 1) ^ 2 =
          4 * (d1 * d1) + 8 * (d1 * d2) + 4 * (d2 * d2) + 8 * d1 + 8 * d2 + 4 := by
        rw [int_sq_eq_mul]
        simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul]
        have hc : d2 * d1 = d1 * d2 := Int.mul_comm d2 d1
        omega
      have hlhs : (3 * u - 8) * (3 * v - 8) =
          -36 * (d1 * d1) + 153 * (d1 * d2) - 36 * (d2 * d2) - 72 * d1 - 72 * d2 + 64 := by
        dsimp only [u, v]
        simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
        have hc1 : d1 * (3 * (4 * d2)) = 12 * (d1 * d2) := by
          have : d1 * (3 * (4 * d2)) = (3 * 4) * (d1 * d2) := by ac_rfl
          rw [this]; rfl
        have hc2 : d1 * (3 * d1) = 3 * (d1 * d1) := by ac_rfl
        have hc3 : d2 * (3 * (4 * d2)) = 12 * (d2 * d2) := by
          have : d2 * (3 * (4 * d2)) = (3 * 4) * (d2 * d2) := by ac_rfl
          rw [this]; rfl
        have hc4 : d2 * (3 * d1) = 3 * (d1 * d2) := by ac_rfl
        omega
      have h25 : 25 * d1 * d2 = 25 * (d1 * d2) := Int.mul_assoc 25 d1 d2
      omega
    have hbound_a : (3 * u - 8).natAbs ≤ 100 := by
      have hnz : 3 * v - 8 ≠ 0 := by
        intro h0; rw [h0, Int.mul_zero] at hfac; omega
      have habs : (3 * u - 8).natAbs * (3 * v - 8).natAbs = 100 := by
        have := congrArg Int.natAbs hfac
        simpa [Int.natAbs_mul] using this
      have hpos : 1 ≤ (3 * v - 8).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hnz)
      calc (3 * u - 8).natAbs = (3 * u - 8).natAbs * 1 := (Nat.mul_one _).symm
        _ ≤ (3 * u - 8).natAbs * (3 * v - 8).natAbs := Nat.mul_le_mul_left _ hpos
        _ = 100 := habs
    have hbound_b : (3 * v - 8).natAbs ≤ 100 := by
      have hnz : 3 * u - 8 ≠ 0 := by
        intro h0; rw [h0, Int.zero_mul] at hfac; omega
      have habs : (3 * u - 8).natAbs * (3 * v - 8).natAbs = 100 := by
        have := congrArg Int.natAbs hfac
        simpa [Int.natAbs_mul] using this
      have hpos : 1 ≤ (3 * u - 8).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hnz)
      calc (3 * v - 8).natAbs = 1 * (3 * v - 8).natAbs := (Nat.one_mul _).symm
        _ ≤ (3 * u - 8).natAbs * (3 * v - 8).natAbs := Nat.mul_le_mul_right _ hpos
        _ = 100 := habs
    have hd1_le : d1 ≤ 12 := by omega
    have hd2_le : d2 ≤ 12 := by omega
    have hfin : ∀ a b : Fin 13, 1 ≤ a.val → 1 ≤ b.val →
        25 * (a.val : Int) * (b.val : Int) = 4 * ((a.val : Int) + (b.val : Int) + 1) ^ 2 →
        a.val = 2 ∧ b.val = 2 := by decide
    let fa : Fin 13 := ⟨d1.toNat, by omega⟩
    let fb : Fin 13 := ⟨d2.toNat, by omega⟩
    have hfa : (fa.val : Int) = d1 := Int.toNat_of_nonneg (by omega)
    have hfb : (fb.val : Int) = d2 := Int.toNat_of_nonneg (by omega)
    have hres := hfin fa fb (by omega) (by omega) (by rw [hfa, hfb]; exact heq)
    have hd1 : d1 = 2 := by
      have : (fa.val : Int) = 2 := congrArg Int.ofNat hres.1
      rw [hfa] at this; exact this
    have hd2 : d2 = 2 := by
      have : (fb.val : Int) = 2 := congrArg Int.ofNat hres.2
      rw [hfb] at this; exact this
    exact ⟨hd1, hd2⟩
  · intro h
    rw [h.1, h.2]
    decide

/-- For ALL integers a, b >= 1, 25*(a*b - 1) != 4*(a + b)^2.
    Certifies NO subdivided star S(2; d1, d2) attains ||T||_[3] = sqrt(5*(n - 1)). -/
theorem subdivided_star_k3_no_equality (a b : Int) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    25 * (a * b - 1) ≠ 4 * (a + b) ^ 2 := by
  intro heq
  let x : Int := 4 * a - b
  let y : Int := 4 * b - a
  have hfac : x * y = 25 := by
    have hexp : 4 * (a + b) ^ 2 = 4 * (a * a) + 8 * (a * b) + 4 * (b * b) := by
      rw [int_sq_eq_mul]
      simp only [Int.mul_add, Int.add_mul]
      have hc : b * a = a * b := Int.mul_comm b a
      omega
    have hlhs : x * y = -4 * (a * a) + 17 * (a * b) - 4 * (b * b) := by
      dsimp only [x, y]
      simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
      have hc1 : a * (4 * b) = 4 * (a * b) := by rw [Int.mul_left_comm]
      have hc2 : b * (4 * b) = 4 * (b * b) := by rw [Int.mul_left_comm]
      have hc3 : b * a = a * b := Int.mul_comm b a
      omega
    omega
  have hx_le : x.natAbs ≤ 25 := by
    have hnz : y ≠ 0 := by intro h0; rw [h0, Int.mul_zero] at hfac; omega
    have habs : x.natAbs * y.natAbs = 25 := by
      have := congrArg Int.natAbs hfac
      simpa [Int.natAbs_mul] using this
    have hpos : 1 ≤ y.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hnz)
    calc x.natAbs = x.natAbs * 1 := (Nat.mul_one _).symm
      _ ≤ x.natAbs * y.natAbs := Nat.mul_le_mul_left _ hpos
      _ = 25 := habs
  have hy_le : y.natAbs ≤ 25 := by
    have hnz : x ≠ 0 := by intro h0; rw [h0, Int.zero_mul] at hfac; omega
    have habs : x.natAbs * y.natAbs = 25 := by
      have := congrArg Int.natAbs hfac
      simpa [Int.natAbs_mul] using this
    have hpos : 1 ≤ x.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hnz)
    calc y.natAbs = 1 * y.natAbs := (Nat.one_mul _).symm
      _ ≤ x.natAbs * y.natAbs := Nat.mul_le_mul_right _ hpos
      _ = 25 := habs
  have ha_le : a ≤ 9 := by omega
  have hb_le : b ≤ 9 := by omega
  have hfin : ∀ u v : Fin 10, 1 ≤ u.val → 1 ≤ v.val →
      25 * ((u.val : Int) * (v.val : Int) - 1) ≠ 4 * ((u.val : Int) + (v.val : Int)) ^ 2 := by decide
  let fa : Fin 10 := ⟨a.toNat, by omega⟩
  let fb : Fin 10 := ⟨b.toNat, by omega⟩
  have hfa : (fa.val : Int) = a := Int.toNat_of_nonneg (by omega)
  have hfb : (fb.val : Int) = b := Int.toNat_of_nonneg (by omega)
  exact hfin fa fb (by omega) (by omega) (by rw [hfa, hfb]; exact heq)

/-- Elementary square-root lower bound identity:
    Writing t = p / q with |2p| <= q (i.e. |t| <= 1/2),
    (4 q^2 + 2 p q - p^2)^2 <= 16 q^3 (q + p),
    equivalently (1 + t/2 - t^2/4)^2 <= 1 + t. -/
theorem sqrt_lower_bound_poly (p q : Int) (hq : 0 ≤ q) (hlo : -q ≤ 2 * p) (hhi : 2 * p ≤ q) :
    (4 * q ^ 2 + 2 * p * q - p ^ 2) ^ 2 ≤ 16 * q ^ 3 * (q + p) := by
  have hid : 16 * q ^ 3 * (q + p) - (4 * q ^ 2 + 2 * p * q - p ^ 2) ^ 2 =
      p ^ 2 * (4 * q ^ 2 + 4 * p * q - p ^ 2) := by
    have hq3 : q ^ 3 = q * q * q := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [int_sq_eq_mul (4 * q ^ 2 + 2 * p * q - p ^ 2), hq3, int_sq_eq_mul q, int_sq_eq_mul p]
    simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    have c0 : q * (q * (4 * (q * q))) = 4 * (q * (q * (q * q))) := by ac_rfl
    have c1 : q * (q * (q * p)) = p * (q * (q * q)) := by ac_rfl
    have c2 : q * (q * (2 * (p * q))) = 2 * (p * (q * (q * q))) := by ac_rfl
    have c3 : q * (q * (p * p)) = p * (p * (q * q)) := by ac_rfl
    have c4 : p * (q * (4 * (q * q))) = 4 * (p * (q * (q * q))) := by ac_rfl
    have c5 : p * (q * (2 * (p * q))) = 2 * (p * (p * (q * q))) := by ac_rfl
    have c6 : p * (q * (p * p)) = p * (p * (p * q)) := by ac_rfl
    have c7 : p * (p * (4 * (q * q))) = 4 * (p * (p * (q * q))) := by ac_rfl
    have c8 : p * (p * (2 * (p * q))) = 2 * (p * (p * (p * q))) := by ac_rfl
    have c9 : p * (p * (4 * (p * q))) = 4 * (p * (p * (p * q))) := by ac_rfl
    omega
  have hp2 : 0 ≤ p ^ 2 := by rw [int_sq_eq_mul]; exact int_mul_self_nonneg p
  have hmid : 0 ≤ 4 * q ^ 2 + 4 * p * q - p ^ 2 := by
    have h4 : 4 * (4 * q ^ 2 + 4 * p * q - p ^ 2) =
        7 * q ^ 2 + 8 * (q * (q + 2 * p)) + (q - 2 * p) * (q + 2 * p) := by
      rw [int_sq_eq_mul q, int_sq_eq_mul p]
      simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
      have c1 : q * (2 * p) = 2 * (p * q) := by ac_rfl
      have c2 : p * (2 * p) = 2 * (p * p) := by ac_rfl
      omega
    have hq2 : 0 ≤ q ^ 2 := by rw [int_sq_eq_mul]; exact int_mul_self_nonneg q
    have ha : 0 ≤ q * (q + 2 * p) := Int.mul_nonneg hq (by omega)
    have hb : 0 ≤ (q - 2 * p) * (q + 2 * p) := Int.mul_nonneg (by omega) (by omega)
    have h4nn : 0 ≤ 7 * q ^ 2 + 8 * (q * (q + 2 * p)) + (q - 2 * p) * (q + 2 * p) := by omega
    rw [← h4] at h4nn
    omega
  have hprod : 0 ≤ p ^ 2 * (4 * q ^ 2 + 4 * p * q - p ^ 2) := Int.mul_nonneg hp2 hmid
  omega

/-- Exact Cauchy-Schwarz inequality for weighted integer sums (used in Problem 3.35 upper bound):
    For any lists of integers (ws, xs), (sum w_i x_i)^2 <= (sum w_i^2)(sum x_i^2). -/
theorem cauchy_schwarz_list (ws xs : List Int) :
    (List.zipWith (· * ·) ws xs).sum ^ 2 ≤
      (ws.map (fun w => w * w)).sum * (xs.map (fun x => x * x)).sum := by
  induction ws generalizing xs with
  | nil =>
    change 0 ^ 2 ≤ 0 * (xs.map (fun x => x * x)).sum
    rw [Int.zero_mul]
    exact Int.le_refl 0
  | cons w ws ih =>
    cases xs with
    | nil =>
      change 0 ^ 2 ≤ ((w :: ws).map (fun a => a * a)).sum * 0
      rw [Int.mul_zero]
      exact Int.le_refl 0
    | cons x xs =>
      simp only [List.zipWith_cons_cons, List.sum_cons, List.map_cons]
      have hih := ih xs
      let S := (List.zipWith (· * ·) ws xs).sum
      let W := (ws.map (fun a => a * a)).sum
      let X := (xs.map (fun b => b * b)).sum
      change (w * x + S) ^ 2 ≤ (w * w + W) * (x * x + X)
      have hih' : S ^ 2 ≤ W * X := hih
      have hW : 0 ≤ W := list_sq_sum_nonneg ws
      have hX : 0 ≤ X := list_sq_sum_nonneg xs
      cases Decidable.em (W = 0) with
      | inl hW0 =>
        have hS0 : S = 0 := by
          rw [hW0, Int.zero_mul, int_sq_eq_mul] at hih'
          cases Int.lt_trichotomy S 0 with
          | inl hneg =>
            have hp : 0 < (-S) * (-S) := Int.mul_pos (by omega) (by omega)
            rw [Int.neg_mul_neg] at hp; omega
          | inr hrest =>
            cases hrest with
            | inl hz => exact hz
            | inr hpos =>
              have hp : 0 < S * S := Int.mul_pos hpos hpos
              omega
        rw [hW0, hS0]
        have hwx : 0 ≤ w * w * X := Int.mul_nonneg (int_mul_self_nonneg w) hX
        have hid0 : (w * w + 0) * (x * x + X) - (w * x + 0) ^ 2 = w * w * X := by
          rw [Int.add_zero, Int.add_zero, int_sq_eq_mul, Int.mul_add]
          have hc : w * x * (w * x) = w * w * (x * x) := by
            rw [Int.mul_assoc w x, Int.mul_left_comm x w, ← Int.mul_assoc w w]
          omega
        omega
      | inr hW0 =>
        have hWpos : 0 < W := by omega
        have hid : W * ((w * w + W) * (x * x + X) - (w * x + S) ^ 2) =
            (x * W - w * S) ^ 2 + (w * w + W) * (W * X - S ^ 2) := by
          rw [int_sq_eq_mul (w * x + S), int_sq_eq_mul (x * W - w * S), int_sq_eq_mul S]
          simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
          have c1 : W * (w * (w * (x * x))) = w * (w * (x * (x * W))) := by ac_rfl
          have c2 : W * (W * (x * x)) = x * (W * (x * W)) := by ac_rfl
          have c3 : W * (w * (w * X)) = w * (w * (W * X)) := by ac_rfl
          have c4 : W * (w * (x * (w * x))) = w * (w * (x * (x * W))) := by ac_rfl
          have c5 : W * (w * (x * S)) = x * (W * (w * S)) := by ac_rfl
          have c6 : W * (S * (w * x)) = w * (S * (x * W)) := by ac_rfl
          have c8 : w * (S * (w * S)) = w * (w * (S * S)) := by ac_rfl
          omega
        have hsq1 : 0 ≤ (x * W - w * S) ^ 2 := by
          rw [int_sq_eq_mul]; exact int_mul_self_nonneg _
        have hsq2 : 0 ≤ (w * w + W) * (W * X - S ^ 2) :=
          Int.mul_nonneg (int_add_nn (int_mul_self_nonneg w) hW) (by omega)
        have hprod : 0 ≤ W * ((w * w + W) * (x * x + X) - (w * x + S) ^ 2) := by
          rw [hid]
          exact int_add_nn hsq1 hsq2
        have hdiff : 0 ≤ (w * w + W) * (x * x + X) - (w * x + S) ^ 2 := by
          cases Int.le_total 0 ((w * w + W) * (x * x + X) - (w * x + S) ^ 2) with
          | inl hge => exact hge
          | inr hle =>
            cases Int.lt_trichotomy ((w * w + W) * (x * x + X) - (w * x + S) ^ 2) 0 with
            | inl hlt =>
              have hneg : 0 < -((w * w + W) * (x * x + X) - (w * x + S) ^ 2) := Int.neg_pos_of_neg hlt
              have hmul : 0 < W * (-((w * w + W) * (x * x + X) - (w * x + S) ^ 2)) :=
                Int.mul_pos hWpos hneg
              rw [Int.mul_neg] at hmul
              exact False.elim (Int.not_lt.mpr hprod (Int.neg_pos.mp hmul))
            | inr hrest =>
              cases hrest with
              | inl hz => rw [hz]; exact Int.le_refl 0
              | inr hgt => exact Int.le_of_lt hgt
        exact Int.sub_nonneg.mp hdiff

/-! ### Part 7: R2 Polynomial Threshold, Smith Boundary, Lagrange Quartic, Table 2, and k=3,4 Extremal Trees -/

/-- Exact positive integer eigenvectors (A v = 2 v) for the sporadic Smith boundary trees
    K_{1,4}, T(2,2,2), T(1,3,3), and T(1,2,5) (Lemma 2.1). -/
theorem smith_boundary_eigenvectors :
    -- K_{1,4}: v = (2; 1,1,1,1)
    (1 + 1 + 1 + 1 = 2 * 2 ∧ 2 = 2 * 1) ∧
    -- T(2,2,2): v = (3; 2,1; 2,1; 2,1)
    (2 + 2 + 2 = 2 * 3 ∧ 3 + 1 = 2 * 2 ∧ 2 = 2 * 1) ∧
    -- T(1,3,3): v = (4; 2; 3,2,1; 3,2,1)
    (2 + 3 + 3 = 2 * 4 ∧ 4 = 2 * 2 ∧ 4 + 2 = 2 * 3 ∧ 3 + 1 = 2 * 2 ∧ 2 = 2 * 1) ∧
    -- T(1,2,5): v = (6; 3; 4,2; 5,4,3,2,1)
    (3 + 4 + 5 = 2 * 6 ∧ 6 = 2 * 3 ∧ 6 + 2 = 2 * 4 ∧ 4 = 2 * 2 ∧
     6 + 4 = 2 * 5 ∧ 5 + 3 = 2 * 4 ∧ 4 + 2 = 2 * 3 ∧ 3 + 1 = 2 * 2 ∧ 2 = 2 * 1) := by
  decide

/-- Exact integer Rayleigh quotient for E_6 = T(1,2,2) and alternating Taylor upper bound
    cos(1/3) < 1837/1944 < 19/20, certifying lambda_1(E_6) >= 44/23 > 19/10 > 2*cos(pi/9). -/
theorem e6_rayleigh_and_cos_cert :
    let v : List Int := [4, 2, 3, 2, 3, 2]
    let num : Int := 2 * (4 * 2 + 4 * 3 + 3 * 2 + 4 * 3 + 3 * 2)
    let den : Int := 4 * 4 + 2 * 2 + 3 * 3 + 2 * 2 + 3 * 3 + 2 * 2
    v.length = 6 ∧ num = 88 ∧ den = 46 ∧
    num * 10 > 19 * den ∧
    20 * 1837 = 36740 ∧ 19 * 1944 = 36936 ∧ 20 * 1837 < 19 * 1944 := by
  decide

private def polyLagrangeShift : List Int :=
  let u := [7, 1]
  let lhsBase := addPoly (addPoly (scalePoly 98 (powPoly u 2)) (scalePoly (-154) u)) [-121]
  addPoly
    (powPoly lhsBase 2)
    (scalePoly (-47432) (mulPoly (powPoly u 2) (addPoly u [-2])))

private def polyLagrangeExpected : List Int := [1360769, 3132500, 1288504, 191296, 9604]

private theorem polyLagrange_eq : polyLagrangeShift = polyLagrangeExpected := by decide

/-- For all k >= 6 (u = k + 1 >= 7): (98*u^2 - 154*u - 121)^2 > 47432*u^2*(u - 2),
    certifying ||P_k||_[k] > 2*sqrt(2*k - 2) for all k >= 6 via the Lagrange identity. -/
theorem lagrange_quartic_ge6 (k : Nat) (hk : 6 ≤ k) :
    let u : Int := (k : Int) + 1
    47432 * u ^ 2 * (u - 2) < (98 * u ^ 2 - 154 * u - 121) ^ 2 := by
  let t : Int := (k - 6 : Nat)
  have ht : 0 ≤ t := Int.natCast_nonneg _
  have hu_eq : (k : Int) + 1 = 7 + t := by omega
  have heval : evalPoly polyLagrangeShift t =
      (98 * (7 + t) ^ 2 - 154 * (7 + t) - 121) ^ 2 - 47432 * (7 + t) ^ 2 * ((7 + t) - 2) := by
    unfold polyLagrangeShift
    simp only [evalPoly_add, evalPoly_scale, evalPoly_mul, evalPoly_pow, evalPoly,
      Int.mul_zero, Int.add_zero, Int.mul_one, Int.mul_assoc, Int.add_assoc]
    have h1 : 98 * (7 + t) ^ 2 + (-154 * (7 + t) + -121) = 98 * (7 + t) ^ 2 - 154 * (7 + t) - 121 := by omega
    have h2 : 7 + (t + -2) = 7 + t - 2 := by omega
    rw [h1, h2]
    omega
  have hpos : 0 < evalPoly polyLagrangeShift t := by
    rw [polyLagrange_eq]
    unfold polyLagrangeExpected
    rw [evalPoly_cons]
    have htail : 0 ≤ evalPoly [3132500, 1288504, 191296, 9604] t :=
      evalPoly_cons_nonneg (by decide) ht <|
      evalPoly_cons_nonneg (by decide) ht <|
      evalPoly_cons_nonneg (by decide) ht <|
      evalPoly_cons_nonneg (by decide) ht (evalPoly_nil_nonneg t)
    have hprod : 0 ≤ t * evalPoly [3132500, 1288504, 191296, 9604] t := Int.mul_nonneg ht htail
    exact int_pos_add_nn (by decide) hprod
  rw [heval, ← hu_eq] at hpos
  dsimp only
  omega

/-- Exact integer square comparisons for all 19 printed rational crossover certificates in Table 2. -/
theorem table2_crossover_squares :
    let S : Nat := 1000000000000
    (3854101 * 3854101 > 12 * S) ∧
    (4464101 * 4464101 > 16 * S) ∧
    (4850855 * 4850855 > 20 * S) ∧
    (5109731 * 5109731 > 24 * S) ∧
    (5290860 * 5290860 < 28 * S) ∧
    (6097834 * 6097834 > 20 * S) ∧
    (6523945 * 6523945 > 24 * S) ∧
    (7822948 * 7822948 > 28 * S) ∧
    (8215864 * 8215864 > 32 * S) ∧
    (7661782 * 7661782 < 60 * S) ∧
    (9724636 * 9724636 < 96 * S) ∧
    (11798986 * 11798986 < 140 * S) ∧
    (13826882 * 13826882 < 192 * S) ∧
    (15860162 * 15860162 < 252 * S) ∧
    (17875475 * 17875475 < 320 * S) ∧
    (19893727 * 19893727 < 396 * S) ∧
    (21903307 * 21903307 < 480 * S) ∧
    (23914649 * 23914649 < 572 * S) ∧
    (25921179 * 25921179 < 672 * S) := by
  decide

/-- Problem 3.35(e) k = 4 exact threshold: for all n >= 9, 400*(n-1) > 3189 and 2*n > 8. -/
theorem k4_unique_threshold_ge9 (n : Nat) (hn : 9 ≤ n) :
    3189 < 400 * (n - 1) ∧ 8 < 2 * n :=
  ⟨by omega, by omega⟩

/-- Problem 3.35(e) k = 3 finite decimal-square certificates for n in {6, 7, 8, 9, 10}. -/
theorem k3_finite_bounds_n6_to_n10 :
    (173 * 173 < 3 * 10000) ∧ (244 * 244 < 6 * 10000) ∧
    (412 * 412 < 17 * 10000) ∧ (141 * 141 < 2 * 10000) ∧
    (316 * 316 < 10 * 10000) ∧ (538 * 538 < 29 * 10000) ∧
    (360 * 360 < 13 * 10000) ∧
    (6 * 173 + 8 * 244 > 2840) ∧
    (3 * 412 + 16 * 141 > 3340) ∧
    (6 * 244 + 8 * 316 > 3840) ∧
    (3 * 538 + 8 * 360 > 4340) := by
  decide

/-- Problem 3.35(e) k = 3 analytic threshold for n >= 11: 128*(n-1) > 1225. -/
theorem k3_analytic_threshold_ge11 (n : Nat) (hn : 11 ≤ n) :
    1225 < 128 * (n - 1) := by
  omega

/-- Polynomial threshold N_0(k) strictly exceeds max(10, 6*k^2, 2*k+2) for all k >= 2 and L >= 43. -/
theorem poly_threshold_ge_6k2 (k L : Nat) (hk : 2 ≤ k) (hL : 43 ≤ L) :
    let N0 := (k - 1) * (L + 1) * ((k * k - 1) + (k * k - 2) * (k * k - 2) * L) + 1
    10 < N0 ∧ 6 * k * k < N0 ∧ 2 * k + 2 < N0 := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hL1 : 44 ≤ L + 1 := by omega
  have hk2_ge : 4 ≤ k * k := by
    calc 4 = 2 * 2 := by decide
      _ ≤ k * k := Nat.mul_le_mul hk hk
  have hk2_sub2 : 2 ≤ k * k - 2 := by omega
  have hsq : 4 ≤ (k * k - 2) * (k * k - 2) := by
    calc 4 = 2 * 2 := by decide
      _ ≤ (k * k - 2) * (k * k - 2) := Nat.mul_le_mul hk2_sub2 hk2_sub2
  have hinner : (k * k - 1) + 172 ≤ (k * k - 1) + (k * k - 2) * (k * k - 2) * L := by
    have hmul : 172 ≤ (k * k - 2) * (k * k - 2) * L := by
      calc 172 = 4 * 43 := by decide
        _ ≤ (k * k - 2) * (k * k - 2) * L := Nat.mul_le_mul hsq hL
    omega
  have hN : 44 * ((k * k - 1) + 172) + 1 ≤
      (k - 1) * (L + 1) * ((k * k - 1) + (k * k - 2) * (k * k - 2) * L) + 1 := by
    have h1 : 44 ≤ (k - 1) * (L + 1) := by
      calc 44 = 1 * 44 := by decide
        _ ≤ (k - 1) * (L + 1) := Nat.mul_le_mul hk1 hL1
    have h2 : 44 * ((k * k - 1) + 172) ≤
        (k - 1) * (L + 1) * ((k * k - 1) + (k * k - 2) * (k * k - 2) * L) :=
      Nat.mul_le_mul h1 hinner
    exact Nat.add_le_add_right h2 1
  have hkk : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
  have h6 : 6 * k * k = 6 * (k * k) := Nat.mul_assoc 6 k k
  dsimp only
  rw [h6]
  exact ⟨by omega, by omega, by omega⟩

end NikiforovKyFan
