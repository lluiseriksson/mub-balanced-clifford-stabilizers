/-
  Exact finite-field and character-sum certificate theorems (pure kernel reduction,
  Init-only, Lean 4.36.0).
  Author: Lluis Eriksson
-/

namespace MubBalanced.FiniteFieldCerts

/-- Structural modular exponentiation a^e mod m (no termination_by needed). -/
def modPow (a : Nat) : Nat -> Nat -> Nat
  | 0, _ => 1
  | e + 1, m => ((a % m) * modPow a e m) % m

/-- Legendre symbol mod odd prime p. -/
def leg (a p : Nat) : Int :=
  let r := a % p
  if r == 0 then 0
  else if modPow r ((p - 1) / 2) p == 1 then 1 else -1

/-- Jacobsthal sum S(0) = sum_{x=1}^{p-1} leg(x^2 + 1, p). -/
def jacobsthalSum (p : Nat) : Int :=
  (List.range (p - 1)).foldl (fun acc i => acc + leg ((i + 1) * (i + 1) + 1) p) 0

/-- Constructive equality on Int and List Int (zero axioms). -/
def intEq : Int -> Int -> Bool
  | Int.ofNat a, Int.ofNat b => a == b
  | Int.negSucc a, Int.negSucc b => a == b
  | _, _ => false

def listIntEq : List Int -> List Int -> Bool
  | [], [] => true
  | x :: xs, y :: ys => intEq x y && listIntEq xs ys
  | _, _ => false

/-- Count of x in {1..p-1} with leg(x^2 + 1, p) = +1. -/
def jacobsthalPosCount (p : Nat) : Nat :=
  (List.range (p - 1)).foldl
    (fun acc i => if intEq (leg ((i + 1) * (i + 1) + 1) p) 1 then acc + 1 else acc) 0

/-- Circle cardinality |{(a,b) in F_p^2 : a^2 + b^2 = c mod p}|. -/
def circleCount (p c : Nat) : Nat :=
  (List.range p).foldl (fun acc a =>
    (List.range p).foldl (fun acc2 b =>
      if (a * a + b * b) % p == c % p then acc2 + 1 else acc2) acc) 0

/-- Theorem 1 finite-field certificate: S(0) = -2 and positive count = (p - 3)/2 for p in {3, 7, 11, 19, 23}. -/
theorem jacobsthal_prime_certs :
    jacobsthalSum 3 = -2 /\ jacobsthalPosCount 3 = 0 /\
    jacobsthalSum 7 = -2 /\ jacobsthalPosCount 7 = 2 /\
    jacobsthalSum 11 = -2 /\ jacobsthalPosCount 11 = 4 /\
    jacobsthalSum 19 = -2 /\ jacobsthalPosCount 19 = 8 /\
    jacobsthalSum 23 = -2 /\ jacobsthalPosCount 23 = 10 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 1 circle cardinality certificate: |C_{+1}| = |C_{-1}| = p + 1 for p in {3, 7, 11}. -/
theorem circle_prime_certs :
    circleCount 3 1 = 4 /\ circleCount 3 2 = 4 /\
    circleCount 7 1 = 8 /\ circleCount 7 6 = 8 /\
    circleCount 11 1 = 12 /\ circleCount 11 10 = 12 := by
  decide

/-- Exact cyclotomic vector S(r) in Z[omega_p] reduced mod (1 + om + ... + om^{p-1}). -/
def sCycloVec (p r : Nat) : List Int :=
  let raw := (List.range p).map (fun k =>
    (List.range (p - 1)).foldl (fun acc i =>
      let x := i + 1
      if (x * r) % p == k then acc + leg (x * x + 1) p else acc) (0 : Int))
  let last := raw.getD (p - 1) 0
  (List.range (p - 1)).map (fun k => raw.getD k 0 - last)

/-- Exhaustive count of A in SL^{+-}(2, F_p) preserving S(Q(A v)) = S(Q(v)) for all v != 0. -/
def countSLpmStabilizer (p : Nat) : Nat :=
  let sTab := (List.range p).map (sCycloVec p)
  let checkMat (a b c d : Nat) : Bool :=
    let det := (a * d + p * p - b * c) % p
    if det != 1 && det != p - 1 then false
    else
      let m00 := (a * a + c * c) % p
      let m01 := (a * b + c * d) % p
      let m11 := (b * b + d * d) % p
      (List.range p).all (fun p1 =>
        (List.range p).all (fun p2 =>
          if p1 == 0 && p2 == 0 then true
          else
            let qOld := (p1 * p1 + p2 * p2) % p
            let qNew := (m00 * p1 * p1 + 2 * m01 * p1 * p2 + m11 * p2 * p2) % p
            listIntEq (sTab.getD qNew []) (sTab.getD qOld [])))
  (List.range p).foldl (fun acc1 a =>
    (List.range p).foldl (fun acc2 b =>
      (List.range p).foldl (fun acc3 c =>
        (List.range p).foldl (fun acc4 d =>
          if checkMat a b c d then acc4 + 1 else acc4) acc3) acc2) acc1) 0

set_option maxRecDepth 200000 in
/-- Theorem 1 exhaustive SL^{+-}(2, F_3) stabilizer certificate: order 48 (sharp exception!). -/
theorem exhaustive_stabilizer_d3 : countSLpmStabilizer 3 = 48 := rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- Theorem 1 exhaustive SL^{+-}(2, F_7) stabilizer certificate: order 32 = 4*(7 + 1). -/
theorem exhaustive_stabilizer_d7 : countSLpmStabilizer 7 = 32 := rfl

/-- F_27 = F_3[x]/(x^3 - x + 1) arithmetic for non-prime prime power d = 27 = 3^3 == 3 (mod 4). -/
abbrev F27 := Prod Nat (Prod Nat Nat)

def f27Add (u v : F27) : F27 :=
  ((u.1 + v.1) % 3, (u.2.1 + v.2.1) % 3, (u.2.2 + v.2.2) % 3)

def f27Mul (u v : F27) : F27 :=
  let a0 := u.1; let a1 := u.2.1; let a2 := u.2.2
  let b0 := v.1; let b1 := v.2.1; let b2 := v.2.2
  let c0 := a0 * b0
  let c1 := a0 * b1 + a1 * b0
  let c2 := a0 * b2 + a1 * b1 + a2 * b0
  let c3 := a1 * b2 + a2 * b1
  let c4 := a2 * b2
  -- x^3 = x + 2 (mod 3), x^4 = x^2 + 2x (mod 3)
  ((c0 + 2 * c3) % 3, (c1 + c3 + 2 * c4) % 3, (c2 + c4) % 3)

def f27Pow (u : F27) : Nat -> F27
  | 0 => (1, 0, 0)
  | e + 1 => f27Mul u (f27Pow u e)

def f27Leg (u : F27) : Int :=
  if u == (0, 0, 0) then 0
  else if f27Pow u 13 == (1, 0, 0) then 1 else -1

def f27All : List F27 :=
  (List.range 3).flatMap (fun a =>
    (List.range 3).flatMap (fun b =>
      (List.range 3).map (fun c => (a, b, c))))

def f27JacobsthalSum : Int :=
  f27All.foldl (fun acc x =>
    if x == (0, 0, 0) then acc else acc + f27Leg (f27Add (f27Mul x x) (1, 0, 0))) 0

def f27JacobsthalPos : Nat :=
  f27All.foldl (fun acc x =>
    if x == (0, 0, 0) then acc
    else if intEq (f27Leg (f27Add (f27Mul x x) (1, 0, 0))) 1 then acc + 1 else acc) 0

def f27CircleCount (c : F27) : Nat :=
  f27All.foldl (fun acc a =>
    f27All.foldl (fun acc2 b =>
      if f27Add (f27Mul a a) (f27Mul b b) == c then acc2 + 1 else acc2) acc) 0

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- Theorem 1 non-prime prime power certificate for F_27 = F_{3^3}: S(0) = -2, pos = 12, |C_{+-1}| = 28. -/
theorem f27_jacobsthal_and_circles :
    f27JacobsthalSum = -2 /\
    f27JacobsthalPos = 12 /\
    f27CircleCount (1, 0, 0) = 28 /\
    f27CircleCount (2, 0, 0) = 28 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Discrete logarithm table on S^1(F_p) via generator g = (ga, gb) of order p + 1. -/
def s1Mul (p : Nat) (z1 z2 : Prod Nat Nat) : Prod Nat Nat :=
  ((z1.1 * z2.1 + p * p - z1.2 * z2.2) % p, (z1.1 * z2.2 + z1.2 * z2.1) % p)

def s1PowTable (p : Nat) (gen : Prod Nat Nat) : List (Prod Nat Nat) :=
  let rec go (k : Nat) (cur : Prod Nat Nat) (acc : List (Prod Nat Nat)) : List (Prod Nat Nat) :=
    match k with
    | 0 => acc.reverse
    | k' + 1 => go k' (s1Mul p cur gen) (cur :: acc)
  go (p + 1) (1, 0) []

def findIndexAux (x : Prod Nat Nat) : List (Prod Nat Nat) -> Nat -> Nat
  | [], _ => 0
  | h :: t, idx => if h == x then idx else findIndexAux x t (idx + 1)

def d23Order3Witness : Prod Int (Prod Int (Prod Int Int)) :=
  let p := 23
  let s1 := (List.range p).flatMap (fun a =>
    (List.range p).filterMap (fun b =>
      if (a * a + b * b) % p == 1 then some (a, b) else none))
  let isGen (z : Prod Nat Nat) : Bool :=
    let tab := s1PowTable p z
    tab.length == p + 1 &&
      (List.range p).all (fun k => tab.getD (k + 1) (0, 0) != (1, 0))
  let gen := (s1.filter isGen).headD (1, 0)
  let tab := s1PowTable p gen
  let ktTab := (List.range p).map (fun t =>
    if t == 0 then 0
    else
      let inv := modPow ((t * t + 1) % p) (p - 2) p
      let a := ((p + 1 - (t * t) % p) * inv) % p
      let b := ((2 * t) * inv) % p
      findIndexAux (a, b) tab 0)
  let legTab := (List.range p).map (fun t => leg t p)
  let a2Tab := (List.range p).map (fun t =>
    if t == 0 then (0 : Int)
    else match (3 - (ktTab.getD t 0) % 3) % 3 with
         | 0 => 2
         | _ => -1)
  let b2Tab := (List.range p).map (fun t =>
    if t == 0 then (0 : Int)
    else match (3 - (ktTab.getD t 0) % 3) % 3 with
         | 1 => 1
         | 2 => -1
         | _ => 0)
  let a2 (t : Nat) : Int := a2Tab.getD t 0
  let b2 (t : Nat) : Int := b2Tab.getD t 0
  let lg (t : Nat) : Int := legTab.getD t 0
  let jInt := (List.range (p - 1)).foldl (fun acc i => acc + b2 (i + 1) * lg (i + 1)) (0 : Int)
  let kInt := (List.range (p - 1)).foldl (fun acc1 i =>
    let t := i + 1; let lt := lg t
    (List.range (p - 1)).foldl (fun acc2 j =>
      let tp := j + 1; let s := (t + tp) % p
      if s == 0 then acc2
      else acc2 + (a2 t * b2 tp + b2 t * a2 tp) * lt * lg tp * lg s) acc1) (0 : Int)
  let sAAB := (List.range (p - 1)).foldl (fun acc1 i =>
    let t1 := i + 1; let l1 := lg t1
    (List.range (p - 1)).foldl (fun acc2 j =>
      let t2 := j + 1; let t3 := (2 * p - t1 - t2) % p
      if t3 == 0 then acc2
      else acc2 + a2 t1 * a2 t2 * b2 t3 * l1 * lg t2 * lg t3) acc1) (0 : Int)
  let sBBB := (List.range (p - 1)).foldl (fun acc1 i =>
    let t1 := i + 1; let l1 := lg t1
    (List.range (p - 1)).foldl (fun acc2 j =>
      let t2 := j + 1; let t3 := (2 * p - t1 - t2) % p
      if t3 == 0 then acc2
      else acc2 + b2 t1 * b2 t2 * b2 t3 * l1 * lg t2 * lg t3) acc1) (0 : Int)
  (jInt, kInt, sAAB, sBBB)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
/-- Theorem 3 exact integer witness for d = 23 (order-3 character): exact MUS (J=K=0), non-MUB-balanced (S_AAB - S_BBB = 48). -/
theorem d23_order3_mus_non_balanced :
    d23Order3Witness = (0, 0, -18, -66) \/ d23Order3Witness = (0, 0, 18, 66) := by
  decide

end MubBalanced.FiniteFieldCerts
