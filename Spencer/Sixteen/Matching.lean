module

public import Spencer.Sixteen.Profile

@[expose] public section

/-!
A weighted independent-set certificate for the order-16 profile graph.
An edge of capacity m represents m matched pairs of words, each pair
containing at most one excluded word. A loop represents m unmatched words.
The only computational checks required are equality of the weighted list
of endpoints with the candidate list, incompatibility along non-loop edges,
and the sum of capacities.
-/

namespace Spencer16.Row

def score (f : Prof → ℕ) (L : List Entry) := (L.map fun p => p.2 * f p.1).sum

theorem score_filter (f : Prof → ℕ) (L : List Entry) (p : Prof → Bool)
    (h : ∀ x, p x = false → f x = 0) :
    score f L = score f (L.filter fun e => p e.1) := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    cases hp : p a.1
    · simpa [score,hp,h _ hp] using ih
    · simp [hp,score] at ih ⊢
      exact ih

/-- Merge two adjacent occurrences of the same profile. -/
def extend (x : Entry) : List Entry → List Entry
  | [] => [x]
  | y :: ys => if x.1 = y.1 then (x.1,x.2+y.2) :: ys else x :: y :: ys

def reduce : List Entry → List Entry
  | [] => []
  | x :: xs => extend x (reduce xs)

theorem score_extend (f : Prof → ℕ) (x : Entry) (l : List Entry) :
    score f (extend x l) = x.2 * f x.1 + score f l := by
  cases l with
  | nil => rfl
  | cons y ys =>
    by_cases h : x.1 = y.1 <;> simp [score,extend,h,add_mul,add_assoc]

theorem score_reduce (f : Prof → ℕ) (l : List Entry) :
    score f (reduce l) = score f l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [reduce,score_extend,ih]
    rfl

/-- Integer vertex labels encode a prefix mask and the number of
negative signs in the suffix. -/
def vertex (v : ℕ) : Prof :=
  ((List.range 8).map fun i => if (v / 9).testBit i then -1 else 1, 8 - 2 * (v % 9 : ℕ))

def maskCode : List ℤ → ℕ
  | [] => 0
  | x :: xs => (if x < 0 then 1 else 0) + 2 * maskCode xs

def order (p : Entry) := maskCode p.1.1 * 17 + (8 - p.1.2).toNat

abbrev Edge := ℕ × ℕ × ℕ

def ends (e : Edge) : List Entry :=
  if e.1 = e.2.1 then [(vertex e.1,e.2.2)]
  else [(vertex e.1,e.2.2),(vertex e.2.1,e.2.2)]

def byBits : ℕ → List Entry → List Entry
  | 0,l => l
  | _+1,[] => []
  | n+1,x :: xs =>
    let f := fun e => !(order e).testBit n
    byBits n ((x :: xs).filter f) ++ byBits n ((x :: xs).filter fun e => !f e)

theorem byBits_perm (n : ℕ) (l : List Entry) : (byBits n l).Perm l := by
  induction n generalizing l with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases l with
    | nil => exact List.Perm.refl _
    | cons x xs =>
      let f := fun e => !(order e).testBit n
      exact ((ih _).append (ih _)).trans (List.filter_append_perm f (x :: xs))

def support (E : List Edge) :=
  reduce (byBits 13 (E.flatMap ends))

def price (E : List Edge) := (E.map fun e => e.2.2).sum

def legal (compatible : Prof → Prof → Bool) (e : Edge) :=
  decide (e.1 = e.2.1) || !compatible (vertex e.1) (vertex e.2.1)

theorem matched (compatible : Prof → Prof → Bool) (E : List Edge) (f : Prof → ℕ)
    (h1 : ∀ p, f p ≤ 1)
    (h2 : ∀ p q, compatible p q = false → f p + f q ≤ 1)
    (hE : E.all (legal compatible) = true) : score f (support E) ≤ price E := by
  unfold support
  rw [score_reduce,score,((byBits_perm _ _).map _).sum_eq]
  have step (e : Edge) (he : legal compatible e = true) : score f (ends e) ≤ e.2.2 := by
    by_cases heq : e.1 = e.2.1
    · simpa [score,ends,heq] using Nat.mul_le_mul_left e.2.2 (h1 (vertex e.2.1))
    · have hneq : compatible (vertex e.1) (vertex e.2.1) = false := by
        simpa [legal,heq] using he
      simpa [score,ends,heq,mul_add] using Nat.mul_le_mul_left e.2.2 (h2 _ _ hneq)
  induction E with
  | nil => simp [price]
  | cons e E ih =>
    rw [List.all_cons,Bool.and_eq_true] at hE
    simpa [score,price] using Nat.add_le_add (step e hE.1) (ih hE.2)

end Spencer16.Row
