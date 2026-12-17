module

public import Spencer.Exact14.Shape

@[expose] public section

/-!
# Splitting angular tests into bounded kernel evaluations

`State.join` splits one step of the complete relative-sign search.
The enabled bit retains the conditions in the parent, including those
for an impossible branch. At a leaf, a further split simply repeats
the same obligation.
-/

namespace Spencer.Exact14.Angle
open Bits Spencer14.Profile

structure State where
  a : Kind
  b : Kind
  c : Kind
  x : ℕ
  l : List Vec
  lo : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  t : ℕ
  y : ℕ
  z : ℕ
  enabled : Bool

def start (a b c : Kind) (l : List Vec) : State :=
  ⟨a,b,c,base l Prod.fst,l,0,0,0,0,0,
   base l (fun v => v.2.1),base l (fun v => v.2.2), true⟩

def State.Done (s : State) : Prop :=
  (!s.enabled || walk s.a s.b s.c s.x s.l s.lo s.u s.v s.w s.t s.y s.z) = true

instance (s : State) : Decidable s.Done := by unfold State.Done; infer_instance

def State.next (s : State) (d : ℕ) : State :=
  match s.l with
  | [] => s
  | j::l =>
    let f := mass j
    let q := same j l
    let y' := changeBit 14 l.length s.y
    let z' := changeBit 14 l.length s.z
    let g := s.enabled && possible s.a s.b s.c ((j::l).map mass).sum s.u s.v s.w s.t
    match d with
    | 0 => ⟨s.a,s.b,s.c,s.x,l,0,s.u+f,s.v,s.w,s.t,s.y,s.z,g && s.lo.ble 0⟩
    | 1 => ⟨s.a,s.b,s.c,s.x,l,if q then 1 else 0,s.u,s.v+f,s.w,s.t,s.y,z',
      g && (s.lo.ble 1 && freeC j)⟩
    | 2 => ⟨s.a,s.b,s.c,s.x,l,if q then 2 else 0,s.u,s.v,s.w+f,s.t,y',s.z,
      g && (s.lo.ble 2 && freeB j)⟩
    | _ => ⟨s.a,s.b,s.c,s.x,l,if q then 3 else 0,s.u,s.v,s.w,s.t+f,y',z',
      g && (freeB j && freeC j)⟩

theorem State.join {s : State}
    (h₀ : (s.next 0).Done) (h₁ : (s.next 1).Done)
    (h₂ : (s.next 2).Done) (h₃ : (s.next 3).Done) : s.Done := by
  rcases s with ⟨a,b,c,x,l,lo,u,v,w,t,y,z,e⟩
  cases l with
  | nil => exact h₀
  | cons j l =>
    cases e with
    | false => rfl
    | true =>
      simp only [Done,next, Bool.true_and,Bool.not_true,Bool.false_or] at *
      cases he : possible a b c ((j::l).map mass).sum u v w t with
      | false => rw [walk, he]; rfl
      | true =>
        rw [walk,he]
        simp only [he,Bool.true_and,Bool.not_true,Bool.false_or,Bool.and_eq_true] at *
        exact ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩

theorem start_ok {a b c : Kind} {l : List Vec} (h : (start a b c l).Done) :
    run a b c l = true := h

end Spencer.Exact14.Angle
