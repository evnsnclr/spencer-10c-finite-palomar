module

public import Spencer.Exact14.Angular26

@[expose] public section

namespace Spencer.Exact14
open Angle

namespace Angle

lemma case_xy {a b c : Kind} (h : Case b a c) : Case a b c :=
  fun x y z hx hy hz => (sol_xy x y z).mp (h y x z hy hx hz)

lemma case_yz {a b c : Kind} (h : Case a c b) : Case a b c :=
  fun x y z hx hy hz => (sol_yz x y z).mp (h x z y hx hz hy)

lemma all_cases : ∀ a b c : Kind, Case a b c
  | .C, .C, .C => case_CCC
  | .C, .C, .T => case_CCT
  | .C, .C, .L => case_CCL
  | .C, .C, .R => case_CCR
  | .C, .T, .C => (case_yz case_CCT)
  | .C, .T, .T => (case_xy (case_yz case_TTC))
  | .C, .T, .L => case_CTL
  | .C, .T, .R => case_CTR
  | .C, .L, .C => (case_yz case_CCL)
  | .C, .L, .T => (case_yz case_CTL)
  | .C, .L, .L => (case_xy (case_yz case_LLC))
  | .C, .L, .R => case_CLR
  | .C, .R, .C => (case_yz case_CCR)
  | .C, .R, .T => (case_yz case_CTR)
  | .C, .R, .L => (case_yz case_CLR)
  | .C, .R, .R => (case_xy (case_yz case_RRC))
  | .T, .C, .C => (case_xy (case_yz case_CCT))
  | .T, .C, .T => (case_yz case_TTC)
  | .T, .C, .L => (case_xy case_CTL)
  | .T, .C, .R => (case_xy case_CTR)
  | .T, .T, .C => case_TTC
  | .T, .T, .T => case_TTT
  | .T, .T, .L => case_TTL
  | .T, .T, .R => case_TTR
  | .T, .L, .C => (case_yz (case_xy case_CTL))
  | .T, .L, .T => (case_yz case_TTL)
  | .T, .L, .L => (case_xy (case_yz case_LLT))
  | .T, .L, .R => case_TLR
  | .T, .R, .C => (case_yz (case_xy case_CTR))
  | .T, .R, .T => (case_yz case_TTR)
  | .T, .R, .L => (case_yz case_TLR)
  | .T, .R, .R => (case_xy (case_yz case_RRT))
  | .L, .C, .C => (case_xy (case_yz case_CCL))
  | .L, .C, .T => (case_xy (case_yz case_CTL))
  | .L, .C, .L => (case_yz case_LLC)
  | .L, .C, .R => (case_xy case_CLR)
  | .L, .T, .C => (case_xy (case_yz (case_xy case_CTL)))
  | .L, .T, .T => (case_xy (case_yz case_TTL))
  | .L, .T, .L => (case_yz case_LLT)
  | .L, .T, .R => (case_xy case_TLR)
  | .L, .L, .C => case_LLC
  | .L, .L, .T => case_LLT
  | .L, .L, .L => case_LLL
  | .L, .L, .R => case_LLR
  | .L, .R, .C => (case_yz (case_xy case_CLR))
  | .L, .R, .T => (case_yz (case_xy case_TLR))
  | .L, .R, .L => (case_yz case_LLR)
  | .L, .R, .R => (case_xy (case_yz case_RRL))
  | .R, .C, .C => (case_xy (case_yz case_CCR))
  | .R, .C, .T => (case_xy (case_yz case_CTR))
  | .R, .C, .L => (case_xy (case_yz case_CLR))
  | .R, .C, .R => (case_yz case_RRC)
  | .R, .T, .C => (case_xy (case_yz (case_xy case_CTR)))
  | .R, .T, .T => (case_xy (case_yz case_TTR))
  | .R, .T, .L => (case_xy (case_yz case_TLR))
  | .R, .T, .R => (case_yz case_RRT)
  | .R, .L, .C => (case_xy (case_yz (case_xy case_CLR)))
  | .R, .L, .T => (case_xy (case_yz (case_xy case_TLR)))
  | .R, .L, .L => (case_xy (case_yz case_LLR))
  | .R, .L, .R => (case_yz case_RRL)
  | .R, .R, .C => case_RRC
  | .R, .R, .T => case_RRT
  | .R, .R, .L => case_RRL
  | .R, .R, .R => case_RRR

end Angle

/-- The weighted angular bound for arbitrary templates with all row types. -/
theorem triple (A B C : Template) :
    TripleBound weight A.kind B.kind C.kind
      (A.set ∩ B.set).card (A.set ∩ C.set).card (B.set ∩ C.set).card
      (A.set ∩ B.set ∩ C.set).card :=
  all_cases A.kind B.kind C.kind A B C rfl rfl rfl

end Spencer.Exact14
