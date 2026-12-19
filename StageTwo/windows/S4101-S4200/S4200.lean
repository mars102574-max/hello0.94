import Direct300.Schedule

namespace Direct300.S4200

def slice : Slice := ⟨14920951335, 14924340572, 48891580575, 48903225586, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211828 := by decide +kernel

def plan : Schedule 14920951335 14924340572 48891580575 48903225586 :=
  .leaf slice bounds.1

end Direct300.S4200
