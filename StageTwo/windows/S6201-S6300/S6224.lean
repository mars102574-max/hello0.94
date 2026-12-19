import Direct300.Schedule

namespace Direct300.S6224

def slice : Slice := ⟨21717458239, 21720789257, 72459115437, 72470759386, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208189 := by decide +kernel

def plan : Schedule 21717458239 21720789257 72459115437 72470759386 :=
  .leaf slice bounds.1

end Direct300.S6224
