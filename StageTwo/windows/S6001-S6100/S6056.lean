import Direct300.Schedule

namespace Direct300.S6056

def slice : Slice := ⟨21157513698, 21160848682, 70502931935, 70514575884, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208437 := by decide +kernel

def plan : Schedule 21157513698 21160848682 70502931935 70514575884 :=
  .leaf slice bounds.1

end Direct300.S6056
