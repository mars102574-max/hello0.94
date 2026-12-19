import Direct300.Schedule

namespace Direct300.S6055

def slice : Slice := ⟨21154178690, 21157513698, 70491287986, 70502931935, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208438 := by decide +kernel

def plan : Schedule 21154178690 21157513698 70491287986 70502931935 :=
  .leaf slice bounds.1

end Direct300.S6055
