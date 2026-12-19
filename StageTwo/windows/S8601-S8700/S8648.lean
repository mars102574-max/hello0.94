import Direct300.Schedule

namespace Direct300.S8648

def slice : Slice := ⟨29731576073, 29734860131, 100684048794, 100695692746, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205254 := by decide +kernel

def plan : Schedule 29731576073 29734860131 100684048794 100695692746 :=
  .leaf slice bounds.1

end Direct300.S8648
