import Direct300.Schedule

namespace Direct300.S5577

def slice : Slice := ⟨19557219406, 19560566389, 64925480169, 64937124118, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209187 := by decide +kernel

def plan : Schedule 19557219406 19560566389 64925480169 64937124118 :=
  .leaf slice bounds.1

end Direct300.S5577
