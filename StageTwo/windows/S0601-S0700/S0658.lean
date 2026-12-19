import Direct300.Schedule

namespace Direct300.S0658

def slice : Slice := ⟨2554228492, 2557915253, 7651946516, 7663578488, 11631972⟩

theorem bounds : slice.Valid ∧ slice.pages = 230423 := by decide +kernel

def plan : Schedule 2554228492 2557915253 7651946516 7663578488 :=
  .leaf slice bounds.1

end Direct300.S0658
