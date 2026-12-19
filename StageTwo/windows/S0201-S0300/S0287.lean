import Direct300.Schedule

namespace Direct300.S0287

def slice : Slice := ⟨1161265821, 1165114396, 3333231673, 3344891938, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 240536 := by decide +kernel

def plan : Schedule 1161265821 1165114396 3333231673 3344891938 :=
  .leaf slice bounds.1

end Direct300.S0287
