import Direct300.Schedule

namespace Direct300.S6387

def slice : Slice := ⟨22260109970, 22263437250, 74357079188, 74368723138, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207955 := by decide +kernel

def plan : Schedule 22260109970 22263437250 74357079188 74368723138 :=
  .leaf slice bounds.1

end Direct300.S6387
