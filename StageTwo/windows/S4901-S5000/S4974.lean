import Direct300.Schedule

namespace Direct300.S4974

def slice : Slice := ⟨17534019069, 17537382855, 57904178679, 57915822629, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210237 := by decide +kernel

def plan : Schedule 17534019069 17537382855 57904178679 57915822629 :=
  .leaf slice bounds.1

end Direct300.S4974
