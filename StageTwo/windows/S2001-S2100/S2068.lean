import Direct300.Schedule

namespace Direct300.S2068

def slice : Slice := ⟨7593225860, 7596724554, 24064420471, 24076065481, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218669 := by decide +kernel

def plan : Schedule 7593225860 7596724554 24064420471 24076065481 :=
  .leaf slice bounds.1

end Direct300.S2068
