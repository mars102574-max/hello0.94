import Direct300.Schedule

namespace Direct300.S6585

def slice : Slice := ⟨22918475125, 22921798001, 76662581171, 76674225121, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207680 := by decide +kernel

def plan : Schedule 22918475125 22921798001 76662581171 76674225121 :=
  .leaf slice bounds.1

end Direct300.S6585
