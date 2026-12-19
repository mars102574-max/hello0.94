import Direct300.Schedule

namespace Direct300.S2067

def slice : Slice := ⟨7589727089, 7593225860, 24052775463, 24064420471, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218674 := by decide +kernel

def plan : Schedule 7589727089 7593225860 24052775463 24064420471 :=
  .leaf slice bounds.1

end Direct300.S2067
