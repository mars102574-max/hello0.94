import Direct300.Schedule

namespace Direct300.S4339

def slice : Slice := ⟨15391717266, 15395101634, 50510236884, 50521881895, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211523 := by decide +kernel

def plan : Schedule 15391717266 15395101634 50510236884 50521881895 :=
  .leaf slice bounds.1

end Direct300.S4339
