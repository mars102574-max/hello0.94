import Direct300.Schedule

namespace Direct300.S6339

def slice : Slice := ⟨22100373871, 22103702241, 73798169616, 73809813566, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208024 := by decide +kernel

def plan : Schedule 22100373871 22103702241 73798169616 73809813566 :=
  .leaf slice bounds.1

end Direct300.S6339
