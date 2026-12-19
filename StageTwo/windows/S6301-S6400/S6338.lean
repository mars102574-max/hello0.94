import Direct300.Schedule

namespace Direct300.S6338

def slice : Slice := ⟨22097045479, 22100373871, 73786525669, 73798169616, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208025 := by decide +kernel

def plan : Schedule 22097045479 22100373871 73786525669 73798169616 :=
  .leaf slice bounds.1

end Direct300.S6338
