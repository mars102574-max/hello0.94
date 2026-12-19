import Direct300.Schedule

namespace Direct300.S6337

def slice : Slice := ⟨22093717063, 22097045479, 73774881718, 73786525669, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208026 := by decide +kernel

def plan : Schedule 22093717063 22097045479 73774881718 73786525669 :=
  .leaf slice bounds.1

end Direct300.S6337
