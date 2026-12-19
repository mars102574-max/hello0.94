import Direct300.Schedule

namespace Direct300.S6329

def slice : Slice := ⟨22067088918, 22070417516, 73681730122, 73693374072, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208038 := by decide +kernel

def plan : Schedule 22067088918 22070417516 73681730122 73693374072 :=
  .leaf slice bounds.1

end Direct300.S6329
