import Direct300.Schedule

namespace Direct300.S6328

def slice : Slice := ⟨22063760297, 22067088918, 73670086172, 73681730122, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208039 := by decide +kernel

def plan : Schedule 22063760297 22067088918 73670086172 73681730122 :=
  .leaf slice bounds.1

end Direct300.S6328
