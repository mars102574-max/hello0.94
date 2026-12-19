import Direct300.Schedule

namespace Direct300.S6503

def slice : Slice := ⟨22645924547, 22649249229, 75707777319, 75719421269, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207793 := by decide +kernel

def plan : Schedule 22645924547 22649249229 75707777319 75719421269 :=
  .leaf slice bounds.1

end Direct300.S6503
