import Direct300.Schedule

namespace Direct300.S6340

def slice : Slice := ⟨22103702241, 22107030588, 73809813566, 73821457516, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208022 := by decide +kernel

def plan : Schedule 22103702241 22107030588 73809813566 73821457516 :=
  .leaf slice bounds.1

end Direct300.S6340
