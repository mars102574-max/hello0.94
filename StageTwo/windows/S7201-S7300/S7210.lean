import Direct300.Schedule

namespace Direct300.S7210

def slice : Slice := ⟨24991145128, 24994454989, 83940049552, 83951693500, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206867 := by decide +kernel

def plan : Schedule 24991145128 24994454989 83940049552 83951693500 :=
  .leaf slice bounds.1

end Direct300.S7210
