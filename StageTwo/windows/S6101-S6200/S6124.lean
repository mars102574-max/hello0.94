import Direct300.Schedule

namespace Direct300.S6124

def slice : Slice := ⟨21384238261, 21387571626, 71294720495, 71306364446, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208336 := by decide +kernel

def plan : Schedule 21384238261 21387571626 71294720495 71306364446 :=
  .leaf slice bounds.1

end Direct300.S6124
