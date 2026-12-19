import Direct300.Schedule

namespace Direct300.S7975

def slice : Slice := ⟨27517604360, 27520899864, 92847670846, 92859314795, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205969 := by decide +kernel

def plan : Schedule 27517604360 27520899864 92847670846 92859314795 :=
  .leaf slice bounds.1

end Direct300.S7975
