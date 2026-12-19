import Direct300.Schedule

namespace Direct300.S5361

def slice : Slice := ⟨18833648235, 18837000999, 62410387100, 62422031047, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209548 := by decide +kernel

def plan : Schedule 18833648235 18837000999 62410387100 62422031047 :=
  .leaf slice bounds.1

end Direct300.S5361
