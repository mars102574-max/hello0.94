import Direct300.Schedule

namespace Direct300.S5362

def slice : Slice := ⟨18837000999, 18840353737, 62422031047, 62433674999, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209547 := by decide +kernel

def plan : Schedule 18837000999 18840353737 62422031047 62433674999 :=
  .leaf slice bounds.1

end Direct300.S5362
