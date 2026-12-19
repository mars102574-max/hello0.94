import Direct300.Schedule

namespace Direct300.S5385

def slice : Slice := ⟨18914107052, 18917459162, 62689841884, 62701485833, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209507 := by decide +kernel

def plan : Schedule 18914107052 18917459162 62689841884 62701485833 :=
  .leaf slice bounds.1

end Direct300.S5385
