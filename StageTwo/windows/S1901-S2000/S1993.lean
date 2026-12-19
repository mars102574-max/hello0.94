import Direct300.Schedule

namespace Direct300.S1993

def slice : Slice := ⟨7330601200, 7334105792, 23191044765, 23202689777, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 219037 := by decide +kernel

def plan : Schedule 7330601200 7334105792 23191044765 23202689777 :=
  .leaf slice bounds.1

end Direct300.S1993
