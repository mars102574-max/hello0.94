import Direct300.Schedule

namespace Direct300.S1994

def slice : Slice := ⟨7334105792, 7337610303, 23202689777, 23214334786, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 219032 := by decide +kernel

def plan : Schedule 7334105792 7337610303 23202689777 23214334786 :=
  .leaf slice bounds.1

end Direct300.S1994
