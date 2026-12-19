import Direct300.Schedule

namespace Direct300.S4647

def slice : Slice := ⟨16432430779, 16435804630, 54096607222, 54108251174, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210866 := by decide +kernel

def plan : Schedule 16432430779 16435804630 54096607222 54108251174 :=
  .leaf slice bounds.1

end Direct300.S4647
