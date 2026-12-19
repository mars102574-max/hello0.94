import Direct300.Schedule

namespace Direct300.S7010

def slice : Slice := ⟨24328770251, 24332084139, 81611259668, 81622903618, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207118 := by decide +kernel

def plan : Schedule 24328770251 24332084139 81611259668 81622903618 :=
  .leaf slice bounds.1

end Direct300.S7010
