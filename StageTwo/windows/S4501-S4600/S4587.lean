import Direct300.Schedule

namespace Direct300.S4587

def slice : Slice := ⟨16229941039, 16233316819, 53397970258, 53409614206, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210987 := by decide +kernel

def plan : Schedule 16229941039 16233316819 53397970258 53409614206 :=
  .leaf slice bounds.1

end Direct300.S4587
