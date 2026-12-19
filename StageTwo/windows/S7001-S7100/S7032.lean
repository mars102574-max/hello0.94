import Direct300.Schedule

namespace Direct300.S7032

def slice : Slice := ⟨24401671070, 24404984509, 81867426556, 81879070505, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207090 := by decide +kernel

def plan : Schedule 24401671070 24404984509 81867426556 81879070505 :=
  .leaf slice bounds.1

end Direct300.S7032
