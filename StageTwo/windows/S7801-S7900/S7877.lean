import Direct300.Schedule

namespace Direct300.S7877

def slice : Slice := ⟨27194558355, 27197855612, 91706563804, 91718207751, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206079 := by decide +kernel

def plan : Schedule 27194558355 27197855612 91706563804 91718207751 :=
  .leaf slice bounds.1

end Direct300.S7877
