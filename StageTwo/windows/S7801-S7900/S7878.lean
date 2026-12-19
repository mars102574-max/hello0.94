import Direct300.Schedule

namespace Direct300.S7878

def slice : Slice := ⟨27197855612, 27201152852, 91718207751, 91729851702, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206078 := by decide +kernel

def plan : Schedule 27197855612 27201152852 91718207751 91729851702 :=
  .leaf slice bounds.1

end Direct300.S7878
