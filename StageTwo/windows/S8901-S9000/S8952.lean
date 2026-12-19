import Direct300.Schedule

namespace Direct300.S8952

def slice : Slice := ⟨30729188952, 30732468152, 104223809415, 104235453366, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204950 := by decide +kernel

def plan : Schedule 30729188952 30732468152 104223809415 104235453366 :=
  .leaf slice bounds.1

end Direct300.S8952
