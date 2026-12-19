import Direct300.Schedule

namespace Direct300.S5086

def slice : Slice := ⟨17910580160, 17913940664, 59208301010, 59219944963, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 210032 := by decide +kernel

def plan : Schedule 17910580160 17913940664 59208301010 59219944963 :=
  .leaf slice bounds.1

end Direct300.S5086
