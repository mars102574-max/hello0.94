import Direct300.Schedule

namespace Direct300.S0338

def slice : Slice := ⟨1356740704, 1360558131, 3927905254, 3939565518, 11660264⟩

theorem bounds : slice.Valid ∧ slice.pages = 238590 := by decide +kernel

def plan : Schedule 1356740704 1360558131 3927905254 3939565518 :=
  .leaf slice bounds.1

end Direct300.S0338
