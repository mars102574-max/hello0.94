import Direct300.Schedule

namespace Direct300.S5754

def slice : Slice := ⟨20149231845, 20152574268, 66986459215, 66998103165, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208902 := by decide +kernel

def plan : Schedule 20149231845 20152574268 66986459215 66998103165 :=
  .leaf slice bounds.1

end Direct300.S5754
