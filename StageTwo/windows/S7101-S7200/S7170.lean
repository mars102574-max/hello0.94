import Direct300.Schedule

namespace Direct300.S7170

def slice : Slice := ⟨24858734390, 24862045047, 83474291573, 83485935524, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206917 := by decide +kernel

def plan : Schedule 24858734390 24862045047 83474291573 83485935524 :=
  .leaf slice bounds.1

end Direct300.S7170
