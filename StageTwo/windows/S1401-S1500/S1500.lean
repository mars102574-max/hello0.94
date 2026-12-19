import Direct300.Schedule

namespace Direct300.S1500

def slice : Slice := ⟨5592054321, 5595604938, 17450055117, 17461700126, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221914 := by decide +kernel

def plan : Schedule 5592054321 5595604938 17450055117 17461700126 :=
  .leaf slice bounds.1

end Direct300.S1500
