import Direct300.Schedule

namespace Direct300.S1390

def slice : Slice := ⟨5200800167, 5204363321, 16169104081, 16180749090, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222698 := by decide +kernel

def plan : Schedule 5200800167 5204363321 16169104081 16180749090 :=
  .leaf slice bounds.1

end Direct300.S1390
