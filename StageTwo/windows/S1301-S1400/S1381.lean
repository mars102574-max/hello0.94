import Direct300.Schedule

namespace Direct300.S1381

def slice : Slice := ⟨5168726415, 5172290643, 16064298996, 16075944005, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222765 := by decide +kernel

def plan : Schedule 5168726415 5172290643 16064298996 16075944005 :=
  .leaf slice bounds.1

end Direct300.S1381
