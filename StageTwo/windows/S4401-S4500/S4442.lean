import Direct300.Schedule

namespace Direct300.S4442

def slice : Slice := ⟨15740106003, 15743486563, 51709597595, 51721241545, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 211285 := by decide +kernel

def plan : Schedule 15740106003 15743486563 51709597595 51721241545 :=
  .leaf slice bounds.1

end Direct300.S4442
