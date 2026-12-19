import Direct300.Schedule

namespace Direct300.S1435

def slice : Slice := ⟨5361025815, 5364583714, 16693129505, 16704774516, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 222369 := by decide +kernel

def plan : Schedule 5361025815 5364583714 16693129505 16704774516 :=
  .leaf slice bounds.1

end Direct300.S1435
