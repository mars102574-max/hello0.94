import Direct300.Schedule

namespace Direct300.S7323

def slice : Slice := ⟨25365034645, 25368342284, 85255815834, 85267459782, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206728 := by decide +kernel

def plan : Schedule 25365034645 25368342284 85255815834 85267459782 :=
  .leaf slice bounds.1

end Direct300.S7323
