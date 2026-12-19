import Direct300.Schedule

namespace Direct300.S6410

def slice : Slice := ⟨22336631690, 22339958451, 74624890024, 74636533975, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207923 := by decide +kernel

def plan : Schedule 22336631690 22339958451 74624890024 74636533975 :=
  .leaf slice bounds.1

end Direct300.S6410
