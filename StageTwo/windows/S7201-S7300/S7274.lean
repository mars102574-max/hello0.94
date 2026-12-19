import Direct300.Schedule

namespace Direct300.S7274

def slice : Slice := ⟨25202936385, 25206244983, 84685262310, 84696906260, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206788 := by decide +kernel

def plan : Schedule 25202936385 25206244983 84685262310 84696906260 :=
  .leaf slice bounds.1

end Direct300.S7274
