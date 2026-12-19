import Direct300.Schedule

namespace Direct300.S7273

def slice : Slice := ⟨25199627768, 25202936385, 84673618363, 84685262310, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206789 := by decide +kernel

def plan : Schedule 25199627768 25202936385 84673618363 84685262310 :=
  .leaf slice bounds.1

end Direct300.S7273
