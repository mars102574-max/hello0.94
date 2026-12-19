import Direct300.Schedule

namespace Direct300.S6262

def slice : Slice := ⟨21844020615, 21847350753, 72901585512, 72913229464, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208134 := by decide +kernel

def plan : Schedule 21844020615 21847350753 72901585512 72913229464 :=
  .leaf slice bounds.1

end Direct300.S6262
