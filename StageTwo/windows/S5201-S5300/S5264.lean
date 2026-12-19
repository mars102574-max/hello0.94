import Direct300.Schedule

namespace Direct300.S5264

def slice : Slice := ⟨18508299194, 18511654639, 61280924005, 61292567957, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209716 := by decide +kernel

def plan : Schedule 18508299194 18511654639 61280924005 61292567957 :=
  .leaf slice bounds.1

end Direct300.S5264
