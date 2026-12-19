import Direct300.Schedule

namespace Direct300.S8335

def slice : Slice := ⟨28702855328, 28706144585, 97039492630, 97051136582, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205579 := by decide +kernel

def plan : Schedule 28702855328 28706144585 97039492630 97051136582 :=
  .leaf slice bounds.1

end Direct300.S8335
