import Direct300.Schedule

namespace Direct300.S5989

def slice : Slice := ⟨20934014951, 20937351551, 69722787323, 69734431276, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 208538 := by decide +kernel

def plan : Schedule 20934014951 20937351551 69722787323 69734431276 :=
  .leaf slice bounds.1

end Direct300.S5989
