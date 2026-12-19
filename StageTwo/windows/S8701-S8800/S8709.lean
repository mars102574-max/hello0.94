import Direct300.Schedule

namespace Direct300.S8709

def slice : Slice := ⟨29931873849, 29935156917, 101394329707, 101405973657, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205192 := by decide +kernel

def plan : Schedule 29931873849 29935156917 101394329707 101405973657 :=
  .leaf slice bounds.1

end Direct300.S8709
