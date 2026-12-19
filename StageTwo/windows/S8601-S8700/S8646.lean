import Direct300.Schedule

namespace Direct300.S8646

def slice : Slice := ⟨29725007910, 29728292000, 100660760897, 100672404848, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205256 := by decide +kernel

def plan : Schedule 29725007910 29728292000 100660760897 100672404848 :=
  .leaf slice bounds.1

end Direct300.S8646
