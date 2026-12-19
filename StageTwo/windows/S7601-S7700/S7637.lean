import Direct300.Schedule

namespace Direct300.S7637

def slice : Slice := ⟨26402689622, 26405991277, 88912015946, 88923659896, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206354 := by decide +kernel

def plan : Schedule 26402689622 26405991277 88912015946 88923659896 :=
  .leaf slice bounds.1

end Direct300.S7637
