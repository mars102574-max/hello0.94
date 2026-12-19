import Direct300.Schedule

namespace Direct300.S1449

def slice : Slice := ⟨5410825992, 5414382292, 16856159637, 16867804645, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 222269 := by decide +kernel

def plan : Schedule 5410825992 5414382292 16856159637 16867804645 :=
  .leaf slice bounds.1

end Direct300.S1449
