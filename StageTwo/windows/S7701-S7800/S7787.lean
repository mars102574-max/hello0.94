import Direct300.Schedule

namespace Direct300.S7787

def slice : Slice := ⟨26897731074, 26901029963, 90658608357, 90670252306, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206181 := by decide +kernel

def plan : Schedule 26897731074 26901029963 90658608357 90670252306 :=
  .leaf slice bounds.1

end Direct300.S7787
