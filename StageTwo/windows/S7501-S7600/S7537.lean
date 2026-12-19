import Direct300.Schedule

namespace Direct300.S7537

def slice : Slice := ⟨26072429620, 26075733151, 87747621006, 87759264955, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206471 := by decide +kernel

def plan : Schedule 26072429620 26075733151 87747621006 87759264955 :=
  .leaf slice bounds.1

end Direct300.S7537
