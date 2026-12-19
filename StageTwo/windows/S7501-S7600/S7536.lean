import Direct300.Schedule

namespace Direct300.S7536

def slice : Slice := ⟨26069126070, 26072429620, 87735977057, 87747621006, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206472 := by decide +kernel

def plan : Schedule 26069126070 26072429620 87735977057 87747621006 :=
  .leaf slice bounds.1

end Direct300.S7536
