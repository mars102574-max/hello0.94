import Direct300.Schedule

namespace Direct300.S7717

def slice : Slice := ⟨26666763340, 26670063512, 89843531901, 89855175848, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206261 := by decide +kernel

def plan : Schedule 26666763340 26670063512 89843531901 89855175848 :=
  .leaf slice bounds.1

end Direct300.S7717
