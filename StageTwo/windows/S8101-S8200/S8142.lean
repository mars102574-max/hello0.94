import Direct300.Schedule

namespace Direct300.S8142

def slice : Slice := ⟨28067708951, 28071001519, 94792210397, 94803854345, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205786 := by decide +kernel

def plan : Schedule 28067708951 28071001519 94792210397 94803854345 :=
  .leaf slice bounds.1

end Direct300.S8142
