import Direct300.Schedule

namespace Direct300.S8159

def slice : Slice := ⟨28123680252, 28126972525, 94990157536, 95001801484, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205768 := by decide +kernel

def plan : Schedule 28123680252 28126972525 94990157536 95001801484 :=
  .leaf slice bounds.1

end Direct300.S8159
