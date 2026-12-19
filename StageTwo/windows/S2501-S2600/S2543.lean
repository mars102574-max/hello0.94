import Direct300.Schedule

namespace Direct300.S2543

def slice : Slice := ⟨9247076315, 9250542357, 29595799953, 29607444962, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216628 := by decide +kernel

def plan : Schedule 9247076315 9250542357 29595799953 29607444962 :=
  .leaf slice bounds.1

end Direct300.S2543
