import Direct300.Schedule

namespace Direct300.S2542

def slice : Slice := ⟨9243610211, 9247076315, 29584154944, 29595799953, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216632 := by decide +kernel

def plan : Schedule 9243610211 9247076315 29584154944 29595799953 :=
  .leaf slice bounds.1

end Direct300.S2542
