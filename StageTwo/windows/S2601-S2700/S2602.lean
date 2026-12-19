import Direct300.Schedule

namespace Direct300.S2602

def slice : Slice := ⟨9451468406, 9454930863, 30282855508, 30294500517, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216404 := by decide +kernel

def plan : Schedule 9451468406 9454930863 30282855508 30294500517 :=
  .leaf slice bounds.1

end Direct300.S2602
