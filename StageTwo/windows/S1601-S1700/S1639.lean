import Direct300.Schedule

namespace Direct300.S1639

def slice : Slice := ⟨6084574754, 6088110891, 19068711427, 19080356436, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 221009 := by decide +kernel

def plan : Schedule 6084574754 6088110891 19068711427 19080356436 :=
  .leaf slice bounds.1

end Direct300.S1639
