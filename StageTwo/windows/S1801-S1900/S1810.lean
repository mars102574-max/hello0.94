import Direct300.Schedule

namespace Direct300.S1810

def slice : Slice := ⟨6687862747, 6691382806, 21060008041, 21071653051, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220004 := by decide +kernel

def plan : Schedule 6687862747 6691382806 21060008041 21071653051 :=
  .leaf slice bounds.1

end Direct300.S1810
