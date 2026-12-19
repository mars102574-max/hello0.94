import Direct300.Schedule

namespace Direct300.S1142

def slice : Slice := ⟨4313414168, 4317006044, 13281819813, 13293451783, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224493 := by decide +kernel

def plan : Schedule 4313414168 4317006044 13281819813 13293451783 :=
  .leaf slice bounds.1

end Direct300.S1142
