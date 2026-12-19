import Direct300.Schedule

namespace Direct300.S1135

def slice : Slice := ⟨4288266912, 4291859820, 13200396025, 13212027994, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 224557 := by decide +kernel

def plan : Schedule 4288266912 4291859820 13200396025 13212027994 :=
  .leaf slice bounds.1

end Direct300.S1135
