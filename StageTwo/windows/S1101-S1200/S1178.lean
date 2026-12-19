import Direct300.Schedule

namespace Direct300.S1178

def slice : Slice := ⟨4442630161, 4446216837, 13700570718, 13712202689, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 224168 := by decide +kernel

def plan : Schedule 4442630161 4446216837 13700570718 13712202689 :=
  .leaf slice bounds.1

end Direct300.S1178
