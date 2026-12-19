import Direct300.Schedule

namespace Direct300.S1136

def slice : Slice := ⟨4291859820, 4295452580, 13212027994, 13223659964, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 224548 := by decide +kernel

def plan : Schedule 4291859820 4295452580 13212027994 13223659964 :=
  .leaf slice bounds.1

end Direct300.S1136
