import Direct300.Schedule

namespace Direct300.S5857

def slice : Slice := ⟨20493369237, 20496709076, 68185786005, 68197429952, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 208740 := by decide +kernel

def plan : Schedule 20493369237 20496709076 68185786005 68197429952 :=
  .leaf slice bounds.1

end Direct300.S5857
