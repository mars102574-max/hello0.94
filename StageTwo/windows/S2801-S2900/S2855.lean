import Direct300.Schedule

namespace Direct300.S2855

def slice : Slice := ⟨10325621065, 10329069091, 33229042894, 33240687903, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215502 := by decide +kernel

def plan : Schedule 10325621065 10329069091 33229042894 33240687903 :=
  .leaf slice bounds.1

end Direct300.S2855
