import Direct300.Schedule

namespace Direct300.S0582

def slice : Slice := ⟨2273214413, 2276922960, 6767916825, 6779548795, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 231785 := by decide +kernel

def plan : Schedule 2273214413 2276922960 6767916825 6779548795 :=
  .leaf slice bounds.1

end Direct300.S0582
